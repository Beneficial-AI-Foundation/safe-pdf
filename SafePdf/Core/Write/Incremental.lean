import SafePdf.Core.Write.Serialize
import SafePdf.Core.Doc
import SafePdf.Core.Crypt.Md5
import SafePdf.Core.Write.Encrypt

/-!
# Incremental-update writer (Plan.md §4 S8/C7, §6 Phase 9 "Persistence"; task 9.5a)

`writeAnnots limits doc marks` appends annotation objects to an opened document as an
**incremental update** (ISO 32000-2 §7.5.6): the result is `doc.file.bytes ++ update`, the
original bytes untouched (S8). `marks` lists, per page index, already-built annotation
dictionaries (task 9.5b builds `/Highlight` and `/Text` ones). The update holds:

* the new annotation objects, numbered upwards from the old trailer's `/Size`, raised above
  every object number the original defines or refers to (`firstNew`, W3);
* superseded annotation objects under their own numbers, and page `/Annots` without removed
  references (W11, task 9.5g; `writeUpdate`);
* each affected page dictionary, rewritten under its own object number and generation with
  `/Annots` extended (W4);
* auxiliary stream objects passed by the caller, e.g. appearance streams (W9, task 9.5b);
* a cross-reference section for exactly these objects and a trailer with `/Prev` = the old
  `startxref` offset, `/Size` grown, the other entries carried over (W5–W7);
* the `startxref` / `%%EOF` tail.

## Rules and decisions

* W1. **Strictly opened input only.** A repaired document (`repaired = true`)
  is refused (`Error.unsupported`): its cross-reference chain is broken, so a `/Prev` to it
  would extend a file that the strict parser does not accept. (Task 9.5a also refused
  encrypted documents; task 9.5f lifted that, rule W10. A document with `/Encrypt` in the
  trailer but no decryption state is still refused: it cannot occur after a strict open.)
* W10. **Encrypted documents** (task 9.5f): the written objects are encrypted with the
  document's own security handler and file key (`Core.Write.Encrypt`, rules E1-E7: per-object
  key by Algorithm 1, RC4 / AES-128 / AES-256 by `/StrF` and `/StmF`, an AES IV derived by
  SHA-256 from the caller's `ivSeed` — fresh OS randomness in the viewer, task 12.4 — since the
  core itself has no randomness; every theorem of `Spec.Write` holds for every seed). The plan keeps both forms: the
  plaintext objects (`Plan.objects`, `Plan.aux` — what the reader must see) and the written
  ones (`Plan.wire`, `Plan.auxWire`). An auxiliary stream's `/Length` is that of its written
  data, so its decrypted body is `auxBody` (with `/Length` = `Encrypt.encLen`). The trailer
  keeps `/Encrypt` and the first `/ID` string (the file key depends on it, W6, W7); the
  update's xref stream is never encrypted. The self-check (W8) re-opens the result, which
  decrypts every written object, and compares with the plaintext — so the C7 theorems hold
  for encrypted documents as stated — and checks that the result's decryption state has the
  original's file key and methods (`sameCrypt`) and, since task 9.5e2, that it is the
  original's state in every field (`sameState`: the whole handler incl. `/EncryptMetadata`
  and the crypt filters, the key, the `/Encrypt` object, the `/Perms` result). The writer
  copies `/Encrypt` into the update's trailer verbatim (W6), so the check holds for every
  correct write; it is what lets `Spec.Write.c7Value'` cover a direct trailer `/Encrypt`
  and a superseded (W11) indirect one without a side condition.
* W2. The page indices of `marks` are distinct and in range; each annotation dictionary is
  canonical with in-range references (the printer's round-trip hypotheses,
  `Spec.RoundTripCore.parseObject_print`) and nests within `limits.maxObjectDepth`.
* W3. Annotation `k` (in `marks` order, over all pages) gets object number `size + k`,
  generation 0, where `size` is `firstNew doc` (task 13.44): the newest trailer's `/Size`,
  raised to one more than the highest object number the strict parser sees in the original
  — the keys of the merged cross-reference section, the object-stream containers it names,
  the references in the newest trailer, and the references in every object it fetches
  (`doc.objs.limits`, the document's own open limits; a fetch that fails contributes
  nothing). `/Size` alone is not enough: a file may refer to an object it does not define
  (`Tests/golden/pages/tree.pdf`'s page tree has a dangling kid `99 0 R` with `/Size 11`);
  such a reference reads as `null`, but once an update writes object 99 it resolves to the
  new object, and the result no longer reopens strictly. `Spec.Write.writeUpdate_fresh`: no
  new number is defined or referenced in the original (`RefOrDef`). The new `/Size` must stay
  within `limits.maxObjects + 1` (else `limitExceeded .objects`; so a file with a dangling
  reference at or above `limits.maxObjects` cannot take an update).
* W4. **`/Annots` is rewritten on the page, never in a shared array object.** The page's old
  annotation list is its `/Annots` value: a direct array, or an indirect reference to an
  array (resolved one level, as `Core.Annot.collect` does); absent or `null` is empty. The
  rewritten page dictionary is the old one with `/Annots` set (in place, or appended when
  absent) to a **direct** array: the old elements followed by references to the new
  annotations. An indirect `/Annots` array object is left as it was (it may be shared with
  other pages; rewriting the page is always local). A page stored in an object stream is
  written as an ordinary object (generation 0, as its entry implies).
* W5. **Cross-reference kind follows the original's newest section** (the one at
  `startxref`): a classic table (also for a hybrid file, §7.5.8.4: the update's classic
  trailer has no `/XRefStm`; the old hybrid table and its stream stay in the chain through
  `/Prev`) gets a classic section; an xref stream gets an uncompressed xref stream (no
  `/Filter`; `/W [1 w 2]`, `/Index` runs, an entry for itself), so that a reader which only
  knows xref streams for that file — or a strict reader that rejects a classic section after
  an xref-stream file — still reads it.
* W6. **Trailer.** Classic: `/Size`, then every entry of the old trailer except `/Size`,
  `/Prev` and `/XRefStm`, then `/Prev`. Xref stream: `/Type /XRef`, `/Size`, `/Index`, `/W`,
  then `/Root`, `/Info`, `/ID`, `/Encrypt` (task 9.5f) of the old trailer (the other keys of an xref-stream
  dictionary describe that stream, §7.5.8.2), then `/Prev` and `/Length`.
* W7. **`/ID`** (§14.4): when the old trailer has `/ID [a b]` of two strings, the first is kept
  and the second becomes the MD5 of `b` followed by the bytes of the new objects (a
  deterministic stand-in for "a new value when the file is updated"; no clock or randomness
  in the core). `/Info` is carried over unchanged (no `/ModDate` update).
* W9. **Auxiliary streams** (task 9.5b): besides the annotation dictionaries the caller may
  pass stream objects (`AuxStream`: a dictionary and raw data), e.g. the annotations'
  appearance streams (`/AP /N`). Stream `j` gets object number `size + annotCount + j`,
  generation 0 (after all annotations, before an xref stream), so the caller, which knows
  `size` (`firstNew doc`, W3) and how many annotations it passes, can reference it from
  its annotation dictionaries. The writer sets the stream's `/Length` (`setKey`); the
  dictionary must satisfy the W2 conditions. They are written as stream objects (S1), listed
  in the section, and checked by the self-check (W8) to fetch back exactly.
* W8. **Self-check.** The writer re-parses its own result before returning it, with the same
  strict parser the viewer uses: the chain of `bytes ++ update` must load as the new section
  followed by the old chain (`checkChain`: `startxref` at or after the old end of file, the
  section parses with exactly the expected object numbers, no `/XRefStm`, `/Prev` = the old
  `startxref`, room for one more revision), and `Open.openFile` must open it strictly and
  return every written object exactly (`checkObjects`). On failure the writer returns
  `Error.malformed` instead of bytes. `Spec.Write` derives the conservativity theorem C7 from
  these checks.

* W11. **Removal and supersession** (task 9.5g; `writeUpdate`): the general entry point takes,
  per page (`PageEdit`), references to **remove** from the page's annotation list and
  dictionaries to **add**, and a list of **supersessions** `(num, gen, dict)`: an existing
  object re-emitted under its own number and generation with a new dictionary (ISO 32000-2
  §7.5.6: the newest cross-reference entry for a number wins; the old object stays in the
  earlier revision, which is normal for incremental updates). Conditions (else
  `Error.malformed`): every removed reference occurs in the page's old annotation list; the
  superseded numbers are distinct, below the old `/Size`, not the object of any page, and
  their old object is a dictionary under exactly that generation; the new dictionaries
  satisfy W2. The rewritten page's `/Annots` is the old list without the removed references
  (`PagePlan.kept`: a filter, so every other element — superseded ones included — keeps its
  relative position) followed by the new references. A page whose annotations are only
  superseded is not rewritten (its references do not change). Superseded objects are written
  after the pages' objects and take no new numbers (W3 and W9 count only added annotations).
  Encryption (W10) uses the superseded object's own number and generation. The self-check
  (W8) fetches every superseded object back. `writeAnnots` is `writeUpdate` with add-only
  page edits and no supersessions, so every 9.5a/9.5b/9.5f statement about it keeps its form.

Everything is pure and total (structural recursion only).
-/

namespace SafePdf.Core.Write.Incremental

open SafePdf
open SafePdf.Core.Open (OpenDoc)
open SafePdf.Core.Xref (XrefEntry XrefSection Trailer)
open SafePdf.Core.Write.Serialize

/-! ## Names -/

/-- Key `/Annots`. -/
def nameAnnots : Name := Name.ofString "Annots"
/-- Key `/ID`. -/
def nameID : Name := Name.ofString "ID"
/-- Key `/Info`. -/
def nameInfo : Name := Name.ofString "Info"
/-- Key `/Length`. -/
def nameLength : Name := Name.ofString "Length"

/-! ## Dictionaries -/

/-- Set key `k` to `v`: replace the first entry with key `k`, or append one. -/
def setKey (d : Dict) (k : Name) (v : PdfObject) : Dict :=
  match d with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' = k then (k, v) :: rest else (k', v') :: setKey rest k v

/-- After `setKey`, looking up `k` gives `v`. -/
theorem lookup_setKey (d : Dict) (k : Name) (v : PdfObject) :
    Dict.lookup (setKey d k v) k = some v := by
  induction d with
  | nil => simp [setKey, Dict.lookup]
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    unfold setKey
    split
    · simp [Dict.lookup]
    · rename_i hk
      simp only [Dict.lookup, hk, ↓reduceIte]
      exact ih

/-- `setKey` leaves every other key alone. -/
theorem lookup_setKey_ne (d : Dict) {k k' : Name} (v : PdfObject) (h : k' ≠ k) :
    Dict.lookup (setKey d k v) k' = Dict.lookup d k' := by
  induction d with
  | nil => simp [setKey, Dict.lookup, Ne.symm h]
  | cons e rest ih =>
    obtain ⟨k₀, v₀⟩ := e
    unfold setKey
    split
    · rename_i hk
      subst hk
      simp [Dict.lookup, Ne.symm h]
    · simp only [Dict.lookup]
      split
      · rfl
      · exact ih

/-! ## Annotation lists -/

/-- The annotation list of a page dictionary `pd` of `d` (rule W4): the `/Annots` array,
direct or behind one indirect reference; absent or `null` is empty. -/
def annotItems (d : OpenDoc) (limits : Limits) (pd : Dict) : Except Error (List PdfObject) :=
  match Dict.get? pd nameAnnots with
  | none => .ok []
  | some (.array xs) => .ok xs
  | some (.ref n g) =>
    match d.getObject limits n g with
    | .ok (.obj (.array xs)) => .ok xs
    | .ok (.obj .null) => .ok []
    | .ok _ => .error (.malformed 0 s!"/Annots {n} {g} R is not an array")
    | .error e => .error e
  | some _ => .error (.malformed 0 "/Annots is not an array")

/-- **The annotations of page object `num gen`** in `d`: its dictionary's annotation list
(`annotItems`). The C7 statement is phrased with this function. -/
def annotsOf (d : OpenDoc) (limits : Limits) (num gen : Nat) : Except Error (List PdfObject) :=
  match d.getObject limits num gen with
  | .ok (.obj (.dict pd)) => annotItems d limits pd
  | .ok _ => .error (.malformed 0 s!"page {num} {gen} is not a dictionary")
  | .error e => .error e

/-- `annotItems` with the document's cached fetch (`Doc.getObjectC`, task 13.60): an indirect
`/Annots` in an object stream reuses the container's decode instead of decoding it per page;
equal to `annotItems` on the file (`annotItemsC_eq`). -/
def annotItemsC (doc : Doc.Doc) (limits : Limits) (pd : Dict) : Except Error (List PdfObject) :=
  match Dict.get? pd nameAnnots with
  | none => .ok []
  | some (.array xs) => .ok xs
  | some (.ref n g) =>
    match doc.getObjectC limits n g with
    | .ok (.obj (.array xs)) => .ok xs
    | .ok (.obj .null) => .ok []
    | .ok _ => .error (.malformed 0 s!"/Annots {n} {g} R is not an array")
    | .error e => .error e
  | some _ => .error (.malformed 0 "/Annots is not an array")

/-- **The cached annotation list is the file's** (`Doc.getObjectC_eq`). -/
theorem annotItemsC_eq (doc : Doc.Doc) (limits : Limits) (pd : Dict) :
    annotItemsC doc limits pd = annotItems doc.file limits pd := by
  unfold annotItemsC annotItems
  simp only [Doc.Doc.getObjectC_eq]

/-! ## The first new object number (rule W3, task 13.44) -/

mutual
/-- The object numbers of the references `n g R` in an object, in order (the spec of
`objRefMax`). -/
def objRefs : PdfObject → List Nat
  | .ref n _ => [n]
  | .array xs => listRefs xs
  | .dict es => dictRefs es
  | _ => []

/-- `objRefs` of every member of a list. -/
def listRefs : List PdfObject → List Nat
  | [] => []
  | x :: xs => objRefs x ++ listRefs xs

/-- `objRefs` of every value of a dictionary. -/
def dictRefs : List (Name × PdfObject) → List Nat
  | [] => []
  | (_, v) :: es => objRefs v ++ dictRefs es
end

/-- The references of an object body: those of the object, or of the stream's dictionary
(stream data holds no object references). -/
def bodyRefs : IndirectBody → List Nat
  | .obj o => objRefs o
  | .stream s => dictRefs s.dict

mutual
/-- One more than the highest object number referenced in an object (`0` without
references). -/
def objRefMax : PdfObject → Nat
  | .ref n _ => n + 1
  | .array xs => listRefMax xs
  | .dict es => dictRefMax es
  | _ => 0

/-- `objRefMax` over a list. -/
def listRefMax : List PdfObject → Nat
  | [] => 0
  | x :: xs => max (objRefMax x) (listRefMax xs)

/-- `objRefMax` over a dictionary's values. -/
def dictRefMax : List (Name × PdfObject) → Nat
  | [] => 0
  | (_, v) :: es => max (objRefMax v) (dictRefMax es)
end

/-- `objRefMax` of an object body (`bodyRefs`). -/
def bodyRefMax : IndirectBody → Nat
  | .obj o => objRefMax o
  | .stream s => dictRefMax s.dict

mutual
/-- Every reference of an object is below `objRefMax`. -/
theorem lt_objRefMax : (o : PdfObject) → ∀ m ∈ objRefs o, m < objRefMax o
  | .null, _, h => by simp [objRefs] at h
  | .bool _, _, h => by simp [objRefs] at h
  | .int _, _, h => by simp [objRefs] at h
  | .real _, _, h => by simp [objRefs] at h
  | .string _, _, h => by simp [objRefs] at h
  | .name _, _, h => by simp [objRefs] at h
  | .ref n _, m, h => by
    simp only [objRefs, List.mem_singleton] at h
    simp only [objRefMax]
    omega
  | .array xs, m, h => by
    simp only [objRefs] at h
    simp only [objRefMax]
    exact lt_listRefMax xs m h
  | .dict es, m, h => by
    simp only [objRefs] at h
    simp only [objRefMax]
    exact lt_dictRefMax es m h

/-- Every reference of a list's members is below `listRefMax`. -/
theorem lt_listRefMax : (xs : List PdfObject) → ∀ m ∈ listRefs xs, m < listRefMax xs
  | [], _, h => by simp [listRefs] at h
  | x :: xs, m, h => by
    simp only [listRefs, List.mem_append] at h
    simp only [listRefMax]
    rcases h with h | h
    · have := lt_objRefMax x m h
      omega
    · have := lt_listRefMax xs m h
      omega

/-- Every reference of a dictionary's values is below `dictRefMax`. -/
theorem lt_dictRefMax : (es : List (Name × PdfObject)) → ∀ m ∈ dictRefs es, m < dictRefMax es
  | [], _, h => by simp [dictRefs] at h
  | (_, v) :: es, m, h => by
    simp only [dictRefs, List.mem_append] at h
    simp only [dictRefMax]
    rcases h with h | h
    · have := lt_objRefMax v m h
      omega
    · have := lt_dictRefMax es m h
      omega
end

/-- Every reference of a body is below `bodyRefMax`. -/
theorem lt_bodyRefMax (b : IndirectBody) : ∀ m ∈ bodyRefs b, m < bodyRefMax b := by
  cases b with
  | obj o => exact lt_objRefMax o
  | stream s => exact lt_dictRefMax s.dict

/-- `bodyRefMax` of a fetch result; `0` for an error. -/
def fetchRefMax (r : Except Error IndirectBody) : Nat :=
  match r with
  | .ok b => bodyRefMax b
  | .error _ => 0

/-- What one cross-reference entry `(n, e)` of `doc` contributes to `firstNew`: `n + 1`; for an
object-stream member also its container's number + 1; for an in-use entry or a member, the
references of its body, fetched (cached, `Doc.getObjectC`) under the limits the document was
opened with (`doc.objs.limits`) and under the entry's own generation (any other generation
fetches `null`). A fetch that fails contributes no references. -/
def entryRefMax (doc : Doc.Doc) : Nat × XrefEntry → Nat
  | (n, .inUse _ g) => max (n + 1) (fetchRefMax (doc.getObjectC doc.objs.limits n g))
  | (n, .compressed c _) =>
    max (max (n + 1) (c + 1)) (fetchRefMax (doc.getObjectC doc.objs.limits n 0))
  | (n, .free _ _) => n + 1

/-! ### The `firstNew` pass, one container decode at a time (task 13.60)

`entryRefMax` fetches every object-stream member through `Doc.getObjectC`. A container over its
share of the document's cache and of a call window (`objstm-overshare.pdf`: 8 containers of
130 MiB against 1 GiB / 8) is not kept by either, so the pass decoded it again for every member
(and twice more for the first, see below): 32 decodes, 17 s for that file. The pass now visits the entries ordered by container (`byContainer`, a stable
sort, so the max-fold is unchanged: `Perm.foldl_eq'`) and holds the decode of the current
container (`CSlot`) while it reads that container's members: one decode per container per pass,
and at most one decode held beyond the document's cache and window. The slot decodes with the
container stage itself (`Doc.containerOf`), not through the document's slots: finding a
container over its share in the document's slot and then in the window's costs a decode each
before the fetch decodes it a third time (`Doc.Doc.containerDec`; since task 13.66 the window
is skipped for a container whose cost hint is over the window share, so twice), 24 decodes for
the 8 containers of `objstm-overshare.pdf`; with the container stage the pass makes 8 (5 s).

**Why the pass decodes whole containers (task 13.c6).** The pass needs more than a container's
header (the `/N` pairs before `/First`): `entryRefMax` takes the references of every member's
*body* (W3 must hold for a dangling reference inside an object-stream member:
`Spec.Write.firstNew_getObject`), and the fetch of the last member is valid only if everything
after it up to the end of the decoded data is white space (`ObjStm.getObject`), so the value
`firstNew_eq_W` states depends on all the decoded bytes. A decode capped at `/First` would drop
the members' references (a smaller number, which W3 forbids). Task 13.c6 made the decode itself cheaper instead: back-references
copied as slices and Adler-32 by blocks (`Filter.Flate.copyBack_eq_fast`,
`Filter.Flate.adler32_eq_fast`): `firstNew` on `objstm-overshare.pdf` 5.5 s → 2.1 s (release),
about half of what is left being `Lex.skipWs` over the containers' white-space tails. -/

/-- The document's cached container decoder is the container stage (`Doc.containerOf`), for
every container and offset. -/
theorem containerDec_eq (doc : Doc.Doc) (limits : Limits) (c off : Nat) :
    doc.containerDec limits c off = Doc.containerOf doc.file limits c := by
  unfold Doc.Doc.containerDec
  cases ht : doc.objs.tbl.get[c]? with
  | none => rfl
  | some t =>
    simp only
    split
    · rename_i hlim
      subst hlim
      obtain ⟨s, hs⟩ := doc.objs.h c t ht
      rw [hs]
      exact Doc.slotDec_admitSlot s _ _ (doc.objs.overDec_eq c)
    · rfl

/-- The decode of one container held by the `firstNew` pass (task 13.60): its number and its
container stage under the document's open limits (`Doc.containerOf`), tied to it by the
subtype. -/
abbrev CSlot (doc : Doc.Doc) :=
  { p : Nat × Except Error Xref.ObjStm.ObjStmIx // p.2 = Doc.containerOf doc.file doc.objs.limits p.1 }

/-- The slot for container `c`: the held one when it is `c`'s, else a fresh decode of `c`. -/
def CSlot.forC (doc : Doc.Doc) (s : Option (CSlot doc)) (c : Nat) : CSlot doc :=
  match s with
  | some s => if s.1.1 = c then s else ⟨(c, Doc.containerOf doc.file doc.objs.limits c), rfl⟩
  | none => ⟨(c, Doc.containerOf doc.file doc.objs.limits c), rfl⟩

/-- The container decoder with a held slot: the slot's decode for its container, else the
document's decoder. -/
def CSlot.dec {doc : Doc.Doc} (s : CSlot doc) (c off : Nat) : Except Error Xref.ObjStm.ObjStmIx :=
  if c = s.1.1 then s.1.2 else doc.containerDec doc.objs.limits c off

/-- **A held slot decodes as the document** (`containerDec_eq`). -/
theorem CSlot.dec_eq {doc : Doc.Doc} (s : CSlot doc) : s.dec = doc.containerDec doc.objs.limits := by
  funext c off
  unfold CSlot.dec
  split
  · rename_i h
    subst h
    rw [s.2, containerDec_eq]
  · rfl

/-- `Doc.getObjectC` under the document's open limits, with the held slot as the container
decoder. -/
def CSlot.fetch {doc : Doc.Doc} (s : CSlot doc) (num gen : Nat) : Except Error IndirectBody :=
  match doc.file.lookup num with
  | some (.compressed _ _) =>
    if gen = 0 then
      (Xref.ObjStm.fetchCompressedVia doc.file.lookup doc.objs.limits s.dec num).map
        IndirectBody.obj
    else .ok Core.Open.nullBody
  | _ => doc.file.getObject doc.objs.limits num gen

/-- **The fetch with a held slot is the cached fetch** (so the file's, `Doc.getObjectC_eq`). -/
theorem CSlot.fetch_eq {doc : Doc.Doc} (s : CSlot doc) (num gen : Nat) :
    s.fetch num gen = doc.getObjectC doc.objs.limits num gen := by
  unfold CSlot.fetch Doc.Doc.getObjectC
  rw [s.dec_eq]
  rcases doc.file.lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- One step of the `firstNew` pass: the running maximum with entry `x`'s contribution
(`entryRefMax`), a member read through the slot of its container (kept for the next step). -/
def scanStep (doc : Doc.Doc) (st : Nat × Option (CSlot doc)) (x : Nat × XrefEntry) :
    Nat × Option (CSlot doc) :=
  match x with
  | (n, .compressed c _) =>
    let s := CSlot.forC doc st.2 c
    (max st.1 (max (max (n + 1) (c + 1)) (fetchRefMax (s.fetch n 0))), some s)
  | x => (max st.1 (entryRefMax doc x), st.2)

/-- A step adds exactly the entry's contribution. -/
theorem scanStep_fst (doc : Doc.Doc) (st : Nat × Option (CSlot doc)) (x : Nat × XrefEntry) :
    (scanStep doc st x).1 = max st.1 (entryRefMax doc x) := by
  obtain ⟨n, e⟩ := x
  cases e with
  | inUse _ _ => rfl
  | free _ _ => rfl
  | compressed c i =>
    simp only [scanStep, entryRefMax, CSlot.fetch_eq]

/-- **The pass is the max-fold of the contributions**, whatever slot it starts with. -/
theorem foldl_scanStep (doc : Doc.Doc) :
    ∀ (l : List (Nat × XrefEntry)) (st : Nat × Option (CSlot doc)),
      (l.foldl (scanStep doc) st).1 = l.foldl (fun acc x => max acc (entryRefMax doc x)) st.1
  | [], _ => rfl
  | x :: xs, st => by
    simp only [List.foldl_cons]
    rw [foldl_scanStep doc xs, scanStep_fst]

/-- The sort key of an entry: one more than its container for a member, `0` otherwise. -/
def containerKey : XrefEntry → Nat
  | .compressed c _ => c + 1
  | _ => 0

/-- The entries ordered by container (stable: the other entries first, in their order, then
each container's members in their order). -/
def byContainer (es : List (Nat × XrefEntry)) : List (Nat × XrefEntry) :=
  es.mergeSort fun a b => decide (containerKey a.2 ≤ containerKey b.2)

/-- The max-fold over the entries ordered by container is the max-fold over the entries. -/
theorem foldl_byContainer (f : Nat × XrefEntry → Nat) (es : List (Nat × XrefEntry)) (init : Nat) :
    (byContainer es).foldl (fun acc x => max acc (f x)) init =
      es.foldl (fun acc x => max acc (f x)) init :=
  (List.mergeSort_perm es _).foldl_eq' (fun _ _ _ _ z => by omega) init

/-- The `firstNew` pass on the document it is given (task 13.60): the entries ordered by
container, one container decode held at a time (`scanStep`). Not inlined, so that the windowed
document `firstNew` passes is made once, before the call (13.28). -/
@[noinline] def firstNewOn (doc : Doc.Doc) : Nat :=
  ((byContainer doc.file.xref.entries).foldl (scanStep doc)
    (max doc.file.trailer.size (dictRefMax doc.file.trailer.dict), none)).1

/-- **The first object number of an update** (rule W3, task 13.44): the old trailer's
`/Size`, raised above every object number the strict parser sees in the original — every
key of the merged cross-reference section, every object-stream container named by it, every
reference in the newest trailer, and every reference in every object it fetches. A file may
refer to an object that it does not define (a dangling `99 0 R`, read as `null`); numbering
new objects from `/Size` alone could give such a reference a target. One pass over the
section, one (cached) fetch per entry; the bound is `firstNew_getObject` and friends in
`Spec.Write`. The pass runs on the document with a fresh object-stream call window
(`Doc.Doc.withWindow`, task 13.53: a container over its share of the document's cache was
decoded once per member) and visits the members container by container, holding one decode
(`firstNewOn`, task 13.60: a container over the window's share too was still decoded once per
member); `firstNew_eq_W`. -/
def firstNew (doc : Doc.Doc) : Nat :=
  firstNewOn doc.withWindow

/-- `firstNew` is the pass on the document itself (the call window and the order of the pass
change nothing: `Doc.Doc.withWindow_eq`, `foldl_scanStep`, `foldl_byContainer`). -/
theorem firstNew_eq_W (doc : Doc.Doc) :
    firstNew doc = doc.file.xref.entries.foldl (fun acc x => max acc (entryRefMax doc x))
      (max doc.file.trailer.size (dictRefMax doc.file.trailer.dict)) := by
  unfold firstNew firstNewOn
  rw [Doc.Doc.withWindow_eq, foldl_scanStep, foldl_byContainer]

/-- A max-fold is at least its start. -/
theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    have := le_foldl_max f xs (max acc (f x))
    omega

/-- A max-fold is at least every value. -/
theorem le_foldl_max_of_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat) {x : α}, x ∈ l → f x ≤ l.foldl (fun a x => max a (f x)) acc
  | [], _, _, h => by cases h
  | y :: ys, acc, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have := le_foldl_max f ys (max acc (f x))
      omega
    · exact le_foldl_max_of_mem f ys _ h

/-- `firstNew` is at least the old `/Size`. -/
theorem size_le_firstNew (doc : Doc.Doc) : doc.file.trailer.size ≤ firstNew doc := by
  have := le_foldl_max (entryRefMax doc) doc.file.xref.entries
    (max doc.file.trailer.size (dictRefMax doc.file.trailer.dict))
  rw [firstNew_eq_W]
  omega

/-- Every reference of the newest trailer is below `firstNew`. -/
theorem trailer_lt_firstNew (doc : Doc.Doc) :
    ∀ m ∈ dictRefs doc.file.trailer.dict, m < firstNew doc := by
  intro m hm
  have h1 := lt_dictRefMax _ m hm
  have := le_foldl_max (entryRefMax doc) doc.file.xref.entries
    (max doc.file.trailer.size (dictRefMax doc.file.trailer.dict))
  rw [firstNew_eq_W]
  omega

/-- An entry's contribution is at most `firstNew`. -/
theorem entryRefMax_le_firstNew (doc : Doc.Doc) {x : Nat × XrefEntry}
    (hx : x ∈ doc.file.xref.entries) : entryRefMax doc x ≤ firstNew doc := by
  rw [firstNew_eq_W]
  exact le_foldl_max_of_mem (entryRefMax doc) _ _ hx

/-! ## The plan -/

/-- Annotations to add: per page index, the annotation dictionaries, in order. -/
abbrev Marks := List (Nat × List Dict)

/-- An auxiliary stream object written with the annotations (rule W9): its dictionary
(`/Length` is set by the writer) and its raw data. -/
structure AuxStream where
  /-- The stream dictionary (without `/Length`, or with any value: it is overwritten). -/
  dict : Dict
  /-- The raw stream data (no filter is applied). -/
  data : List UInt8
  deriving Repr, Inhabited, DecidableEq

/-- The dictionary written for an auxiliary stream: `/Length` set to the data length. -/
def AuxStream.fullDict (a : AuxStream) : Dict := setKey a.dict nameLength (.int a.data.length)

/-- The body the strict parser must return for an auxiliary stream. -/
def AuxStream.body (a : AuxStream) : IndirectBody := .stream ⟨a.fullDict, ⟨a.data.toArray⟩⟩

/-- The body the strict parser must return for an auxiliary stream of a document with
decryption state `st` (rule W10): the stream's dictionary with `/Length` set to the length of
the *written* data (`Encrypt.encLen`), and its plaintext data. -/
def auxBody (st : Option Crypt.State) (a : AuxStream) : IndirectBody :=
  .stream ⟨setKey a.dict nameLength (.int (Encrypt.encLen st a.dict a.data.length)),
    ⟨a.data.toArray⟩⟩

/-- Without encryption, `auxBody` is the stream's own body (rule W9). -/
theorem auxBody_none (a : AuxStream) : auxBody none a = a.body := rfl

/-- Number auxiliary streams consecutively from `n` (rule W9). -/
def numberAux : Nat → List AuxStream → List (Nat × AuxStream)
  | _, [] => []
  | n, a :: as => (n, a) :: numberAux (n + 1) as

/-- Number dictionaries consecutively from `n`. -/
def numberFrom : Nat → List Dict → List (Nat × Dict)
  | _, [] => []
  | n, m :: ms => (n, m) :: numberFrom (n + 1) ms

/-- The changes to one page (rule W11): references to remove from its annotation list, and
annotation dictionaries to add. -/
structure PageEdit where
  /-- The page index. -/
  index : Nat
  /-- References `(num, gen)` to remove from the page's annotation list. -/
  remove : List (Nat × Nat) := []
  /-- Annotation dictionaries to add, in order. -/
  add : List Dict := []
  deriving Repr, Inhabited

/-- The changes of an update, page by page (rule W11). -/
abbrev Edits := List PageEdit

/-- A supersession (rule W11): object number, generation, and the new dictionary. -/
abbrev Supersede := Nat × Nat × Dict

/-- The page edit of an add-only page (`writeAnnots`). -/
def PageEdit.ofMarks (pm : Nat × List Dict) : PageEdit := ⟨pm.1, [], pm.2⟩

/-- The reference objects of `(num, gen)` pairs. -/
def refObjs (rs : List (Nat × Nat)) : List PdfObject := rs.map fun r => .ref r.1 r.2

/-- What happens to one page. -/
structure PagePlan where
  /-- The page index in `marks`. -/
  index : Nat
  /-- The page object number. -/
  num : Nat
  /-- The page generation. -/
  gen : Nat
  /-- The original page dictionary. -/
  dict : Dict
  /-- Its original annotation list (`annotItems`). -/
  old : List PdfObject
  /-- The new annotations with their object numbers. -/
  annots : List (Nat × Dict)
  /-- The references removed from the annotation list (rule W11; empty for `writeAnnots`). -/
  removed : List PdfObject := []

/-- References to the new annotations of a page. -/
def PagePlan.refs (pp : PagePlan) : List PdfObject := pp.annots.map fun a => .ref a.1 0

/-- The old annotations that stay (rule W11): the old list without the removed references,
in their order. -/
def PagePlan.kept (pp : PagePlan) : List PdfObject :=
  pp.old.filter fun o => decide (o ∉ pp.removed)

/-- The rewritten page dictionary (rules W4, W11). -/
def PagePlan.newDict (pp : PagePlan) : Dict :=
  setKey pp.dict nameAnnots (.array (pp.kept ++ pp.refs))

/-- The objects written for a page: its annotations, then the page. -/
def PagePlan.objects (pp : PagePlan) : List (Nat × Nat × PdfObject) :=
  pp.annots.map (fun a => (a.1, 0, .dict a.2)) ++ [(pp.num, pp.gen, .dict pp.newDict)]

/-- An annotation dictionary the printer writes back exactly (rule W2). -/
def markOk (limits : Limits) (m : Dict) : Bool :=
  (PdfObject.dict m).isCanonical && Print.refsInRange (.dict m) &&
    decide ((PdfObject.dict m).depth ≤ limits.maxObjectDepth)

/-- Plan one page edit (rules W4, W11): look the page up, read its dictionary and
annotation list, check that the removed references occur in it, number the new annotations
from `next`. The page and an indirect `/Annots` are fetched through the document's cached
fetch (`Doc.getObjectC`, `annotItemsC`; task 13.60: the file's plain fetch decoded a page's
object stream once per page, 34 s for 7,500 pages of `Tests/adversarial/objstm-pages.pdf`),
equal to the file's (`Doc.getObjectC_eq`, `annotItemsC_eq`). -/
def planEditPage (limits : Limits) (doc : Doc.Doc) (next : Nat) (pe : PageEdit) :
    Except Error PagePlan :=
  match doc.pages[pe.index]? with
  | none => .error (.malformed 0 s!"page index {pe.index} out of range")
  | some p =>
    if pe.add.all (markOk limits) then
      match doc.getObjectC limits p.num p.gen with
      | .ok (.obj (.dict pd)) =>
        match annotItemsC doc limits pd with
        | .ok old =>
          if (refObjs pe.remove).all (fun r => decide (r ∈ old)) then
            .ok { index := pe.index, num := p.num, gen := p.gen, dict := pd, old,
                  annots := numberFrom next pe.add, removed := refObjs pe.remove }
          else .error (.malformed 0 s!"a removed annotation is not on page index {pe.index}")
        | .error e => .error e
      | .ok _ => .error (.malformed 0 s!"page {p.num} {p.gen} is not a dictionary")
      | .error e => .error e
    else .error (.malformed 0 "annotation dictionary is not canonical or nests too deep")

/-- Plan all page edits; annotation numbers continue from `next`. -/
def planEditPages (limits : Limits) (doc : Doc.Doc) : Nat → Edits → Except Error (List PagePlan)
  | _, [] => .ok []
  | next, pe :: rest =>
    match planEditPage limits doc next pe with
    | .error e => .error e
    | .ok pp =>
      match planEditPages limits doc (next + pe.add.length) rest with
      | .error e => .error e
      | .ok pps => .ok (pp :: pps)

/-- Plan one page of `writeAnnots` (an add-only `PageEdit`). -/
def planPage (limits : Limits) (doc : Doc.Doc) (next : Nat) (pm : Nat × List Dict) :
    Except Error PagePlan :=
  planEditPage limits doc next (PageEdit.ofMarks pm)

/-- Plan all pages of `writeAnnots`; annotation numbers continue from `next`. -/
def planPages (limits : Limits) (doc : Doc.Doc) (next : Nat) (marks : Marks) :
    Except Error (List PagePlan) :=
  planEditPages limits doc next (marks.map PageEdit.ofMarks)

/-- Whether a supersession is acceptable (rule W11): below `size`, not a page object, its new
dictionary passes W2, and its old object is a dictionary under that generation (fetched
through the cached fetch `Doc.getObjectC`, task 13.60). -/
def supOk (limits : Limits) (doc : Doc.Doc) (size : Nat) (s : Supersede) : Bool :=
  decide (s.1 < size) && doc.pages.all (fun p => p.num != s.1) && markOk limits s.2.2 &&
    match doc.getObjectC limits s.1 s.2.1 with
    | .ok (.obj (.dict _)) => true
    | _ => false

/-- The whole update, before layout. -/
structure Plan where
  /-- The original `startxref` offset (the new `/Prev`). -/
  start : Nat
  /-- Whether the update's section is an xref stream (rule W5). -/
  stream : Bool
  /-- The first new object number (rule W3): `firstNew`, the original trailer's `/Size` raised
  above every object number the original defines or refers to (task 13.44). -/
  size : Nat
  /-- The pages to rewrite. -/
  pages : List PagePlan
  /-- The original trailer dictionary. -/
  trailer : Dict
  /-- The auxiliary streams with their object numbers (rule W9). -/
  aux : List (Nat × AuxStream) := []
  /-- The superseded objects: number, generation, new dictionary (rule W11). -/
  sups : List Supersede := []
  /-- The document's decryption state (rule W10; `none` when unencrypted). -/
  crypt : Option Crypt.State := none
  /-- The objects as written (encrypted under `crypt`; rule W10), in write order. -/
  wire : List (Nat × Nat × PdfObject) := []
  /-- The auxiliary streams as written: number, dictionary with `/Length`, data (rule W10). -/
  auxWire : List (Nat × Dict × List UInt8) := []

/-- The superseded objects as `(num, gen, object)` (rule W11). -/
def supObjects (sups : List Supersede) : List (Nat × Nat × PdfObject) :=
  sups.map fun s => (s.1, s.2.1, .dict s.2.2)

/-- The objects of the update, in write order: the pages' objects, then the superseded
objects (rule W11). -/
def Plan.objects (p : Plan) : List (Nat × Nat × PdfObject) :=
  p.pages.flatMap PagePlan.objects ++ supObjects p.sups

/-- The number of new annotation objects. -/
def Plan.annotCount (p : Plan) : Nat := (p.pages.map fun pp => pp.annots.length).sum

/-- The object number of the update's xref stream (rule W5; unused for a classic section). -/
def Plan.xrefNum (p : Plan) : Nat := p.size + p.annotCount + p.aux.length

/-- The new `/Size`. -/
def Plan.newSize (p : Plan) : Nat := p.xrefNum + (if p.stream then 1 else 0)

/-- The bodies the strict parser must return for the auxiliary streams (rule W10). -/
def Plan.auxExpected (p : Plan) : List (Nat × IndirectBody) :=
  p.aux.map fun a => (a.1, auxBody p.crypt a.2)

/-- One object as written (rule W10): encrypted under `st`, if any. -/
def wireObject (st : Option Crypt.State) (seed : ByteArray) (o : Nat × Nat × PdfObject) :
    Except Error (Nat × Nat × PdfObject) :=
  match st with
  | none => .ok o
  | some s =>
    match Encrypt.encryptObject s o.1 o.2.1 o.2.2 seed with
    | .ok o' => .ok (o.1, o.2.1, o')
    | .error e => .error e

/-- One auxiliary stream as written (rules W9, W10): dictionary (strings encrypted under `st`)
with `/Length` of the written data, and the (encrypted) data. -/
def wireAux (st : Option Crypt.State) (seed : ByteArray) (a : Nat × AuxStream) :
    Except Error (Nat × Dict × List UInt8) :=
  match st with
  | none => .ok (a.1, a.2.fullDict, a.2.data)
  | some s =>
    match Encrypt.encryptStream s a.1 0 a.2.dict a.2.data seed with
    | .ok (d, data) => .ok (a.1, setKey d nameLength (.int data.length), data)
    | .error e => .error e

/-- Whether a list of numbers has no repetition, with the set `seen` of the numbers met so far
(tail-recursive). -/
def nodupAux (seen : Std.TreeMap Nat Unit compare) : List Nat → Bool
  | [] => true
  | x :: xs => if seen.contains x then false else nodupAux (seen.insert x ()) xs

/-- `nodupAux` decides `Nodup` of the list together with its disjointness from `seen`. -/
theorem nodupAux_iff : ∀ (l : List Nat) (seen : Std.TreeMap Nat Unit compare),
    nodupAux seen l = true ↔ l.Nodup ∧ ∀ x ∈ l, seen.contains x = false
  | [], _ => by simp [nodupAux]
  | x :: xs, seen => by
    unfold nodupAux
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro _ h
      simp [hx] at h
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, nodupAux_iff xs, List.nodup_cons,
        List.mem_cons, forall_eq_or_imp, Std.TreeMap.contains_insert]
      simp only [Bool.not_eq_true] at hx
      constructor
      · rintro ⟨hn, hall⟩
        refine ⟨⟨fun hm => ?_, hn⟩, trivial, fun a ha => ?_⟩
        · have := hall x hm
          simp at this
        · have := hall a ha
          simp only [Bool.or_eq_false_iff] at this
          exact this.2
      · rintro ⟨⟨hnm, hn⟩, -, hall⟩
        refine ⟨hn, fun a ha => ?_⟩
        simp only [Bool.or_eq_false_iff, hall a ha, and_true, beq_eq_false_iff_ne, ne_eq,
          Nat.compare_eq_eq]
        rintro rfl
        exact hnm ha

/-- **Whether a list of numbers has no repetition** (task 13.60): `decide l.Nodup` (quadratic,
one membership test per element) in linear-logarithmic time (`nodupNat_eq`); the planning
checks the page indices and the superseded numbers with it (32,768 page edits: 5 s before). -/
def nodupNat (l : List Nat) : Bool := nodupAux ∅ l

/-- `nodupNat` is `decide Nodup`. -/
theorem nodupNat_eq (l : List Nat) : nodupNat l = decide l.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, nodupNat, nodupAux_iff]
  simp [Std.TreeMap.contains_emptyc]

/-- The planning of `planUpdate` on the document it is given, with the first new object number
`base` already computed (`hb`: it is `firstNew doc`; task 13.60, so that `writeMarks` and
`writeEdits` compute it once for their own numbering and the plan). Not inlined, so that the
windowed document `planUpdate` passes is made once, before the call, and every fetch of the plan
goes through the same window (a windowed document bound by `let` and captured by a closure can
be rebuilt per fetch in compiled code, 13.28). -/
@[noinline] def planUpdateAt (limits : Limits) (doc : Doc.Doc) (base : Nat)
    (_hb : base = firstNew doc) (edits : Edits) (sups : List Supersede) (aux : List AuxStream)
    (ivSeed : ByteArray) : Except Error Plan :=
  let d := doc.file
  if d.repaired then .error (.unsupported "incremental update of a repaired document")
  else if d.trailer.encrypted && d.crypt.isNone then
    .error (.unsupported "incremental update of an encrypted document without decryption state")
  else if !nodupNat (edits.map PageEdit.index) then
    .error (.malformed 0 "a page index occurs twice in the marks")
  else if !aux.all (fun a => markOk limits a.fullDict) then
    .error (.malformed 0 "auxiliary stream dictionary is not canonical or nests too deep")
  else if !nodupNat (sups.map Prod.fst) then
    .error (.malformed 0 "an object is superseded twice")
  else if !sups.all (supOk limits doc d.trailer.size) then
    .error (.malformed 0 "a superseded object is not an existing non-page dictionary, or its new dictionary is not canonical")
  else
    match Xref.findStartxref d.bytes with
    | .error e => .error e
    | .ok start =>
      match planEditPages limits doc base edits with
      | .error e => .error e
      | .ok pps =>
        let n0 := base + (pps.map fun pp => pp.annots.length).sum
        let p : Plan := ⟨start, !Xref.matchAt d.bytes start Xref.kwXref, base, pps,
          d.trailer.dict, numberAux n0 aux, sups, d.crypt, [], []⟩
        if limits.maxObjects + 1 < p.newSize then .error (.limitExceeded .objects)
        else
          match p.objects.mapM (wireObject d.crypt ivSeed),
            p.aux.mapM (wireAux d.crypt ivSeed) with
          | .ok w, .ok wa => .ok { p with wire := w, auxWire := wa }
          | .error e, _ => .error e
          | _, .error e => .error e

/-- `planUpdateAt` with `firstNew` of the document it is given (task 13.60). -/
@[noinline] def planUpdateOn (limits : Limits) (doc : Doc.Doc) (edits : Edits)
    (sups : List Supersede) (aux : List AuxStream) (ivSeed : ByteArray) : Except Error Plan :=
  planUpdateAt limits doc (firstNew doc) rfl edits sups aux ivSeed

/-- `planUpdateAt` is `planUpdateOn` for every `base` equal to `firstNew doc`. -/
theorem planUpdateAt_eq (limits : Limits) (doc : Doc.Doc) (base : Nat) (hb : base = firstNew doc)
    (edits : Edits) (sups : List Supersede) (aux : List AuxStream) (ivSeed : ByteArray) :
    planUpdateAt limits doc base hb edits sups aux ivSeed =
      planUpdateOn limits doc edits sups aux ivSeed := by
  subst hb
  rfl

/-- **Planning** (rules W1–W3, W9–W11): checks the input and reads the pages. `ivSeed`
feeds the AES IVs of an encrypted document (rule W10, `Encrypt` rule E3'). Runs on the
document with a fresh object-stream call window (`Doc.Doc.withWindow`, tasks 13.53, 13.60), so
the pages, the superseded objects and the `firstNew` pass share one window; equal to the plan
on the document itself (`planUpdate_eq`). -/
def planUpdate (limits : Limits) (doc : Doc.Doc) (edits : Edits) (sups : List Supersede)
    (aux : List AuxStream := []) (ivSeed : ByteArray := ByteArray.empty) : Except Error Plan :=
  planUpdateOn limits doc.withWindow edits sups aux ivSeed

/-- `planUpdate` is the planning on the document itself (the call window changes nothing,
`Doc.Doc.withWindow_eq`). -/
theorem planUpdate_eq (limits : Limits) (doc : Doc.Doc) (edits : Edits) (sups : List Supersede)
    (aux : List AuxStream) (ivSeed : ByteArray) :
    planUpdate limits doc edits sups aux ivSeed = planUpdateOn limits doc edits sups aux ivSeed := by
  unfold planUpdate
  rw [Doc.Doc.withWindow_eq]

/-- **Planning for `writeAnnots`** (rules W1–W3, W9): add-only page edits, no supersessions. -/
def plan (limits : Limits) (doc : Doc.Doc) (marks : Marks) (aux : List AuxStream := [])
    (ivSeed : ByteArray := ByteArray.empty) : Except Error Plan :=
  planUpdate limits doc (marks.map PageEdit.ofMarks) [] aux ivSeed

/-! ## Layout -/

/-- Write the objects starting at byte offset `pos`: the entries `(num, offset, gen)` and the
bytes. -/
def emit (pos : Nat) : List (Nat × Nat × PdfObject) → List (Nat × Nat × Nat) × List UInt8
  | [] => ([], [])
  | (n, g, o) :: rest =>
    let b := indirect n g o
    let r := emit (pos + b.length) rest
    ((n, pos, g) :: r.1, b ++ r.2)

/-- Write the auxiliary streams (as written, rule W10) starting at byte offset `pos`
(rule W9). -/
def emitAux (pos : Nat) : List (Nat × Dict × List UInt8) → List (Nat × Nat × Nat) × List UInt8
  | [] => ([], [])
  | (n, d, data) :: rest =>
    let b := streamObj n 0 d data
    let r := emitAux (pos + b.length) rest
    ((n, pos, 0) :: r.1, b ++ r.2)

/-- Sort entries by object number. -/
def sortEntries (es : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  es.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- Rule W7: a new second `/ID` string. -/
def bumpId (d : Dict) (seed : List UInt8) : Dict :=
  match Dict.get? d nameID with
  | some (.array [.string a, .string b]) =>
    setKey d nameID (.array [.string a, .string (Crypt.Md5.md5 (b ++ seed.toByteArray))])
  | _ => d

/-- Rule W6, classic: the old trailer without `/Size`, `/Prev`, `/XRefStm`. -/
def carriedClassic (d : Dict) : Dict :=
  d.filter fun e => e.1 != Xref.nameSize && e.1 != Xref.namePrev && e.1 != Xref.nameXRefStm

/-- Rule W6, xref stream: `/Root`, `/Info`, `/ID`, `/Encrypt` of the old trailer. -/
def carriedStream (d : Dict) : Dict :=
  d.filter fun e => e.1 == Xref.nameRoot || e.1 == nameInfo || e.1 == nameID ||
    e.1 == Xref.nameEncrypt

/-- The object numbers of the update's section, ascending. -/
def Plan.keys (p : Plan) : List Nat :=
  (p.objects.map (·.1) ++ p.aux.map (·.1) ++ (if p.stream then [p.xrefNum] else [])).mergeSort
    fun a b => decide (a ≤ b)

/-- **The update bytes** for an original of `base` bytes. -/
def update (base : Nat) (p : Plan) : List UInt8 :=
  let objStart := base + 1
  let r0 := emit objStart p.wire
  let ra := emitAux (objStart + r0.2.length) p.auxWire
  let r := (r0.1 ++ ra.1, r0.2 ++ ra.2)
  let xoff := objStart + r.2.length
  if p.stream then
    let es := sortEntries ((p.xrefNum, xoff, 0) :: r.1)
    let w2 := byteWidth xoff
    let data := streamRows w2 es
    let d : Dict :=
      [(Xref.Stream.nameType, .name Xref.Stream.nameXRef), (Xref.nameSize, .int p.newSize),
        (Xref.Stream.nameIndex, .array (streamIndex es)),
        (Xref.Stream.nameW, .array [.int 1, .int w2, .int 2])] ++
      bumpId (carriedStream p.trailer) r.2 ++
      [(Xref.namePrev, .int p.start), (nameLength, .int data.length)]
    lf ++ r.2 ++ streamObj p.xrefNum 0 d data ++ tail xoff
  else
    let es := sortEntries r.1
    let tr : Dict := [(Xref.nameSize, .int p.newSize)] ++
      bumpId (carriedClassic p.trailer) r.2 ++ [(Xref.namePrev, .int p.start)]
    lf ++ r.2 ++ xrefTable es tr ++ tail xoff

/-! ## Self-check (rule W8) -/

/-- The chain check: the result loads as one new section in front of the old chain. -/
def checkChain (limits : Limits) (bytes out : ByteArray) (start : Nat) (keys : List Nat) :
    Bool :=
  match Xref.findStartxref bytes, Xref.Chain.loadChain limits bytes, Xref.findStartxref out with
  | .ok s, .ok revs, .ok off' =>
    decide (s = start) && decide (bytes.size ≤ off') &&
      decide (revs.length + 1 ≤ limits.maxRevisions) &&
      match Xref.Chain.parseSection limits out off' with
      | .ok (sec', tr') =>
        decide (Xref.Chain.hybridStm out off' tr' = none) && decide (tr'.prev? = some start) &&
          decide (sec'.entries.map Prod.fst = keys)
      | .error _ => false
  | _, _, _ => false

/-- Whether a fetch returned exactly the direct object `o`. -/
def bodyIs (r : Except Error IndirectBody) (o : PdfObject) : Bool :=
  match r with
  | .ok b => decide (b = .obj o)
  | .error _ => false

/-- Whether a fetch returned exactly the body `b` (rule W9: an auxiliary stream). -/
def auxIs (r : Except Error IndirectBody) (b : IndirectBody) : Bool :=
  match r with
  | .ok b' => decide (b' = b)
  | .error _ => false

/-- Whether two decryption states agree (rule W10): both absent, or the same file key,
string and stream methods and encryption-dictionary object. -/
def sameCrypt : Option Crypt.State → Option Crypt.State → Bool
  | none, none => true
  | some a, some b =>
    a.fileKey.data == b.fileKey.data && decide (a.handler.strF = b.handler.strF) &&
      decide (a.handler.stmF = b.handler.stmF) && decide (a.encRef = b.encRef)
  | _, _ => false

/-- Whether two security handlers agree in every field (rule W10, task 9.5e2): algorithm,
revision, key length, permissions, the `/O` `/U` `/OE` `/UE` `/Perms` strings,
`/EncryptMetadata`, the stream and string methods and the named crypt filters. -/
def sameHandler (a b : Crypt.Handler) : Bool :=
  decide (a.v = b.v) && decide (a.r = b.r) && decide (a.keyLen = b.keyLen) &&
    decide (a.p = b.p) && decide (a.o.data = b.o.data) && decide (a.u.data = b.u.data) &&
    decide (a.oe.data = b.oe.data) && decide (a.ue.data = b.ue.data) &&
    decide (a.perms.data = b.perms.data) && decide (a.encryptMetadata = b.encryptMetadata) &&
    decide (a.stmF = b.stmF) && decide (a.strF = b.strF) && decide (a.filters = b.filters)

/-- Whether two decryption states are equal in every field (rule W10, task 9.5e2): both
absent, or the same handler (`sameHandler`), file key, encryption-dictionary object and
`/Perms` result. Stronger than `sameCrypt`; the self-check uses both. -/
def sameState : Option Crypt.State → Option Crypt.State → Bool
  | none, none => true
  | some a, some b =>
    sameHandler a.handler b.handler && decide (a.fileKey.data = b.fileKey.data) &&
      decide (a.encRef = b.encRef) && decide (a.permsOk = b.permsOk)
  | _, _ => false

/-- The object check: the result opens strictly with exactly the decryption state `crypt`
of the original (`sameCrypt`, and since task 9.5e2 `sameState`: every field, so the
`/Encrypt` dictionary the result is read with — direct in the update's trailer or an
indirect object — defines the same handler) and returns every written object and every
auxiliary stream (as decrypted bodies, rule W10). -/
def checkObjects (limits : Limits) (out : ByteArray) (objs : List (Nat × Nat × PdfObject))
    (aux : List (Nat × IndirectBody) := []) (crypt : Option Crypt.State := none) : Bool :=
  match Open.openFile limits out with
  | .ok d' => !d'.repaired && objs.all (fun o => bodyIs (d'.getObject limits o.1 o.2.1) o.2.2) &&
      aux.all (fun a => auxIs (d'.getObject limits a.1 0) a.2) && sameCrypt d'.crypt crypt &&
      sameState d'.crypt crypt
  | .error _ => false

/-! ## Entry point -/

/-- The result bytes of a plan: the original followed by the update. -/
def result (bytes : ByteArray) (p : Plan) : ByteArray :=
  bytes ++ ⟨(update bytes.size p).toArray⟩

/-- **General entry point** (Plan.md C7, rule W11). Apply `edits` (per page: references
removed from `/Annots`, annotations added) and `sups` (objects superseded under their own
number and generation) to the opened document `doc` as one incremental update:
`doc.file.bytes ++ update`, self-checked by the strict parser (rule W8). `aux` are extra
stream objects (rule W9). `ivSeed` feeds the AES IVs of an encrypted document (rule W10;
the viewer passes fresh OS randomness, task 12.4). -/
def writeUpdate (limits : Limits) (doc : Doc.Doc) (edits : Edits) (sups : List Supersede)
    (aux : List AuxStream := []) (ivSeed : ByteArray := ByteArray.empty) :
    Except Error ByteArray :=
  match planUpdate limits doc edits sups aux ivSeed with
  | .error e => .error e
  | .ok p =>
    let out := result doc.file.bytes p
    if checkChain limits doc.file.bytes out p.start p.keys &&
      checkObjects limits out p.objects p.auxExpected p.crypt
    then .ok out
    else .error (.malformed doc.file.bytes.size
      "incremental update failed its strict re-parse (internal writer error)")

/-- `writeUpdate` with the first new object number `base` already computed (`hb`: it is
`firstNew doc`; task 13.60): `Annots.writeMarks` and `Annots.writeEdits` number their
annotations from it and pass it on, so the `firstNew` pass (one decode of every object-stream
container) runs once per write. Equal to `writeUpdate` (`writeUpdateAt_eq`). -/
def writeUpdateAt (limits : Limits) (doc : Doc.Doc) (base : Nat) (hb : base = firstNew doc)
    (edits : Edits) (sups : List Supersede) (aux : List AuxStream) (ivSeed : ByteArray) :
    Except Error ByteArray :=
  match planUpdateAt limits doc.withWindow base (by rw [Doc.Doc.withWindow_eq]; exact hb) edits
      sups aux ivSeed with
  | .error e => .error e
  | .ok p =>
    let out := result doc.file.bytes p
    if checkChain limits doc.file.bytes out p.start p.keys &&
      checkObjects limits out p.objects p.auxExpected p.crypt
    then .ok out
    else .error (.malformed doc.file.bytes.size
      "incremental update failed its strict re-parse (internal writer error)")

/-- **`writeUpdateAt` is `writeUpdate`** for every `base` equal to `firstNew doc`. -/
theorem writeUpdateAt_eq (limits : Limits) (doc : Doc.Doc) (base : Nat)
    (hb : base = firstNew doc) (edits : Edits) (sups : List Supersede) (aux : List AuxStream)
    (ivSeed : ByteArray) :
    writeUpdateAt limits doc base hb edits sups aux ivSeed =
      writeUpdate limits doc edits sups aux ivSeed := by
  unfold writeUpdateAt writeUpdate
  rw [planUpdateAt_eq]
  rfl

/-- **Entry point** (Plan.md C7). Append `marks` to the opened document `doc` as an
incremental update: `doc.file.bytes ++ update`, self-checked by the strict parser (rule W8).
`aux` are extra stream objects (rule W9; appearance streams, task 9.5b). It is `writeUpdate`
with add-only page edits and no supersessions (rule W11); `ivSeed` as for `writeUpdate`. -/
def writeAnnots (limits : Limits) (doc : Doc.Doc) (marks : Marks) (aux : List AuxStream := [])
    (ivSeed : ByteArray := ByteArray.empty) : Except Error ByteArray :=
  writeUpdate limits doc (marks.map PageEdit.ofMarks) [] aux ivSeed


end SafePdf.Core.Write.Incremental
