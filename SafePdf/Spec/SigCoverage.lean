import SafePdf.Core.Sig.Coverage
import SafePdf.Spec.WritePrefix
import SafePdf.Spec.PrefixStableRev

/-!
# The signature coverage theorem (tasks 14.7, 14.15)

Plan.md §6 Phase 14 ("ByteRange + the coverage theorem (the payoff)": the signature covers
revisions 0..i, and the object-level differences between revision i and the displayed
document are enumerated — the anti-shadow-attack property), §4 S6 (unambiguous
interpretation across incremental updates); ISO 32000-2 §12.8.1, §7.5.6. The checks are
`Core.Sig.Coverage`; the revision model is `Spec.Unambiguous` (newest revision wins) and
`Spec.PrefixStable` (`Extends`).

* **`/ByteRange` well-formedness is decidable and exact** (`checkRange_ok_iff`): the check
  passes iff the value is the array `[0 a b c]`, `a < b`, `b + c ≤ size`, and `[a, b)` is the
  located `/Contents` span; that span is one hexadecimal string token of the signature object
  (`locateContents_sound`). Then the covered prefix is the covered bytes with exactly that
  token put back (`prefix_split`, `covered_eq`).
* **Theorem (1), the covered prefix parses strictly as revisions 0..i**
  (`coverageOf_sound`, `checkField_sound`, `verifyCoverage_sound`): when a signature's check
  succeeds, its covered prefix `bytes[0, b + c)` is a byte prefix of the file
  (`PrefixStable.Extends`), ends at a revision end (`endsAtEof`), loads as a chain `revsP` and
  opens on the strict path as `dP` with `dP.xref = mergeChain revsP`, and the file's chain is
  `newer ++ revsP` (revisions newest first: `revsP` are the file's oldest `i + 1` sections,
  revisions 0..i). **Completeness for honest updates** (`coverageOf_complete`,
  `coverageOf_append`): a prefix that opens strictly and ends at `%%EOF` is accepted whenever
  the file's chain is `newer ++ revsP`, in particular after an appended incremental update
  (`Unambiguous.loadChain_append`).
* **Theorem (2), `sigCoverage` enumerates exactly the changes** (`sigCoverage_spec`,
  `mem_sigCoverage`, `sigCoverage_sorted`): object `n` appears in `sigCoverage limits d dP`
  iff its value in the displayed document `d` differs from its value in the signed document
  `dP`, with the right kind (`classify_*`), once, in ascending order. For every other object,
  every fetch `getObject n g` (any generation) gives the same body in both documents, or fails
  in both (`getObject_unchanged`): nothing the viewer can show differs from what was signed
  unless it is listed. **Newest wins** (`lookup_eq_of_unlisted`): an object that no revision
  after the signed ones lists keeps the signed revision's cross-reference entry.

* **Theorem (1), derived from the whole file** (task 14.15; `coverageOf_ok_iff`,
  `coverageOf_derived`): the prefix's chain is not an extra premise. The check passes iff the
  prefix ends at `%%EOF` (at most one end-of-line), its `startxref` line gives an offset `s`,
  the chain of the **whole file** read from `s` (`PrefixStableRev.chainFrom`) is the oldest
  part `revsP` of the file's chain, each section of `revsP` lies within the prefix
  (`PrefixStableRev.SectionWithin`: it parses in the file, ends before the prefix ends, and
  lists in-use offsets inside the prefix only), and the document `revsP` describes passes the
  strict open's document checks (`openOfChain`). The prefix's own cross-reference parse is then
  the whole file's restricted to the prefix (`PrefixStableRev.loadChain_prefix_iff`, from the
  read-window lemmas: every lexer, object, table and xref-stream parse depends only on the
  bytes below its frontier).

**What is not derived, recorded.** The row asks that the covered prefix parse strictly as
revisions 0..i *whenever* the whole file parses strictly and the ByteRange ends at a revision
boundary. The cross-reference part of that is now proved (above). The rest of the strict open
of the prefix, `openOfChain` (the `/Size` check against the prefix's newest trailer, the
decryption setup from it, the root validation of revision i), is a property of the older
document, not of the bytes: the whole file's strict open checks the newest revision only, so
an older revision may fail it (a `/Size` too small for its own entries, a `/Root` a later
revision replaces) while the whole file opens. Two side conditions of `SectionWithin` are
likewise real: a section may start inside the prefix and end after it (its trailer dictionary
continued past a `%%EOF` inside a comment or string), and an old entry may point past the
prefix's end (the shorter input rejects it). So the check keeps running the prefix's strict
open (cheap), and `coverageOf_ok_iff` states exactly what it decides.
-/

namespace SafePdf.Spec.SigCoverage

open SafePdf SafePdf.Core SafePdf.Core.Sig.Coverage
open SafePdf.Core.Open (OpenDoc)
open SafePdf.Core.Xref (XrefEntry XrefSection Trailer)
open SafePdf.Core.Xref.Chain (Revision loadChain mergeChain lookupEntry)

/-! ## `/ByteRange` well-formedness -/

/-- **`parseRange` is exact**: it returns `(a, b, c)` iff the value is `[0 a b c]`. -/
theorem parseRange_ok_iff {br : PdfObject} {a b c : Nat} :
    parseRange br = .ok (a, b, c) ↔
      br = .array [.int 0, .int (a : Int), .int (b : Int), .int (c : Int)] := by
  constructor
  · intro h
    unfold parseRange at h
    split at h
    · rename_i s a' b' c'
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨ha, hb, hc⟩ := h
          subst ha hb hc
          have hs : s = 0 := by omega
          subst hs
          simp only [PdfObject.array.injEq, List.cons.injEq, PdfObject.int.injEq, and_true,
            true_and]
          omega
    · cases h
  · rintro rfl
    simp [parseRange]

/-- **`/ByteRange` well-formedness, decided exactly.** `checkRange size span br` succeeds with
`(a, b, c)` iff `br` is `[0 a b c]`, the ranges `[0, a)` and `[b, b + c)` do not overlap and
leave a nonempty gap (`a < b`), the second ends inside the file (`b + c ≤ size`), and the gap
is exactly the located `/Contents` token span. -/
theorem checkRange_ok_iff {size : Nat} {span : Option (Nat × Nat)} {br : PdfObject}
    {a b c : Nat} :
    checkRange size span br = .ok (a, b, c) ↔
      br = .array [.int 0, .int (a : Int), .int (b : Int), .int (c : Int)] ∧ a < b ∧
        b + c ≤ size ∧ span = some (a, b) := by
  constructor
  · intro h
    unfold checkRange at h
    split at h
    · cases h
    · rename_i a' b' c' hp
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i p q
            split at h
            · rename_i hc
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨rfl, rfl, hlt⟩ := hc
              exact ⟨parseRange_ok_iff.mp hp, hlt, by omega, rfl⟩
            · cases h
  · rintro ⟨hbr, hlt, hle, rfl⟩
    have hp : parseRange br = .ok (a, b, c) := parseRange_ok_iff.mpr hbr
    unfold checkRange
    rw [hp]
    simp only
    have h1 : ¬ b < a := by omega
    have h2 : ¬ size < b + c := by omega
    simp only [h1, h2, hlt, ↓reduceIte, and_self]

/-- The covered prefix `bytes[0, b + c)` is the first range, the gap and the second range. -/
theorem prefix_split (bytes : ByteArray) {a b c : Nat} (hab : a ≤ b) :
    bytes.extract 0 (b + c) =
      bytes.extract 0 a ++ bytes.extract a b ++ bytes.extract b (b + c) := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le a), Nat.max_eq_right hab,
    ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le b),
    Nat.max_eq_right (Nat.le_add_right b c)]

/-- The covered bytes are the two ranges (the definition, stated). -/
theorem covered_eq (bytes : ByteArray) (a b c : Nat) :
    covered bytes a b c = bytes.extract 0 a ++ bytes.extract b (b + c) := rfl

/-- The size of the covered bytes of a well-formed range: the prefix minus the gap. -/
theorem covered_size {bytes : ByteArray} {a b c : Nat} (hab : a ≤ b) (hle : b + c ≤ bytes.size) :
    (covered bytes a b c).size + (b - a) = b + c := by
  simp only [covered, ByteArray.size_append, ByteArray.size_extract]
  omega

/-! ## Locating `/Contents` -/

/-- **The `/Contents` walk is sound**: a span it returns is one hexadecimal string token. -/
theorem findContents_sound {bytes : ByteArray} :
    ∀ {fuel pos : Nat} {st : WalkState} {p q : Nat},
      findContents bytes fuel pos st = some (p, q) →
        ∃ h, Lex.tokenAt bytes p = .ok (some (.hexString h, q)) := by
  intro fuel
  induction fuel with
  | zero => intro pos st p q h; simp [findContents] at h
  | succ fuel ih =>
    intro pos st p q h
    simp only [findContents] at h
    split at h
    · rename_i t q0 ht
      split at h
      · exact ih h
      · cases h
      · split at h
        · split at h
          · rename_i hx
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hx, ht⟩
          · cases h
        · split at h
          · split at h
            · exact ih h
            · cases h
          · split at h
            · exact ih h
            · cases h
          · exact ih h
          · exact ih h
      · exact ih h
      · exact ih h
      · cases h
      · split at h
        · exact ih h
        · cases h
      · cases h
    · cases h

/-- **`locateContents` is sound**: the signature object `n g` is in use at some offset `off`
with generation `g`, its header there reads `n g obj`, and the returned span is one
hexadecimal string token of the file. -/
theorem locateContents_sound {d : OpenDoc} {n g p q : Nat}
    (h : locateContents d n g = some (p, q)) :
    ∃ off, d.lookup n = some (.inUse off g) ∧
      (∃ q₀, ObjParse.parseHeader d.bytes off = .ok ((n : Int), (g : Int), q₀)) ∧
      ∃ hx, Lex.tokenAt d.bytes p = .ok (some (.hexString hx, q)) := by
  unfold locateContents at h
  split at h
  · rename_i off g' hl
    split at h
    · rename_i hg
      subst hg
      split at h
      · rename_i n' g'' q₀ hh
        split at h
        · rename_i hng
          obtain ⟨rfl, rfl⟩ := hng
          split at h
          · exact ⟨off, hl, ⟨q₀, hh⟩, findContents_sound h⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Chains: the prefix's revisions are the file's oldest ones -/

/-- `trailerEq` is equality. -/
theorem trailerEq_sound {t t' : Trailer} (h : trailerEq t t' = true) : t = t' := by
  cases t
  cases t'
  simp only [trailerEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- `revEq` is equality. -/
theorem revEq_sound {r r' : Revision} (h : revEq r r' = true) : r = r' := by
  obtain ⟨⟨e, hs⟩, t, o⟩ := r
  obtain ⟨⟨e', hs'⟩, t', o'⟩ := r'
  simp only [revEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 := trailerEq_sound h2
  subst h1 h2 h3
  rfl

/-- `revEq` is reflexive. -/
theorem revEq_refl (r : Revision) : revEq r r = true := by
  simp [revEq, trailerEq]

/-- `chainEq` is equality. -/
theorem chainEq_iff {xs ys : List Revision} : chainEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [chainEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [chainEq]
    | cons y ys =>
      simp only [chainEq, Bool.and_eq_true, List.cons.injEq, ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨revEq_sound h1, h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨revEq_refl _, rfl⟩

/-- **`isTail` is exact**: `revsP` is a nonempty final segment of `revs`. -/
theorem isTail_iff {revs revsP : List Revision} :
    isTail revs revsP = true ↔ revsP ≠ [] ∧ ∃ newer, revs = newer ++ revsP := by
  unfold isTail
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
    decide_eq_true_eq, chainEq_iff]
  constructor
  · rintro ⟨⟨hne, hle⟩, hd⟩
    refine ⟨hne, revs.take (revs.length - revsP.length), ?_⟩
    conv => lhs; rw [← List.take_append_drop (revs.length - revsP.length) revs]
    rw [hd]
  · rintro ⟨hne, newer, rfl⟩
    refine ⟨⟨hne, by simp⟩, ?_⟩
    simp only [List.length_append, Nat.add_sub_cancel]
    exact List.drop_left

/-! ## The strict open of a chain -/

/-- A strictly opened document is built from the chain it loads: its section is the merge of
that chain and its bytes are the input; the chain is not empty. -/
theorem strictOpen_xref {limits : Limits} {bytes : ByteArray} {d : OpenDoc}
    {revs : List Revision} (hd : Open.strictOpen limits bytes = .ok d)
    (hl : loadChain limits bytes = .ok revs) :
    d.xref = mergeChain revs ∧ d.bytes = bytes ∧ revs ≠ [] := by
  obtain ⟨revs', hl', -, hof, -⟩ := Open.strictOpen_ok hd
  rw [hl] at hl'
  cases hl'
  unfold Open.ofChain at hof
  split at hof
  · cases hof
  · rename_i r rest tr o
    obtain ⟨c, rfl⟩ := Open.withCrypt_ok hof
    exact ⟨rfl, rfl, List.cons_ne_nil _ _⟩

/-! ## Theorem (1): the covered prefix parses strictly as revisions 0..i -/

/-- A prefix of the input is extended by the input. -/
theorem extends_extract {bytes : ByteArray} {e : Nat} (he : e ≤ bytes.size) :
    PrefixStable.Extends (bytes.extract 0 e) bytes := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have hi' : i < bytes.size := by simp at hi; omega
  rw [getElem?_pos bytes i hi', getElem?_pos _ i hi, ByteArray.getElem_extract]
  simp

/-- An extension's prefix of the shorter input's length is the shorter input. -/
theorem extract_of_extends {P bytes : ByteArray} (h : PrefixStable.Extends P bytes) :
    bytes.extract 0 P.size = P := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, ByteArray.size_extract]
    have := h.le
    omega
  · intro i h1 h2
    have hi : i < P.size := by simpa using h2
    have hb := h.eq i hi
    rw [getElem?_pos bytes i (h.lt hi), getElem?_pos P i hi] at hb
    have : bytes[i]'(h.lt hi) = P[i] := Option.some.inj hb
    rw [← ByteArray.getElem_eq_getElem_data, ← ByteArray.getElem_eq_getElem_data,
      ByteArray.getElem_extract]
    simpa using this

/-- **Theorem (1), at the prefix.** If the coverage of the prefix `bytes[0, e)` is
established against the file's chain `revs`, then the prefix is a byte prefix of the file
ending at a revision end, it loads as a chain `revsP` and opens strictly as `dP` built from
it, the file's chain is `newer ++ revsP` (so `revsP` are the file's revisions 0..i, oldest
first: `i + 1 = revsP.length`), and the reported changes are `sigCoverage` of the displayed
document against `dP`. -/
theorem coverageOf_sound {limits : Limits} {bytes : ByteArray} {revs : List Revision}
    {d : OpenDoc} {e k : Nat} {ch : List (Nat × ChangeKind)}
    (h : coverageOf limits bytes revs d e = .ok (k, ch)) :
    e ≤ bytes.size ∧ PrefixStable.Extends (bytes.extract 0 e) bytes ∧
      (bytes.extract 0 e).size = e ∧ endsAtEof (bytes.extract 0 e) = true ∧
      ∃ revsP dP newer, loadChain limits (bytes.extract 0 e) = .ok revsP ∧
        Open.strictOpen limits (bytes.extract 0 e) = .ok dP ∧ dP.xref = mergeChain revsP ∧
        revsP ≠ [] ∧ revs = newer ++ revsP ∧ k = revsP.length ∧ ch = sigCoverage limits d dP := by
  unfold coverageOf at h
  split at h
  · cases h
  · rename_i hle
    have hle : e ≤ bytes.size := by omega
    simp only at h
    split at h
    · cases h
    · rename_i hend
      split at h
      · cases h
      · rename_i revsP hl
        split at h
        · cases h
        · rename_i dP hd
          split at h
          · rename_i ht
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hne, newer, hrevs⟩ := isTail_iff.mp ht
            refine ⟨hle, extends_extract hle, by simp; omega, by simpa using hend, revsP, dP,
              newer, hl, hd, (strictOpen_xref hd hl).1, hne, hrevs, rfl, rfl⟩
          · cases h

/-- **Completeness of the revision rule.** A prefix `P` of the file that ends at `%%EOF`
(at most one end-of-line after it) and opens strictly with chain `revsP` is accepted whenever
the file's chain is `newer ++ revsP` (for any `newer`): its coverage is `revsP.length`
sections with the changes `sigCoverage limits d dP`. -/
theorem coverageOf_complete {limits : Limits} {bytes P : ByteArray} {revsP : List Revision}
    {dP d : OpenDoc} (newer : List Revision) (hext : PrefixStable.Extends P bytes)
    (hend : endsAtEof P = true) (hl : loadChain limits P = .ok revsP)
    (hd : Open.strictOpen limits P = .ok dP) :
    coverageOf limits bytes (newer ++ revsP) d P.size =
      .ok (revsP.length, sigCoverage limits d dP) := by
  have hne := (strictOpen_xref hd hl).2.2
  have hx := extract_of_extends hext
  unfold coverageOf
  have h1 : ¬ bytes.size < P.size := by have := hext.le; omega
  simp only [h1, ↓reduceIte, hx, hend, Bool.not_true, Bool.false_eq_true, hl, hd]
  rw [show isTail (newer ++ revsP) revsP = true from isTail_iff.mpr ⟨hne, newer, rfl⟩]
  rfl

/-- **Completeness after an appended incremental update** (ISO 32000-2 §7.5.6): if the
signed file `P` opens strictly and ends at `%%EOF`, and `bytes` is `P` with one appended
(non-hybrid) update section whose `/Prev` is `P`'s `startxref` (the hypotheses of
`Unambiguous.loadChain_append`), then the signature covering `P` covers all of `P`'s
sections, and the changes are `sigCoverage` against `P`'s document. -/
theorem coverageOf_append {limits : Limits} {P bytes : ByteArray} {start off' : Nat}
    {revsP : List Revision} {sec' : XrefSection} {tr' : Trailer} {dP d : OpenDoc}
    (hl : loadChain limits P = .ok revsP) (hstart : Xref.findStartxref P = .ok start)
    (hext : PrefixStable.Extends P bytes) (hnew : Xref.findStartxref bytes = .ok off')
    (hoff : P.size ≤ off') (hsec : Xref.Chain.parseSection limits bytes off' = .ok (sec', tr'))
    (hnohyb : Xref.Chain.hybridStm bytes off' tr' = none) (hprev : tr'.prev? = some start)
    (hbud : revsP.length + 1 ≤ limits.maxRevisions)
    (hend : endsAtEof P = true) (hd : Open.strictOpen limits P = .ok dP) :
    loadChain limits bytes = .ok ((sec', tr', off') :: revsP) ∧
      coverageOf limits bytes ((sec', tr', off') :: revsP) d P.size =
        .ok (revsP.length, sigCoverage limits d dP) :=
  ⟨Unambiguous.loadChain_append hl hstart hext hnew hoff hsec hnohyb hprev hbud,
    coverageOf_complete [(sec', tr', off')] hext hend hl hd⟩

/-! ## Theorem (1), derived from the whole file (task 14.15) -/

/-- The strict open after its chain is loaded (`Open.strictOpen` minus `loadChain`): the `/Size`
check of the newest trailer (`Open.checkSize`), the merge with the decryption setup
(`Open.ofChain`) and the root validation (`Open.validate`). These are checks of the document
the chain describes, not of the bytes it was parsed from. -/
def openOfChain (limits : Limits) (bytes : ByteArray) (revs : List Revision) :
    Except Error OpenDoc :=
  match Open.checkSize revs with
  | .error e => .error e
  | .ok () =>
    match Open.ofChain limits bytes revs with
    | .error e => .error e
    | .ok d => Open.validate limits d

/-- The strict open of an input whose chain loads is `openOfChain` of that chain. -/
theorem strictOpen_of_loadChain {limits : Limits} {bytes : ByteArray} {revs : List Revision}
    (h : loadChain limits bytes = .ok revs) :
    Open.strictOpen limits bytes = openOfChain limits bytes revs := by
  unfold Open.strictOpen openOfChain
  rw [h]; rfl

/-- **Theorem (1), with the prefix's parse derived from the whole file** (task 14.15). The
coverage of the prefix `P = bytes[0, e)` against the file's chain `revs` is established iff

* `P` lies inside the file and ends at a revision end (`endsAtEof`), and its `startxref`
  line gives the offset `s`;
* the chain of the **whole file** read from `s` (`PrefixStableRev.chainFrom`, the walk
  `loadChain` runs from the `startxref` offset) is `revsP`, every section of `revsP` lies
  within `P` (`PrefixStableRev.SectionWithin`: it parses in the file, ends before `e`, lists
  in-use offsets below `e` only), and `revsP` is the oldest part of `revs`;
* the document `revsP` describes over `P` passes the strict open's document checks
  (`openOfChain`: `/Size`, decryption setup, root) as `dP`;

and then the coverage is `revsP.length` sections with the changes `sigCoverage limits d dP`.
So the strict parse of `P`'s cross-reference sections is not an extra premise: it is the
whole file's parse restricted to `P` (`PrefixStableRev.loadChain_prefix_iff`). What remains
checked on `P` beyond its `startxref` line is `openOfChain`, which is not determined by the
whole file's strict open (an older revision may carry a `/Size` too small for its own
entries, an `/Encrypt` setup or a `/Root` that the newer revisions replace). -/
theorem coverageOf_ok_iff {limits : Limits} {bytes : ByteArray} {revs : List Revision}
    {d : OpenDoc} {e k : Nat} {ch : List (Nat × ChangeKind)} :
    coverageOf limits bytes revs d e = .ok (k, ch) ↔
      e ≤ bytes.size ∧ endsAtEof (bytes.extract 0 e) = true ∧
      ∃ s revsP newer dP, Xref.findStartxref (bytes.extract 0 e) = .ok s ∧
        PrefixStableRev.chainFrom limits bytes s = .ok revsP ∧
        (∀ o ∈ revsP.map Revision.offset, PrefixStableRev.SectionWithin limits bytes e o) ∧
        revs = newer ++ revsP ∧ openOfChain limits (bytes.extract 0 e) revsP = .ok dP ∧
        k = revsP.length ∧ ch = sigCoverage limits d dP := by
  constructor
  · intro h
    obtain ⟨hle, hext, hsz, hend, revsP, dP, newer, hl, hd, -, -, hrevs, hk, hch⟩ :=
      coverageOf_sound h
    obtain ⟨s, hs, hc, hw⟩ := (PrefixStableRev.loadChain_prefix_iff hext).mp hl
    rw [hsz] at hw
    refine ⟨hle, hend, s, revsP, newer, dP, hs, hc, hw, hrevs, ?_, hk, hch⟩
    rw [← strictOpen_of_loadChain hl]
    exact hd
  · rintro ⟨hle, hend, s, revsP, newer, dP, hs, hc, hw, rfl, hd, rfl, rfl⟩
    have hext := extends_extract hle
    have hsz : (bytes.extract 0 e).size = e := by simp; omega
    have hl := PrefixStableRev.loadChain_prefix hext hs hc (by rw [hsz]; exact hw)
    have hd' : Open.strictOpen limits (bytes.extract 0 e) = .ok dP := by
      rw [strictOpen_of_loadChain hl]
      exact hd
    have := coverageOf_complete (d := d) newer hext hend hl hd'
    rwa [hsz] at this

/-- **The prefix's chain is the whole file's** (task 14.15): when a signature's coverage of
`bytes[0, e)` is established, the prefix's chain `revsP` is the chain of the whole file read
from the prefix's `startxref` offset, each of its sections lies within the prefix, and the
prefix's strict open is `openOfChain` of that chain. -/
theorem coverageOf_derived {limits : Limits} {bytes : ByteArray} {revs : List Revision}
    {d : OpenDoc} {e k : Nat} {ch : List (Nat × ChangeKind)}
    (h : coverageOf limits bytes revs d e = .ok (k, ch)) :
    ∃ s revsP newer dP, Xref.findStartxref (bytes.extract 0 e) = .ok s ∧
      loadChain limits (bytes.extract 0 e) = .ok revsP ∧
      PrefixStableRev.chainFrom limits bytes s = .ok revsP ∧
      (∀ o ∈ revsP.map Revision.offset, PrefixStableRev.SectionWithin limits bytes e o) ∧
      revs = newer ++ revsP ∧ Open.strictOpen limits (bytes.extract 0 e) = .ok dP ∧
      dP.xref = mergeChain revsP ∧ k = revsP.length ∧ ch = sigCoverage limits d dP := by
  obtain ⟨hle, hext, hsz, -, revsP, dP, newer, hl, hd, hx, -, hrevs, hk, hch⟩ :=
    coverageOf_sound h
  obtain ⟨s, hs, hc, hw⟩ := (PrefixStableRev.loadChain_prefix_iff hext).mp hl
  rw [hsz] at hw
  exact ⟨s, revsP, newer, dP, hs, hl, hc, hw, hrevs, hd, hx, hk, hch⟩

/-! ## Theorem (2): `sigCoverage` enumerates exactly the changed objects -/

/-- `classify` reports nothing iff the values are equal. -/
theorem classify_eq_none_iff {now signed : ObjVal} : classify now signed = none ↔ now = signed := by
  unfold classify
  by_cases h : now = signed
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    split <;> simp

/-- An object is reported `added` iff it was absent when signed and its value differs now. -/
theorem classify_added {now signed : ObjVal} :
    classify now signed = some .added ↔ now ≠ signed ∧ signed = .absent := by
  unfold classify
  by_cases h : now = signed
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split <;> simp_all

/-- An object is reported `freed` iff it is absent now and was not when signed. -/
theorem classify_freed {now signed : ObjVal} :
    classify now signed = some .freed ↔ now ≠ signed ∧ now = .absent := by
  unfold classify
  by_cases h : now = signed
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split <;> simp_all

/-- An object is reported `changed` iff its value differs and it is listed in both. -/
theorem classify_changed {now signed : ObjVal} :
    classify now signed = some .changed ↔
      now ≠ signed ∧ now ≠ .absent ∧ signed ≠ .absent := by
  unfold classify
  by_cases h : now = signed
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split <;> simp_all

/-- An object number the document does not list is absent. -/
theorem objValue_of_lookup_none {d : OpenDoc} {limits : Limits} {n : Nat}
    (h : d.lookup n = none) : objValue d limits n = .absent := by
  unfold objValue
  rw [h]

/-- Membership in a key list is a successful lookup. -/
theorem mem_keys_iff {n : Nat} {l : List (Nat × XrefEntry)} :
    n ∈ l.map Prod.fst ↔ lookupEntry n l ≠ none := by
  rw [Ne, Unambiguous.lookupEntry_eq_none_iff, Classical.not_not]

/-- The domain is the object numbers listed by either document. -/
theorem mem_domain {d dP : OpenDoc} {n : Nat} :
    n ∈ domain d dP ↔ d.lookup n ≠ none ∨ dP.lookup n ≠ none := by
  unfold domain
  rw [mem_keys_iff, XrefTerm.lookupEntry_mergeTwo n d.xref.sorted dP.xref.sorted,
    WritePrefix.lookup_eq d, WritePrefix.lookup_eq dP]
  cases lookupEntry n d.xref.entries <;> cases lookupEntry n dP.xref.entries <;> simp

/-- The domain is strictly ascending. -/
theorem domain_sorted (d dP : OpenDoc) : (domain d dP).Pairwise (· < ·) := by
  unfold domain
  exact List.pairwise_map.mpr (Xref.Chain.mergeTwo_sorted d.xref.sorted dP.xref.sorted)

/-- **Membership in `sigCoverage`**: `(n, k)` is listed iff `classify` reports `k` for the
displayed and the signed value of `n`. -/
theorem mem_sigCoverage {limits : Limits} {d dP : OpenDoc} {n : Nat} {k : ChangeKind} :
    (n, k) ∈ sigCoverage limits d dP ↔
      classify (objValue d limits n) (objValue dP limits n) = some k := by
  unfold sigCoverage
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨m, -, hf⟩
    cases hc : classify (objValue d limits m) (objValue dP limits m) with
    | none =>
      rw [hc] at hf
      cases hf
    | some k' =>
      rw [hc] at hf
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact hc
  · intro hc
    refine ⟨n, ?_, by rw [hc]; rfl⟩
    rw [mem_domain]
    apply Classical.byContradiction
    intro hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    rw [Ne, Classical.not_not] at h1 h2
    rw [objValue_of_lookup_none h1, objValue_of_lookup_none h2] at hc
    simp [classify] at hc

/-- **Theorem (2), the anti-shadow-attack property.** Object `n` is listed in
`sigCoverage limits d dP` (with some kind) iff its value in the displayed document `d`
differs from its value in the signed document `dP`. -/
theorem sigCoverage_spec {limits : Limits} {d dP : OpenDoc} {n : Nat} :
    (∃ k, (n, k) ∈ sigCoverage limits d dP) ↔ objValue d limits n ≠ objValue dP limits n := by
  simp only [mem_sigCoverage]
  rw [Ne, ← classify_eq_none_iff]
  cases classify (objValue d limits n) (objValue dP limits n) <;> simp

/-- `sigCoverage` lists each object number once, in ascending order. -/
theorem sigCoverage_sorted (limits : Limits) (d dP : OpenDoc) :
    ((sigCoverage limits d dP).map Prod.fst).Pairwise (· < ·) := by
  unfold sigCoverage
  apply List.pairwise_map.mpr
  refine List.Pairwise.filterMap _ (fun a a' hlt b hb b' hb' => ?_) (domain_sorted d dP)
  cases hc : classify (objValue d limits a) (objValue dP limits a) with
  | none => rw [hc] at hb; cases hb
  | some k =>
    cases hc' : classify (objValue d limits a') (objValue dP limits a') with
    | none => rw [hc'] at hb'; cases hb'
    | some k' =>
      rw [hc] at hb
      rw [hc'] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb hb'
      subst hb hb'
      exact hlt

/-- What a fetch with generation `g` returns for an object of value `v` (`none`: the fetch
fails). -/
def fetchOf : ObjVal → Nat → Option IndirectBody
  | .absent, _ => some Open.nullBody
  | .broken g', g => if g = g' then none else some Open.nullBody
  | .present g' b, g => if g = g' then some b else some Open.nullBody

/-- **The value determines every fetch**: `getObject n g`, for any generation `g`, succeeds
with exactly the body `fetchOf (objValue d limits n) g` (or fails iff that is `none`). -/
theorem getObject_toOption (d : OpenDoc) (limits : Limits) (n g : Nat) :
    (d.getObject limits n g).toOption = fetchOf (objValue d limits n) g := by
  unfold objValue
  cases hl : d.lookup n with
  | none =>
    simp only [fetchOf]
    unfold OpenDoc.getObject OpenDoc.getObjectTrace
    rw [hl]
    rfl
  | some e =>
    cases e with
    | free nf fg =>
      simp only [fetchOf]
      unfold OpenDoc.getObject OpenDoc.getObjectTrace
      rw [hl]
      rfl
    | inUse off g' =>
      simp only
      by_cases hg : g = g'
      · subst hg
        cases hget : d.getObject limits n g <;> simp [fetchOf, Except.toOption]
      · have hnull : d.getObject limits n g = .ok Open.nullBody := by
          unfold OpenDoc.getObject OpenDoc.getObjectTrace
          rw [hl]
          simp [Ne.symm hg]
        rw [hnull]
        cases d.getObject limits n g' <;> simp [fetchOf, hg, Except.toOption]
    | compressed s i =>
      simp only
      by_cases hg : g = 0
      · subst hg
        cases hget : d.getObject limits n 0 <;> simp [fetchOf, Except.toOption]
      · have hnull : d.getObject limits n g = .ok Open.nullBody := by
          unfold OpenDoc.getObject OpenDoc.getObjectTrace
          rw [hl]
          simp [hg]
        rw [hnull]
        cases d.getObject limits n 0 <;> simp [fetchOf, hg, Except.toOption]

/-- **Nothing unlisted differs.** For an object number that `sigCoverage` does not list,
every fetch `getObject n g` (any generation) returns the same body in the displayed and the
signed document, or fails in both. -/
theorem getObject_unchanged {limits : Limits} {d dP : OpenDoc} {n : Nat}
    (h : ∀ k, (n, k) ∉ sigCoverage limits d dP) (g : Nat) :
    (d.getObject limits n g).toOption = (dP.getObject limits n g).toOption := by
  have heq : objValue d limits n = objValue dP limits n := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨k, hk⟩ := sigCoverage_spec.mpr hne
    exact h k hk
  rw [getObject_toOption, getObject_toOption, heq]

/-- **Nothing unlisted differs, for references.** Resolving `n g R` (`Doc.resolve`, what
every dictionary lookup of the document model does) gives the same object in the displayed
and the signed document, or fails in both, unless `n` is listed in `sigCoverage`. -/
theorem resolve_unchanged {limits : Limits} {d dP : OpenDoc} {n : Nat}
    (h : ∀ k, (n, k) ∉ sigCoverage limits d dP) (g : Nat) :
    (Doc.resolve d limits (.ref n g)).toOption = (Doc.resolve dP limits (.ref n g)).toOption := by
  have h1 := getObject_unchanged h g
  simp only [Doc.resolve]
  cases ha : d.getObject limits n g <;> cases hb : dP.getObject limits n g <;>
    rw [ha, hb] at h1 <;> simp only [Except.toOption, reduceCtorEq, Option.some.injEq] at h1
  · rfl
  · subst h1
    rfl

/-- **Newest revision wins** (on `Spec.Unambiguous`): if the displayed document is built from
the chain `newer ++ revsP` and the signed one from `revsP`, an object number that no revision
of `newer` lists has the same cross-reference entry in both. -/
theorem lookup_eq_of_unlisted {d dP : OpenDoc} {newer revsP : List Revision}
    (hd : d.xref = mergeChain (newer ++ revsP)) (hdP : dP.xref = mergeChain revsP) {n : Nat}
    (hn : ∀ r ∈ newer, n ∉ r.1.entries.map Prod.fst) : d.lookup n = dP.lookup n := by
  rw [WritePrefix.lookup_eq d, WritePrefix.lookup_eq dP, hd, hdP, XrefTerm.mergeChain_lookup,
    XrefTerm.mergeChain_lookup, List.findSome?_append]
  have hnone : newer.findSome? (fun r => lookupEntry n r.1.entries) = none :=
    List.findSome?_eq_none_iff.mpr (fun r hr => Unambiguous.lookupEntry_eq_none_iff.mpr (hn r hr))
  rw [hnone]
  rfl

/-! ## Per signature and per file -/

/-- **A checked signature field, unfolded.** Its `/V` is `n g R`, resolving to the signature
dictionary `sd`, whose `/ByteRange` resolves to `[0 a b c]`; `[a, b)` is the located
`/Contents` token of object `n g` (`locateContents`), `a < b`, `b + c` is inside the file,
and the coverage is that of the prefix `bytes[0, b + c)` (`coverageOf`). -/
theorem checkField_sound {limits : Limits} {revs : List Revision} {d : OpenDoc} {f : SigField}
    {cov : Coverage} (h : checkField limits revs d f = .ok cov) :
    ∃ n g sd brRaw, ∃ a b c : Nat, f.value = .ref n g ∧
      Doc.resolve d limits (.ref n g) = .ok (.dict sd) ∧
      Dict.get? sd nameByteRange = some brRaw ∧
      Doc.resolve d limits brRaw = .ok (.array [.int 0, .int (a : Int), .int (b : Int), .int (c : Int)]) ∧
      locateContents d n g = some (a, b) ∧ a < b ∧ b + c ≤ d.bytes.size ∧
      cov.range = (a, b, c) ∧ cov.sections = revs.length ∧
      coverageOf limits d.bytes revs d (b + c) = .ok (cov.covered, cov.changes) := by
  unfold checkField at h
  split at h
  · rename_i n g hv
    split at h
    · rename_i sd hsd
      split at h
      · cases h
      · rename_i brRaw hbr
        simp only at h
        cases hres : Doc.resolve d limits brRaw with
        | error e =>
          rw [hres] at h
          simp only at h
          have : checkRange d.bytes.size (locateContents d n g) .null =
              .error .byteRangeShape := rfl
          rw [this] at h
          cases h
        | ok br =>
          rw [hres] at h
          simp only at h
          split at h
          · cases h
          · rename_i a b c hcr
            obtain ⟨hbr', hlt, hle, hspan⟩ := checkRange_ok_iff.mp hcr
            split at h
            · cases h
            · rename_i k ch hco
              simp only [Except.ok.injEq] at h
              subst h
              exact ⟨n, g, sd, brRaw, a, b, c, hv, hsd, hbr, hbr' ▸ hres, hspan, hlt, hle, rfl, rfl,
                hco⟩
    · cases h
  · cases h

/-- **Theorem (1) and (2) for a file** (`verifyCoverage`). For every reported signature
whose coverage is established: the file loads its chain `revs` and opens strictly as the
displayed document `d`; the field was harvested from `d`; the `/ByteRange` is `[0 a b c]`
with the gap `[a, b)` one hexadecimal string token (the signature's `/Contents`) and
`b + c` inside the file; the covered prefix `bytes[0, b + c)` ends at a revision end, loads
as `revsP` and opens strictly as `dP` (the signed document, built from `revsP`), the file's
chain is `newer ++ revsP` (the signature covers revisions 0..i, `i + 1 = cov.covered`); and
the reported changes are exactly the objects whose value differs between `d` and `dP`. -/
theorem verifyCoverage_sound {limits : Limits} {bytes : ByteArray} {reps : List SigReport}
    {r : SigReport} {cov : Coverage} (h : verifyCoverage limits bytes = .ok reps) (hr : r ∈ reps)
    (hc : r.result = .ok cov) :
    ∃ revs d, loadChain limits bytes = .ok revs ∧ Open.strictOpen limits bytes = .ok d ∧
      d.xref = mergeChain revs ∧ r.field ∈ harvest d limits ∧ cov.sections = revs.length ∧
      ∃ a b c, cov.range = (a, b, c) ∧ a < b ∧ b + c ≤ bytes.size ∧
        (∃ hx, Lex.tokenAt bytes a = .ok (some (.hexString hx, b))) ∧
        endsAtEof (bytes.extract 0 (b + c)) = true ∧
        ∃ revsP dP newer, loadChain limits (bytes.extract 0 (b + c)) = .ok revsP ∧
          Open.strictOpen limits (bytes.extract 0 (b + c)) = .ok dP ∧
          dP.xref = mergeChain revsP ∧ revs = newer ++ revsP ∧ cov.covered = revsP.length ∧
          cov.changes = sigCoverage limits d dP ∧
          ∀ n, (∃ k, (n, k) ∈ cov.changes) ↔ objValue d limits n ≠ objValue dP limits n := by
  unfold verifyCoverage at h
  split at h
  · cases h
  · rename_i revs hl
    split at h
    · cases h
    · rename_i d hd
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      simp only at hc
      obtain ⟨hx, hb, -⟩ := strictOpen_xref hd hl
      obtain ⟨n, g, sd, brRaw, a, b, c, -, -, -, -, hspan, hlt, hle, hrange, hsec, hco⟩ :=
        checkField_sound hc
      obtain ⟨off, -, -, htok⟩ := locateContents_sound hspan
      rw [hb] at hle htok hco
      obtain ⟨-, -, -, hend, revsP, dP, newer, hlP, hdP, hxP, -, hrevs, hk, hch⟩ :=
        coverageOf_sound hco
      refine ⟨revs, d, hl, hd, hx, hf, hsec, a, b, c, hrange, hlt, hle, htok, hend, revsP, dP,
        newer, hlP, hdP, hxP, hrevs, hk, hch, fun n => ?_⟩
      rw [hch]
      exact sigCoverage_spec

end SafePdf.Spec.SigCoverage
