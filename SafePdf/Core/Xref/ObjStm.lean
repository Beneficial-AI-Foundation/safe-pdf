import Std.Data.TreeMap
import SafePdf.Core.Xref
import SafePdf.Core.Xref.ObjStmDecode
import SafePdf.Core.Xref.Length
import SafePdf.Core.Filter.Structural

/-!
# Object streams (Plan.md §5.2, task 2.4b)

ISO 32000-2 §7.5.7: an object stream is a stream object (`/Type /ObjStm`) whose decoded data
holds `/N` direct objects. The first `/First` bytes are a header of `N` pairs
`objnum offset` (offsets relative to `/First`, in increasing order); the objects follow.
Cross-reference streams point at such objects with type-2 entries
`XrefEntry.compressed objStm index`.

Plan.md §5.2: "Object streams: an object inside an object stream may not itself be the
stream's container — rank argument on (generation of container, offset)." Here the rank is
simply the entry kind: an `inUse` entry has rank 0, a `compressed` one rank 1, and the
container of a compressed object must have rank 0 (§7.5.7: "the stream object itself shall
not be stored in an object stream"; generation 0). So the container chain has length exactly
one and `fetchCompressed` is not recursive at all (`fetchCompressed_no_recursion`).

## Rules

O1–O5 (dictionary, filters, header, offsets, objects) are in `Core.Xref.ObjStmDecode`
(`decodeObjStm`, `getObject`, `findObject`; split out in task 2.14 so that
`Core.Xref.Length` can follow a `/Length` into an object stream). This module adds:

* O6. `fetchCompressed pre lookup limits bytes fuel num`: the entry of `num` must be
  `compressed c idx` with `c ≠ num` (else `Error.cycle`); the entry of `c` must be
  `inUse off 0` (a compressed container is "nested", an error: `Error.cycle` when it is
  `compressed num _`, the two-object cycle, else `malformed`); the object at `off` is parsed with
  `Length.parseIndirectResolved` (indirect `/Length` resolved with `fuel`), its header must be
  `c 0` and its body a stream; it is decoded by O1–O4; `findObject os num` must equal `idx`
  (the xref index and the stream header agree); then O5 with `k = idx`.

* O7. (task 4.3b) Before O1–O4, the container stream passes through `pre.f c` (a `Pre`):
  the decryption of an encrypted file's object stream (ISO 32000-2 §7.6.2: the stream is
  encrypted, the objects inside are not encrypted again), `Pre.id` otherwise. A failing pass
  is the fetch's error. (`Pre` is defined in `Core.Xref.ObjStmDecode`, task 4.6, so that
  `Core.Xref.Length` applies the same pass to a container it decodes, rule L6.)

Error offsets for header and object errors are positions in the *decoded* data; dictionary
errors use offset 0, container errors the container's file offset.

## Theorems

* Totality by construction: `fetchCompressed` is not recursive (the `/Length` of its
  container is resolved by `Length.resolveLength`, bounded by its fuel).
* Decoding theorems (`decodeObjStm_*`, `getObject_depth`): `Core.Xref.ObjStmDecode`.
* `fetchCompressed_depth`: depth at most `limits.maxObjectDepth`.
* `fetchCompressed_self`, `fetchCompressed_nested`: a self-container or a compressed
  container is an error; `fetchCompressed_self_cycle`, `fetchCompressed_mutual_cycle`: for a
  self-container and for two object streams containing each other it is `Error.cycle`.
* `fetchCompressed_no_recursion`, `fetchCompressed_rank`: success implies the chain
  `num ↦ compressed c ↦ inUse off 0` with `c ≠ num` (rank 1 → rank 0).
* `fetchCompressed_work`: at most one container parse and one decode
  (`fetchCompressedTrace` counts them; `fetchCompressed` is its result).
* Task 3.13: `decodeObjStmB` and `fetchCompressedB` charge the decode against a
  `Filter.Budget` and cache decoded containers (`Cache`): `fetchCompressedB_eq` (an exact
  cache and enough budget return what `fetchCompressed` returns), `fetchCompressedB_hit`,
  `_le`, `_cost`, `_depth` (section "Budgeted decoding and the object-stream cache").
  Task 4.5: the container is parsed with `Length.parseIndirectResolvedB`, so the decodes of
  its own `/Length` resolution are charged too; `_cost` and `_eq` are restated
  (`(fuel + 1)`, `(fuel + 2)` allowances), `fetchCompressedB_eq_post` is the a-posteriori
  form; `decodeObjStmB` moved to `Core.Xref.Length` (same name).
-/

namespace SafePdf.Core.Xref.ObjStm

open SafePdf
open SafePdf.Core.Xref (XrefEntry)

/-! ## Fetching a compressed object (O6) -/

/-- An instrumented result: container parses and decodes performed, and the result. -/
structure Trace where
  /-- Number of `Length.parseIndirectResolved` calls on a container. -/
  parses : Nat
  /-- Number of `decodeObjStm` calls. -/
  decodes : Nat
  /-- The fetched object or an error. -/
  result : Except Error PdfObject

/-- `fetchCompressed` with its work counted (rule O6). Not recursive. -/
def fetchCompressedTrace (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits) (bytes : ByteArray)
    (fuel num : Nat) : Trace :=
  match lookup num with
  | some (.compressed c idx) =>
    if c = num then ⟨0, 0, .error (.cycle 0 s!"object {num} is its own object stream")⟩
    else
      match lookup c with
      | some (.inUse off g) =>
        if g = 0 then
          match Length.parseIndirectResolved lookup limits bytes fuel off pre with
          | .error e => ⟨1, 0, .error e⟩
          | .ok (io, _) =>
            if io.num = c ∧ io.gen = 0 then
              match io.body with
              | .obj _ =>
                ⟨1, 0, .error (.malformed off "object stream container is not a stream")⟩
              | .stream st0 =>
                match pre.f c st0 with
                | .error e => ⟨1, 0, .error e⟩
                | .ok st =>
                  match decodeObjStm limits st with
                  | .error e => ⟨1, 1, .error e⟩
                  | .ok os =>
                    if findObject os num = some idx then ⟨1, 1, getObject os limits idx⟩
                    else ⟨1, 1, .error (.malformed off
                      s!"object {num} is not at index {idx} of object stream {c}")⟩
            else ⟨1, 0, .error (.malformed off
              "object header does not match the cross-reference entry")⟩
        else ⟨0, 0, .error (.malformed off s!"object stream {c} has a non-zero generation")⟩
      | some (.compressed c' _) =>
        ⟨0, 0, .error (if c' = num then
          .cycle 0 s!"object streams {num} and {c} contain each other"
          else .malformed 0 s!"object stream {c} is itself in an object stream")⟩
      | some (.free _ _) => ⟨0, 0, .error (.malformed 0 (containerMissingMsg c))⟩
      | none => ⟨0, 0, .error (.malformed 0 (containerMissingMsg c))⟩
  | _ => ⟨0, 0, .error (.malformed 0 s!"object {num} is not in an object stream")⟩

/-- **Entry point.** Object `num`, stored in an object stream according to `lookup` (rule
O6). `fuel` bounds indirect `/Length` resolution of the container (callers pass the object
count). -/
def fetchCompressed (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits) (bytes : ByteArray)
    (fuel num : Nat) : Except Error PdfObject :=
  (fetchCompressedTrace pre lookup limits bytes fuel num).result

/-! ## Theorems -/

/-- **Rank lemma / non-recursion** (Plan.md §5.2): a successful fetch went through exactly one
container `c ≠ num` whose entry is `inUse off 0`; a container is never itself compressed, so
the container chain has length one and no recursion is needed. -/
theorem fetchCompressed_no_recursion {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num : Nat} {o : PdfObject}
    (h : fetchCompressed pre lookup limits bytes fuel num = .ok o) :
    ∃ c idx off, lookup num = some (.compressed c idx) ∧ c ≠ num ∧
      lookup c = some (.inUse off 0) := by
  unfold fetchCompressed fetchCompressedTrace at h
  split at h
  · rename_i c idx hl
    split at h
    · cases h
    · rename_i hne
      split at h
      · rename_i off g hc
        split at h
        · rename_i hg
          subst hg
          exact ⟨c, idx, off, hl, hne, hc⟩
        · cases h
      · cases h
      · cases h
      · cases h
  · cases h

/-- The rank of an entry: 1 for an object in an object stream, 0 otherwise. -/
def entryRank : Option XrefEntry → Nat
  | some (.compressed _ _) => 1
  | _ => 0

/-- **Rank decreases**: on success the container's rank is strictly below the object's. -/
theorem fetchCompressed_rank {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num : Nat} {o : PdfObject}
    (h : fetchCompressed pre lookup limits bytes fuel num = .ok o) :
    ∃ c idx, lookup num = some (.compressed c idx) ∧
      entryRank (lookup c) < entryRank (lookup num) := by
  obtain ⟨c, idx, off, h1, _, h2⟩ := fetchCompressed_no_recursion h
  exact ⟨c, idx, h1, by simp [entryRank, h1, h2]⟩

/-- **Self-container**: an object claiming to live in an object stream with its own number
is an error. -/
theorem fetchCompressed_self (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num idx : Nat) (h : lookup num = some (.compressed num idx)) :
    ∃ e, fetchCompressed pre lookup limits bytes fuel num = .error e := by
  simp [fetchCompressed, fetchCompressedTrace, h]

/-- **Self-container is a cycle** (task 2.13): the error of `fetchCompressed_self` is
`Error.cycle`. -/
theorem fetchCompressed_self_cycle (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num idx : Nat) (h : lookup num = some (.compressed num idx)) :
    fetchCompressed pre lookup limits bytes fuel num =
      .error (.cycle 0 s!"object {num} is its own object stream") := by
  simp [fetchCompressed, fetchCompressedTrace, h]

/-- **Two object streams containing each other are a cycle** (task 2.13): `num` lies in
`c ≠ num` and `c` lies in `num`. -/
theorem fetchCompressed_mutual_cycle (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num c idx idx' : Nat)
    (h : lookup num = some (.compressed c idx)) (hc : lookup c = some (.compressed num idx'))
    (hne : c ≠ num) :
    fetchCompressed pre lookup limits bytes fuel num =
      .error (.cycle 0 s!"object streams {num} and {c} contain each other") := by
  simp [fetchCompressed, fetchCompressedTrace, h, hc, hne]

/-- **Nested container**: a container that is itself in an object stream is an error. -/
theorem fetchCompressed_nested (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num c idx c' idx' : Nat)
    (h : lookup num = some (.compressed c idx)) (hc : lookup c = some (.compressed c' idx')) :
    ∃ e, fetchCompressed pre lookup limits bytes fuel num = .error e := by
  by_cases hcn : c = num
  · subst hcn; exact fetchCompressed_self pre lookup limits bytes fuel c idx h
  · simp [fetchCompressed, fetchCompressedTrace, h, hc, hcn]

/-- **Work bound**: at most one container parse and one object-stream decode. -/
theorem fetchCompressed_work (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num : Nat) :
    (fetchCompressedTrace pre lookup limits bytes fuel num).parses ≤ 1 ∧
    (fetchCompressedTrace pre lookup limits bytes fuel num).decodes ≤ 1 := by
  unfold fetchCompressedTrace
  repeat' split
  all_goals simp

/-- **Depth bound** for fetched objects. -/
theorem fetchCompressed_depth {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num : Nat} {o : PdfObject}
    (h : fetchCompressed pre lookup limits bytes fuel num = .ok o) :
    o.depth ≤ limits.maxObjectDepth := by
  unfold fetchCompressed fetchCompressedTrace at h
  repeat' split at h
  all_goals first | cases h | exact getObject_depth h

/-! ## Budgeted decoding and the object-stream cache (tasks 3.13, 4.5)

`decodeObjStmB` (in `Core.Xref.Length` since task 4.5, same name) is `decodeObjStm` with its
decode charged against the document budget (`Filter.decodeBytesB`). `fetchCompressedB` is
`fetchCompressedTrace` with a budget and a `Cache` of decoded containers: a container is
decoded (and charged) once; later fetches of its members reuse the decoded `ObjStm` and cost
nothing. Only successful decodes are cached; a failed decode is charged again on every attempt
(rule B2), which drains the budget, so the work stays bounded. Since task 4.5 the container is
parsed with `Length.parseIndirectResolvedB`, so object streams decoded while resolving the
container's own indirect `/Length` (rule L6) are charged as well.

Task 13.37: the cache is an ordered map from container number to the decode with its
constant-time header (`ObjStmIx`, task 13.25), so a hit costs a map lookup and a header lookup
instead of a scan of the cached containers and of the container's header list. The
accounting is unchanged: a hit charges nothing (`fetchCompressedB_hit`), a miss charges the
container's `/Length` resolution and its full decode (`decodeObjStmB`) exactly as before, and
the index is built from the decoded header without charging (it is no decode).

* `decodeObjStmB_le`, `decodeObjStmB_cost`, `decodeObjStmB_eq`, `decodeObjStmB_charge`: never
  increases the budget; costs at most `(maxFilters + 1) · (maxDecodedStreamBytes + data
  size)`; with at least that much left, returns what `decodeObjStm` returns; charges at least
  the decoded bytes.
* `fetchCompressedB_le`, `fetchCompressedB_cost`: never increases the budget; one fetch costs
  at most `(fuel + 1) · Length.allowance` (the container's `/Length` resolution, at most `fuel`
  decodes, and the container decode; nothing on a cache hit, `fetchCompressedB_hit`).
  *Restated by task 4.5*: the bound was one allowance while `/Length` decodes were uncharged.
* `fetchCompressedB_eq_post`: **the cache returns what `fetchCompressed` would**: if every
  cached container is the exact decode of the container its number names (`CacheExact`) and
  at least one allowance is left *after* the fetch, `fetchCompressedB` returned exactly
  `fetchCompressed`'s result and the cache stays exact. `fetchCompressedB_eq`: the same from
  `(fuel + 2) · allowance` left *before* the fetch (*restated by task 4.5*: it was one
  allowance before).
* `fetchCompressedB_depth`: depth bound.
-/

open SafePdf.Core.Filter (Budget)

/-- Member `num` at index `idx` of the decoded object stream `os` (container `c` at `off`):
the header index check, then the object (rule O6, after the decode). -/
def selectMember (os : ObjStm) (limits : Limits) (off c num idx : Nat) :
    Except Error PdfObject :=
  if findObject os num = some idx then getObject os limits idx
  else .error (.malformed off s!"object {num} is not at index {idx} of object stream {c}")

/-- The ordered index of the header: object number to the index of its first entry. -/
def indexEntries (es : List (Nat × Nat)) : Std.TreeMap Nat Nat compare :=
  (es.zipIdx).foldl (fun m e => m.insertIfNew e.1.1 e.2) ∅

private theorem indexEntries_go (num : Nat) :
    ∀ (es : List (Nat × Nat)) (i : Nat) (m : Std.TreeMap Nat Nat compare),
      ((es.zipIdx i).foldl (fun m e => m.insertIfNew e.1.1 e.2) m)[num]? =
        (match m[num]? with
         | some v => some v
         | none => (es.findIdx? (fun e => e.1 == num)).map (· + i))
  | [], i, m => by
    cases h : m[num]? <;> simp [h]
  | e :: rest, i, m => by
    rw [List.zipIdx_cons, List.foldl_cons, indexEntries_go num rest (i + 1), List.findIdx?_cons]
    rw [Std.TreeMap.getElem?_insertIfNew]
    by_cases hk : e.1 = num
    · subst hk
      by_cases hm : e.1 ∈ m
      · have h1 : (m[e.1]?).isSome = true := by
          rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact Std.TreeMap.contains_iff_mem.mpr hm
        cases h : m[e.1]? with
        | none => simp [h] at h1
        | some v => simp [hm]
      · have h1 : m[e.1]? = none := by
          cases h : m[e.1]? with
          | none => rfl
          | some v =>
            exfalso; apply hm
            have : (m[e.1]?).isSome = true := by simp [h]
            rw [Std.TreeMap.isSome_getElem?_eq_contains] at this
            exact Std.TreeMap.contains_iff_mem.mp this
        simp [hm]
    · have hc : ¬ compare e.1 num = Ordering.eq := fun h => hk (by simpa using h)
      have hb : (e.1 == num) = false := by simpa using hk
      simp only [hc, false_and, ↓reduceIte, hb, Bool.false_eq_true]
      cases h : m[num]? with
      | some v => simp
      | none =>
        cases h2 : rest.findIdx? (fun e => e.1 == num) with
        | none => simp
        | some j => simp; omega

/-- **The index of a header** is `findObject`: for every object number. -/
theorem indexEntries_get? (os : ObjStm) (num : Nat) :
    (indexEntries os.entries)[num]? = findObject os num := by
  unfold indexEntries findObject
  rw [indexEntries_go num os.entries 0 ∅]
  simp

/-- A decoded object stream with constant-time header access (task 13.25): the entries as an
array and the object numbers in an ordered map. Both are tied to the list by proof. -/
structure ObjStmIx where
  /-- The decoded object stream. -/
  os : ObjStm
  /-- The header entries, as an array. -/
  arr : Array (Nat × Nat)
  /-- The object numbers of the header, with their index. -/
  ix : Std.TreeMap Nat Nat compare
  /-- `arr` is the entry list. -/
  arr_eq : arr = os.entries.toArray
  /-- `ix` is `findObject`. -/
  ix_eq : ∀ num, ix[num]? = findObject os num

/-- Index a decoded object stream. -/
def ObjStmIx.of (os : ObjStm) : ObjStmIx :=
  ⟨os, os.entries.toArray, indexEntries os.entries, rfl, indexEntries_get? os⟩

/-- `selectMember` through the constant-time header. -/
def selectMemberIx (x : ObjStmIx) (limits : Limits) (off c num idx : Nat) :
    Except Error PdfObject :=
  if x.ix[num]? = some idx then getObjectWith x.os limits idx x.arr[idx]? x.arr[idx + 1]?
  else .error (.malformed off s!"object {num} is not at index {idx} of object stream {c}")

/-- **Constant-time selection is `selectMember`.** -/
theorem selectMemberIx_eq (x : ObjStmIx) (limits : Limits) (off c num idx : Nat) :
    selectMemberIx x limits off c num idx = selectMember x.os limits off c num idx := by
  unfold selectMemberIx selectMember
  rw [x.ix_eq num, x.arr_eq, List.getElem?_toArray, List.getElem?_toArray,
    getObject_eq_with]

/-- Decoded object streams of one document, by container object number, each with its
constant-time header (`ObjStmIx`). Task 13.37: an ordered map of indexed decodes; it was a
list of `(container, ObjStm)` pairs, so a cache hit scanned the list of containers and then
the header list of the container (linear in each). -/
abbrev Cache := Std.TreeMap Nat ObjStmIx compare

/-- The cached decode of container `c`, if any. -/
def Cache.find? (cache : Cache) (c : Nat) : Option ObjStm := cache[c]?.map ObjStmIx.os

/-- The empty cache finds nothing. -/
theorem Cache.find?_empty (c : Nat) : Cache.find? (∅ : Cache) c = none := by
  simp [Cache.find?]

/-- A cache with container `c` added finds its decode at `c` and is unchanged elsewhere. -/
theorem Cache.find?_insert (cache : Cache) (c c' : Nat) (x : ObjStmIx) :
    Cache.find? (cache.insert c x) c' = if c = c' then some x.os else cache.find? c' := by
  unfold Cache.find?
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : c = c'
  · subst h; simp
  · have : ¬ compare c c' = Ordering.eq := fun h' => h (by simpa using h')
    simp [this, h]

/-- **The container stage of rule O6**: parse the container at `off` (its `/Length` resolved
with `fuel`), check its header against the entry, apply `pre`, decode it. The result depends
on the container only, not on which member is fetched, which is what lets a document keep it
(`fetchCompressedVia_eq`). -/
def containerDecode (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel off c : Nat) : Except Error ObjStm :=
  match Length.parseIndirectResolved lookup limits bytes fuel off pre with
  | .error e => .error e
  | .ok (io, _) =>
    if io.num = c ∧ io.gen = 0 then
      match io.body with
      | .obj _ => .error (.malformed off "object stream container is not a stream")
      | .stream st0 =>
        match pre.f c st0 with
        | .error e => .error e
        | .ok st => decodeObjStm limits st
    else .error (.malformed off "object header does not match the cross-reference entry")

/-- **Fetch with a given container decoder** (task 13.25): `fetchCompressed` where the decode
of container `c` (entry `inUse off 0`) is `dec c off` instead of being recomputed. -/
def fetchCompressedVia (lookup : Nat → Option XrefEntry) (limits : Limits)
    (dec : Nat → Nat → Except Error ObjStmIx) (num : Nat) : Except Error PdfObject :=
  match lookup num with
  | some (.compressed c idx) =>
    if c = num then .error (.cycle 0 s!"object {num} is its own object stream")
    else
      match lookup c with
      | some (.inUse off g) =>
        if g = 0 then
          match dec c off with
          | .error e => .error e
          | .ok x => selectMemberIx x limits off c num idx
        else .error (.malformed off s!"object stream {c} has a non-zero generation")
      | some (.compressed c' _) =>
        .error (if c' = num then
          .cycle 0 s!"object streams {num} and {c} contain each other"
          else .malformed 0 s!"object stream {c} is itself in an object stream")
      | some (.free _ _) => .error (.malformed 0 (containerMissingMsg c))
      | none => .error (.malformed 0 (containerMissingMsg c))
  | _ => .error (.malformed 0 s!"object {num} is not in an object stream")

/-- **A stored decoder gives the same fetch** (task 13.25): if `dec c off` is the container
stage `containerDecode` for every container entry, `fetchCompressedVia` is `fetchCompressed`
(same values, same errors). -/
theorem fetchCompressedVia_eq (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num : Nat) (dec : Nat → Nat → Except Error ObjStmIx)
    (hdec : ∀ c off g, lookup c = some (.inUse off g) →
      dec c off = (containerDecode pre lookup limits bytes fuel off c).map ObjStmIx.of) :
    fetchCompressedVia lookup limits dec num =
      fetchCompressed pre lookup limits bytes fuel num := by
  unfold fetchCompressed fetchCompressedTrace fetchCompressedVia
  rcases hn : lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  by_cases hcn : c = num
  · simp only [hcn, ↓reduceIte]
  · simp only [hcn, ↓reduceIte]
    rcases hcl : lookup c with _ | (⟨_, _⟩ | ⟨off, g⟩ | ⟨_, _⟩)
    all_goals simp only
    by_cases hg : g = 0
    · simp only [hg, ↓reduceIte]
      rw [hdec c off g hcl]
      unfold containerDecode
      rcases Length.parseIndirectResolved lookup limits bytes fuel off pre with e | ⟨io, _⟩
      · rfl
      · simp only
        by_cases hio : io.num = c ∧ io.gen = 0
        · simp only [hio, and_self, ↓reduceIte]
          rcases io.body with _ | st0
          · rfl
          · simp only
            rcases pre.f c st0 with e | st
            · rfl
            · simp only
              rcases decodeObjStm limits st with e | os
              · rfl
              · have hs := selectMemberIx_eq (ObjStmIx.of os) limits off c num idx
                simp only [Except.map]
                rw [hs]
                simp only [ObjStmIx.of, selectMember]
                by_cases hf : findObject os num = some idx <;> simp [hf]
        · simp only [hio, ↓reduceIte]
          rfl
    · simp only [hg, ↓reduceIte]

/-- **Budgeted, cached fetch** (tasks 3.13, 4.5): `fetchCompressedTrace` (rule O6) with the
container parsed by `Length.parseIndirectResolvedB` (its `/Length` resolution charged) and its
decode charged against `budget` (`decodeObjStmB`), done at most once per container: a container
found in `cache` is not parsed nor decoded again. Returns the result, the budget and the cache
(the new decode added). -/
def fetchCompressedB (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num : Nat) (budget : Budget) (cache : Cache) :
    (Except Error PdfObject) × Budget × Cache :=
  match lookup num with
  | some (.compressed c idx) =>
    if c = num then (.error (.cycle 0 s!"object {num} is its own object stream"), budget, cache)
    else
      match lookup c with
      | some (.inUse off g) =>
        if g = 0 then
          match cache[c]? with
          | some x => (selectMemberIx x limits off c num idx, budget, cache)
          | none =>
            match Length.parseIndirectResolvedB lookup limits bytes fuel off pre budget with
            | (.error e, b0) => (.error e, b0, cache)
            | (.ok (io, _), b0) =>
              if io.num = c ∧ io.gen = 0 then
                match io.body with
                | .obj _ =>
                  (.error (.malformed off "object stream container is not a stream"), b0,
                    cache)
                | .stream st0 =>
                  match pre.f c st0 with
                  | .error e => (.error e, b0, cache)
                  | .ok st =>
                    match decodeObjStmB limits b0 st with
                    | (.error e, b1) => (.error e, b1, cache)
                    | (.ok os, b1) =>
                      (selectMemberIx (ObjStmIx.of os) limits off c num idx, b1,
                        cache.insert c (ObjStmIx.of os))
              else (.error (.malformed off
                "object header does not match the cross-reference entry"), b0, cache)
        else (.error (.malformed off s!"object stream {c} has a non-zero generation"), budget,
          cache)
      | some (.compressed c' _) =>
        (.error (if c' = num then
          .cycle 0 s!"object streams {num} and {c} contain each other"
          else .malformed 0 s!"object stream {c} is itself in an object stream"), budget, cache)
      | some (.free _ _) => (.error (.malformed 0 (containerMissingMsg c)), budget, cache)
      | none => (.error (.malformed 0 (containerMissingMsg c)), budget, cache)
  | _ => (.error (.malformed 0 s!"object {num} is not in an object stream"), budget, cache)

/-- `fetchCompressedB` never increases the budget. -/
theorem fetchCompressedB_le (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num : Nat) (budget : Budget) (cache : Cache) :
    (fetchCompressedB pre lookup limits bytes fuel num budget cache).2.1.remaining ≤
      budget.remaining := by
  unfold fetchCompressedB
  rcases hn : lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  all_goals try exact Nat.le_refl _
  by_cases hcn : c = num
  · simp only [hcn, ↓reduceIte]; exact Nat.le_refl _
  · simp only [hcn, ↓reduceIte]
    rcases hcl : lookup c with _ | (⟨_, _⟩ | ⟨off, g⟩ | ⟨_, _⟩)
    all_goals simp only
    all_goals try exact Nat.le_refl _
    by_cases hg : g = 0
    · simp only [hg, ↓reduceIte]
      rcases hf : cache[c]? with _ | x
      · simp only
        have hp0 := Length.parseIndirectResolvedB_le lookup limits bytes fuel off pre budget
        rcases hp : Length.parseIndirectResolvedB lookup limits bytes fuel off pre budget with
          ⟨r0, b0⟩
        rw [hp] at hp0
        simp only at hp0
        rcases r0 with e | ⟨io, r⟩
        · exact hp0
        · simp only
          split
          · rcases hb : io.body with o | st0
            · exact hp0
            · simp only
              rcases hpre : pre.f c st0 with e | st
              · exact hp0
              · simp only
                have hd0 := decodeObjStmB_le limits b0 st
                rcases hds : decodeObjStmB limits b0 st with ⟨r1, b1⟩
                rw [hds] at hd0
                rcases r1 with e | os <;> (simp only at hd0 ⊢; omega)
          · exact hp0
      · exact Nat.le_refl _
    · simp only [hg, ↓reduceIte]; exact Nat.le_refl _

/-- **Cost of one fetch**: at most `(fuel + 1) · Length.allowance` (the container's `/Length`
resolution and one container decode). *Restated by task 4.5* (it was one allowance while
the decodes of the `/Length` resolution were not charged). -/
theorem fetchCompressedB_cost (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel num : Nat) (budget : Budget) (cache : Cache) :
    budget.remaining ≤
      (fetchCompressedB pre lookup limits bytes fuel num budget cache).2.1.remaining +
        (fuel + 1) * Length.allowance limits bytes := by
  have hK : ∀ st : Stream, st.data.size ≤ bytes.size →
      (limits.maxFilters + 1) * (limits.maxDecodedStreamBytes + st.data.size) ≤
        Length.allowance limits bytes :=
    fun st hs => Nat.mul_le_mul_left _ (by omega)
  rw [Nat.succ_mul]
  unfold fetchCompressedB
  rcases hn : lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  all_goals try omega
  by_cases hcn : c = num
  · simp only [hcn, ↓reduceIte]; omega
  · simp only [hcn, ↓reduceIte]
    rcases hcl : lookup c with _ | (⟨_, _⟩ | ⟨off, g⟩ | ⟨_, _⟩)
    all_goals simp only
    all_goals try omega
    by_cases hg : g = 0
    · simp only [hg, ↓reduceIte]
      rcases hf : cache[c]? with _ | x
      · simp only
        have hp0 := Length.parseIndirectResolvedB_cost lookup limits bytes fuel off pre budget
        rcases hp : Length.parseIndirectResolvedB lookup limits bytes fuel off pre budget with
          ⟨r0, b0⟩
        rw [hp] at hp0
        simp only at hp0
        rcases r0 with e | ⟨io, r⟩
        · (try simp only); omega
        · simp only
          split
          · rcases hb : io.body with o | st0
            · (try simp only); omega
            · simp only
              have hd := Length.parseIndirectResolvedB_data (by rw [hp]) hb
              rcases hpre : pre.f c st0 with e | st
              · (try simp only); omega
              · simp only
                have hle : st.data.size ≤ bytes.size := by
                  have := pre.le c st0 st hpre; omega
                have hc := decodeObjStmB_cost limits b0 st
                have hk := hK st hle
                rcases hds : decodeObjStmB limits b0 st with ⟨r1, b1⟩
                rw [hds] at hc
                rcases r1 with e | os <;> (simp only at hc ⊢; omega)
          · (try simp only); omega
      · (try simp only); omega
    · simp only [hg, ↓reduceIte]; omega

/-- **A cache hit costs nothing**: when the container of `num` is cached, the member is
selected from the cached decode and the budget and the cache are unchanged. -/
theorem fetchCompressedB_hit {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num c idx off : Nat} {budget : Budget} {cache : Cache}
    {os : ObjStm} (hn : lookup num = some (.compressed c idx)) (hne : c ≠ num)
    (hc : lookup c = some (.inUse off 0)) (hf : cache.find? c = some os) :
    fetchCompressedB pre lookup limits bytes fuel num budget cache =
      (selectMember os limits off c num idx, budget, cache) := by
  unfold Cache.find? at hf
  rcases hx : cache[c]? with _ | x
  · simp [hx] at hf
  · simp only [hx, Option.map_some, Option.some.injEq] at hf
    subst hf
    simp [fetchCompressedB, hn, hne, hc, hx, selectMemberIx_eq]

/-- **Exact cache**: every cached container `c` is the decode (`decodeObjStm`, unbudgeted) of
the stream object that the cross-reference entry of `c` points at, read as
`fetchCompressedTrace` reads it. -/
def CacheExact (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel : Nat) (cache : Cache) : Prop :=
  ∀ c os, cache.find? c = some os → ∃ off io r st0 st, lookup c = some (.inUse off 0) ∧
    Length.parseIndirectResolved lookup limits bytes fuel off pre = .ok (io, r) ∧
    io.num = c ∧ io.gen = 0 ∧ io.body = .stream st0 ∧ pre.f c st0 = .ok st ∧
    decodeObjStm limits st = .ok os

/-- The empty cache is exact. -/
theorem cacheExact_nil (pre : Pre) (lookup : Nat → Option XrefEntry) (limits : Limits)
    (bytes : ByteArray) (fuel : Nat) : CacheExact pre lookup limits bytes fuel ∅ := by
  intro c os h; simp [Cache.find?_empty] at h

/-- **The cache returns what `fetchCompressed` would** (tasks 3.13, 4.5; a-posteriori form):
with an exact cache, if at least one `Length.allowance` is left after the fetch,
`fetchCompressedB` returned exactly `fetchCompressed`'s result, and the cache stays exact. -/
theorem fetchCompressedB_eq_post {pre : Pre} {lookup : Nat → Option XrefEntry}
    {limits : Limits} {bytes : ByteArray} {fuel num : Nat} {budget : Budget} {cache : Cache}
    (hc : CacheExact pre lookup limits bytes fuel cache)
    (h : Length.allowance limits bytes ≤
      (fetchCompressedB pre lookup limits bytes fuel num budget cache).2.1.remaining) :
    (fetchCompressedB pre lookup limits bytes fuel num budget cache).1 =
      fetchCompressed pre lookup limits bytes fuel num ∧
    CacheExact pre lookup limits bytes fuel
      (fetchCompressedB pre lookup limits bytes fuel num budget cache).2.2 := by
  revert h
  unfold fetchCompressedB fetchCompressed fetchCompressedTrace
  rcases hn : lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  all_goals try exact fun _ => ⟨by first | rfl | trivial, hc⟩
  by_cases hcn : c = num
  · simp only [hcn, ↓reduceIte]; exact fun _ => ⟨by first | rfl | trivial, hc⟩
  · simp only [hcn, ↓reduceIte]
    rcases hcl : lookup c with _ | (⟨_, _⟩ | ⟨off, g⟩ | ⟨_, _⟩)
    all_goals simp only
    all_goals try exact fun _ => ⟨by first | rfl | trivial, hc⟩
    by_cases hg : g = 0
    · subst hg
      simp only [↓reduceIte]
      rcases hf : cache[c]? with _ | x
      · simp only
        have heq := fun hA => Length.parseIndirectResolvedB_eq (lookup := lookup)
          (limits := limits) (bytes := bytes) (fuel := fuel) (pos := off) (pre := pre)
          (budget := budget) hA
        rcases hp : Length.parseIndirectResolvedB lookup limits bytes fuel off pre budget with
          ⟨r0, b0⟩
        rw [hp] at heq
        simp only at heq
        rcases r0 with e | ⟨io, r⟩
        · intro hA
          rw [← heq hA]
          exact ⟨by first | rfl | trivial, hc⟩
        · simp only
          by_cases hh : io.num = c ∧ io.gen = 0
          · simp only [hh, and_self, ↓reduceIte]
            rcases hb : io.body with o | st0
            · intro hA
              rw [← heq hA]
              simp only [hh, and_self, ↓reduceIte, hb]
              exact ⟨by first | rfl | trivial, hc⟩
            · simp only
              have hd := Length.parseIndirectResolvedB_data (by rw [hp]) hb
              rcases hpre : pre.f c st0 with e | st
              · intro hA
                rw [← heq hA]
                simp only [hh, and_self, ↓reduceIte, hb, hpre]
                exact ⟨by first | rfl | trivial, hc⟩
              simp only
              have hd0 := decodeObjStmB_le limits b0 st
              have hle : ∀ b : Budget, Length.allowance limits bytes ≤ b.remaining →
                  (limits.maxFilters + 1) * (limits.maxDecodedStreamBytes + st.data.size) ≤
                    b.remaining := fun b hb =>
                Nat.le_trans (Nat.mul_le_mul_left _ (by have := pre.le c st0 st hpre; omega)) hb
              have he := fun hA => decodeObjStmB_eq (budget := b0) (hle b0 hA)
              rcases hds : decodeObjStmB limits b0 st with ⟨r1, b1⟩
              rw [hds] at he hd0
              simp only at he hd0
              intro hA
              have hA0 : Length.allowance limits bytes ≤ b0.remaining := by
                rcases r1 with e | os <;> (simp only at hA; omega)
              rw [← heq hA0]
              simp only [hh, and_self, ↓reduceIte, hb, hpre]
              rw [← he hA0]
              rcases r1 with e | os
              · exact ⟨by first | rfl | trivial, hc⟩
              · refine ⟨?_, ?_⟩
                · simp only [selectMemberIx_eq, ObjStmIx.of, selectMember]
                  split <;> rfl
                intro c' os' hf'
                rw [Cache.find?_insert] at hf'
                by_cases hk : c = c'
                · subst hk
                  simp only [↓reduceIte, Option.some.injEq] at hf'
                  subst hf'
                  exact ⟨off, io, r, st0, st, hcl, (heq hA0).symm, hh.1, hh.2, hb, hpre,
                    (he hA0).symm⟩
                · simp only [hk, ↓reduceIte] at hf'
                  exact hc c' os' hf'
          · simp only [hh, ↓reduceIte]
            intro hA
            rw [← heq hA]
            simp only [hh, ↓reduceIte]
            exact ⟨by first | rfl | trivial, hc⟩
      · simp only
        intro _
        obtain ⟨off', io, r, st0, st, hl', hp, hnum, hgen, hb, hpre, hd⟩ :=
          hc c x.os (by simp [Cache.find?, hf])
        rw [hcl] at hl'
        simp only [Option.some.injEq, XrefEntry.inUse.injEq] at hl'
        obtain ⟨rfl, -⟩ := hl'
        simp only [hp, hnum, hgen, and_self, ↓reduceIte, hb, hpre, hd]
        refine ⟨?_, hc⟩
        simp only [selectMemberIx_eq, selectMember]
        split <;> rfl
    · simp only [hg, ↓reduceIte]; exact fun _ => ⟨by first | rfl | trivial, hc⟩

/-- **The cache returns what `fetchCompressed` would** (a-priori form, *restated by task
4.5*): with an exact cache and at least `(fuel + 2) · Length.allowance` before the fetch,
`fetchCompressedB` returns exactly `fetchCompressed`'s result, and the cache stays exact. -/
theorem fetchCompressedB_eq {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num : Nat} {budget : Budget} {cache : Cache}
    (hc : CacheExact pre lookup limits bytes fuel cache)
    (h : (fuel + 2) * Length.allowance limits bytes ≤ budget.remaining) :
    (fetchCompressedB pre lookup limits bytes fuel num budget cache).1 =
      fetchCompressed pre lookup limits bytes fuel num ∧
    CacheExact pre lookup limits bytes fuel
      (fetchCompressedB pre lookup limits bytes fuel num budget cache).2.2 := by
  apply fetchCompressedB_eq_post hc
  have := fetchCompressedB_cost pre lookup limits bytes fuel num budget cache
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, Nat.succ_mul] at h
  omega

/-- **Depth bound** for objects fetched by `fetchCompressedB`. -/
theorem fetchCompressedB_depth {pre : Pre} {lookup : Nat → Option XrefEntry} {limits : Limits}
    {bytes : ByteArray} {fuel num : Nat} {budget : Budget} {cache : Cache} {o : PdfObject}
    (h : (fetchCompressedB pre lookup limits bytes fuel num budget cache).1 = .ok o) :
    o.depth ≤ limits.maxObjectDepth := by
  have hs : ∀ os off c idx, selectMember os limits off c num idx = .ok o →
      o.depth ≤ limits.maxObjectDepth := by
    intro os off c idx hm
    unfold selectMember at hm
    split at hm
    · exact getObject_depth hm
    · cases hm
  have hx : ∀ x off c idx, selectMemberIx x limits off c num idx = .ok o →
      o.depth ≤ limits.maxObjectDepth := fun x off c idx hm =>
    hs x.os off c idx (by rw [← selectMemberIx_eq]; exact hm)
  unfold fetchCompressedB at h
  repeat' split at h
  all_goals first | cases h | exact hx _ _ _ _ h

/-! ## Tests -/

section Tests

/-- Test helper: an error summary. -/
private def errS : Error → String
  | .malformed o m => s!"malformed@{o}:{m}"
  | .limitExceeded k => s!"limit:{reprStr k}"
  | .unsupported w => s!"unsupported:{w}"
  | .cycle o w => s!"cycle@{o}:{w}"
  | .encryption w => s!"encryption:{w}"


/-- Test helper: `fetchCompressed` summarised. -/
private def fc (lookup : Nat → Option XrefEntry) (b : ByteArray) (num : Nat) :
    Sum String PdfObject :=
  match fetchCompressed Pre.id lookup Limits.default b 100 num with
  | .ok o => .inr o
  | .error e => .inl (errS e)

/-- Test helper: lookup from an explicit list of entries. -/
private def mkLookup (l : List (Nat × XrefEntry)) : Nat → Option XrefEntry :=
  fun n => l.lookup n

/-- `raw3` (see `ObjStmDecode`) compressed with Python's `zlib.compress`. -/
private def z3 : ByteArray := ⟨#[120, 156, 51, 52, 80, 48, 80, 48, 52, 4, 35, 35, 5, 67, 75, 5,
  27, 27, 5, 125, 71, 5, 67, 5, 59, 59, 174, 104, 67, 5, 35, 5, 227, 88, 46, 141, 140, 76, 77,
  46, 0, 153, 183, 7, 166]⟩


private def dictA : PdfObject := .dict [(Name.ofString "A", .int 1)]
private def arr123 : PdfObject := .array [.int 1, .int 2, .int 3]
private def strHi : PdfObject := .string "hi".toUTF8.toList


/-- A file holding object stream `20 0 obj` (Flate, the three objects of `raw3`) at offset 0. -/
private def file20 : ByteArray :=
  "20 0 obj\n<< /Type /ObjStm /N 3 /First 17 /Filter /FlateDecode /Length 45 >>\nstream\n".toUTF8
    ++ z3 ++ "\nendstream\nendobj\n".toUTF8

/-- Lookup for `file20`: objects 10–12 in stream 20. -/
private def lookup20 : Nat → Option XrefEntry :=
  mkLookup [(20, .inUse 0 0), (10, .compressed 20 0), (11, .compressed 20 1),
    (12, .compressed 20 2), (13, .compressed 20 1), (30, .compressed 31 0), (31, .compressed 20 0),
    (40, .compressed 41 0), (41, .inUse 0 0)]

-- valid fetches through the xref
#guard fc lookup20 file20 10 == .inr dictA
#guard fc lookup20 file20 11 == .inr arr123
#guard fc lookup20 file20 12 == .inr strHi
#guard (fetchCompressedTrace Pre.id lookup20 Limits.default file20 100 12).parses == 1
#guard (fetchCompressedTrace Pre.id lookup20 Limits.default file20 100 12).decodes == 1
-- xref index and stream header disagree (13 claims index 1, which holds object 11)
#guard fc lookup20 file20 13 == .inl "malformed@0:object 13 is not at index 1 of object stream 20"
-- nested container: 30 is in 31, which is itself in 20
#guard fc lookup20 file20 30 == .inl "malformed@0:object stream 31 is itself in an object stream"
-- two object streams containing each other: a cycle (task 2.13)
#guard fc (mkLookup [(50, .compressed 51 0), (51, .compressed 50 0)]) file20 50 ==
  .inl "cycle@0:object streams 50 and 51 contain each other"
-- container header mismatch: entry 41 points at `20 0 obj`
#guard fc lookup20 file20 40 ==
  .inl "malformed@0:object header does not match the cross-reference entry"
-- not compressed / missing
#guard (fc lookup20 file20 20).isLeft
#guard (fc lookup20 file20 99).isLeft
-- an uncompressed container, with an indirect /Length
#guard fc (mkLookup [(1, .inUse 0 0), (2, .inUse 87 0), (7, .compressed 1 0)])
  ("1 0 obj\n<< /Type /ObjStm /N 1 /First 4 /Length 2 0 R >>\nstream\n7 0 42\nendstream\nendobj\n"
    ++ "2 0 obj 6 endobj\n").toUTF8 7 == .inr (.int 42)

/-- Bytes of `Tests/adversarial/objstm-self-container.pdf` (378 B, SHA-256 `91dcdb06…41ea`):
the xref stream (object 4 at offset 223) marks object 5 as type 2 in object stream 5. -/
private def selfContainerPdf : ByteArray := ⟨#[
  37, 80, 68, 70, 45, 49, 46, 55, 10, 37, 226, 227, 207, 211, 10, 49, 32, 48, 32, 111, 98, 106,
  10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47, 67, 97, 116, 97, 108, 111, 103, 32, 47, 80, 97,
  103, 101, 115, 32, 50, 32, 48, 32, 82, 32, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 50, 32,
  48, 32, 111, 98, 106, 10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47, 80, 97, 103, 101, 115, 32,
  47, 75, 105, 100, 115, 32, 91, 51, 32, 48, 32, 82, 93, 32, 47, 67, 111, 117, 110, 116, 32, 49,
  32, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 51, 32, 48, 32, 111, 98, 106, 10, 60, 60, 32,
  47, 84, 121, 112, 101, 32, 47, 80, 97, 103, 101, 32, 47, 80, 97, 114, 101, 110, 116, 32, 50,
  32, 48, 32, 82, 32, 47, 77, 101, 100, 105, 97, 66, 111, 120, 32, 91, 48, 32, 48, 32, 54, 49,
  50, 32, 55, 57, 50, 93, 32, 47, 82, 111, 116, 97, 116, 101, 32, 53, 32, 48, 32, 82, 32, 47, 82,
  101, 115, 111, 117, 114, 99, 101, 115, 32, 60, 60, 32, 62, 62, 32, 62, 62, 10, 101, 110, 100,
  111, 98, 106, 10, 52, 32, 48, 32, 111, 98, 106, 10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47,
  88, 82, 101, 102, 32, 47, 83, 105, 122, 101, 32, 54, 32, 47, 87, 32, 91, 49, 32, 52, 32, 50,
  93, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 47, 76, 101, 110, 103, 116, 104, 32,
  52, 50, 32, 62, 62, 10, 115, 116, 114, 101, 97, 109, 10, 0, 0, 0, 0, 0, 255, 255, 1, 0, 0, 0,
  15, 0, 0, 1, 0, 0, 0, 64, 0, 0, 1, 0, 0, 0, 121, 0, 0, 1, 0, 0, 0, 223, 0, 0, 2, 0, 0, 0, 5, 0,
  0, 10, 101, 110, 100, 115, 116, 114, 101, 97, 109, 10, 101, 110, 100, 111, 98, 106, 10, 115,
  116, 97, 114, 116, 120, 114, 101, 102, 10, 50, 50, 51, 10, 37, 37, 69, 79, 70, 10
]⟩

/-- Lookup decoded by hand from the file's xref stream (`/W [1 4 2]`, `/Size 6`). -/
private def selfContainerLookup : Nat → Option XrefEntry :=
  mkLookup [(0, .free 0 65535), (1, .inUse 15 0), (2, .inUse 64 0), (3, .inUse 121 0),
    (4, .inUse 223 0), (5, .compressed 5 0)]

#guard selfContainerPdf.size == 378
#guard fc selfContainerLookup selfContainerPdf 5 ==
  .inl "cycle@0:object 5 is its own object stream"
#guard (fetchCompressedTrace Pre.id selfContainerLookup Limits.default selfContainerPdf 6 5).parses == 0
-- pointing object 5 at the xref stream instead: a container that is not /Type /ObjStm
#guard fc (mkLookup [(4, .inUse 223 0), (5, .compressed 4 0)]) selfContainerPdf 5 ==
  .inl "malformed@0:object stream: /Type is not /ObjStm"

/-! ### Budgeted, cached fetches (task 3.13) -/

/-- Test helper: fetch `nums` in order from a budget of `n` bytes and an empty cache; the
results, the budget left and the cached containers. -/
private def fcb (lookup : Nat → Option XrefEntry) (b : ByteArray) (n : Nat) (nums : List Nat) :
    List (Sum String PdfObject) × Nat × List Nat :=
  let (rs, bud, cache) := nums.foldl (init := (([] : List (Sum String PdfObject)),
      (⟨n⟩ : Filter.Budget), (∅ : Cache)))
    fun (rs, bud, cache) num =>
      let (r, bud', cache') := fetchCompressedB Pre.id lookup Limits.default b 100 num bud cache
      let r' : Sum String PdfObject := match r with
        | .ok o => .inr o
        | .error e => .inl (errS e)
      (rs ++ [r'], bud', cache')
  (rs, bud.remaining, cache.keys)

-- one decode of container 20 (41 bytes charged), then three cache hits; only it is cached
#guard fcb lookup20 file20 1000 [10, 11, 12, 13] ==
  ([.inr dictA, .inr arr123, .inr strHi,
    .inl "malformed@0:object 13 is not at index 1 of object stream 20"], 959, [20])
-- not enough budget: the total-budget error, charged its cap; nothing cached
#guard fcb lookup20 file20 10 [10, 11] ==
  ([.inl "limit:SafePdf.LimitKind.decodedTotalBytes",
    .inl "limit:SafePdf.LimitKind.decodedTotalBytes"], 0, [])
-- structural errors are found before any decode and cost nothing
#guard fcb lookup20 file20 1000 [30, 40, 99] ==
  ([.inl "malformed@0:object stream 31 is itself in an object stream",
    .inl "malformed@0:object header does not match the cross-reference entry",
    .inl "malformed@0:object 99 is not in an object stream"], 1000, [])

end Tests

end SafePdf.Core.Xref.ObjStm