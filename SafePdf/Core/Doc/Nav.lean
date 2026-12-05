import SafePdf.Core.Doc

/-!
# Navigation: outline, destinations, links, page labels (task 4.2)

Plan.md §6 Phase 4 ("Outline, named destinations, internal links, page labels (Tier 1
navigation) — same visited-set discipline (outlines in the wild contain cycles)"), §5.2
(termination by visited sets and fuel), §4 S2 (totality). ISO 32000-2 §12.3.3 (document
outline), §12.3.2 (destinations, named destinations), §7.9.6 (name trees), §7.9.7 (number
trees), §12.6.4.2 (GoTo actions), §12.5.6.5 (link annotations), §12.4.2 (page labels).

**Navigation never fails the document.** Every function here is total and returns plain data:
a failed fetch, a value of the wrong shape, a cycle or a node reached twice is skipped and
counted in a `warnings` field (where the result has one), never an `Error`.

## Rules

* N1. **Lenient resolution.** Values are resolved one level (`Doc.resolve`); a fetch error or a
  stream counts as `null` (`res`, `getL`).
  Fetches go through `Doc.getObjectV` (tasks 13.25, 13.57), which is `getObjectShared`
  (`Doc.getObjectV_eq`: `OpenDoc.getObject`, with an object-stream container decoded under its
  share of a call's decode budget, `Doc.shareLimits`; a larger container is `limitExceeded`, a
  fetch error), each container decoded once per document instead of once per member.
  `pageLinks`, `outline` and `labelTable` run on the document with a call window
  (`Doc.withWindow`, tasks 13.53, 13.57; `pageLinksW_withWindow`, `outline_eq_outlineW`,
  `labelTable_eq_W`), so a container over its share of the document's cache is decoded once per
  call, not once per member.
* N2. **Trees** (name trees, number trees; `treeWalk`). A worklist in preorder: the root (a
  reference, or a direct dictionary processed before the loop) and then `/Kids` entries, which
  must be indirect references (§7.9.6). Popping a reference whose object number was already
  visited, or a `/Kids` element that is not a reference, is a **warning** and the branch is
  cut. Every fresh reference popped is marked visited and costs one unit of fuel; fuel is
  `objectCount`, and running out with work left is one warning. A node that is not a
  dictionary is a warning. Entries are collected from `/Names` (`/Nums`) of every node, in
  document order; a malformed key or an odd-length array is a warning per bad pair.
* N3. **Lookup** (`treeLookup`) uses the same walk with a wanted key: a node whose `/Limits`
  (two valid keys) exclude the key is skipped with its subtree, entries with other keys are
  dropped, and the walk stops at the first match. Name keys compare as raw bytes (§7.9.6);
  name-tree keys may also be names (lenient). Several lookups in one call (`pageLinks`,
  `outline`; task 13.33 also `Api.pageAnnotations` through `filterMapSt`) share a node cache (`treeLookupC`, `NameCache`, task 13.31): the same walk, but each node's `/Limits`,
  `/Kids` and an ordered index of its entries are read once per call, not once per lookup.
* N4. **Destinations** (§12.3.2). An explicit destination `[page /Fit …]` keeps its page
  reference (or integer page index, which some producers write) as data and resolves it to a
  page index of the document when it is one of its pages (`pageIndex`); otherwise the index
  is `none`. The fit spec is kept with optional (exact) numbers; an unknown fit name is kept.
  A **named destination** (name or string) is looked up in the catalog `/Dests` dictionary
  (PDF 1.1) and in the `/Names /Dests` name tree: names try the dictionary first, strings the
  tree first. The value is an array or a dictionary with `/D`; any other value, or no entry,
  is `Target.unresolved` with the name (kept as data). Named values are not followed further.
* N5. **Actions** (§12.6.4.2): `/A` with `/S /GoTo` resolves its `/D` as N4; any `/S /URI` is kept as `Target.uri` with its `/URI` string (at most `maxUriBytes`); any other action
  type is kept as `Target.action` with its `/S` bytes (GoToR, Launch, … — not followed).
  `/Dest` takes precedence over `/A` (§12.3.3, §12.5.6.5).
* N6. **Outline** (§12.3.3; `outline`). From `/Outlines /First`, a preorder worklist of
  `(reference, depth)`: a visited item pushes its `/First` (depth + 1) and then its `/Next`
  (same depth). A reference already visited (a `/Next` back to an earlier item, a `/First` to
  an ancestor) or equal to the outline root is a warning and that branch is cut; fuel is
  `objectCount`. `/Prev`, `/Last`, `/Parent` and `/Count` are not used for the walk
  (`/Count` is kept). Items come out as a **flat preorder list with depths**; titles are raw
  bytes (text decoding is phase 6; strings of encrypted files are not yet decrypted, task
  4.3b).
* N7. **Links** (§12.5.6.5; `pageLinks`). The page's own `/Annots` (resolved one level), each
  element resolved one level; dictionaries with `/Subtype /Link` and a valid `/Rect`
  (`Doc.rectOf`, normalized) give `(rect, target)` by N4/N5; others are skipped.
* N8. **Page labels** (§12.4.2; `pageLabel`). The `/PageLabels` number tree is enumerated (N2);
  each entry with a key `k ≥ 0` and a dictionary value is a range from page index `k`. Page
  `i` uses the range with the greatest start `≤ i` (the later one on ties); with no
  applicable range the label is the decimal `i + 1`. The label is `/P` followed by the
  numeric part for value `/St + (i − start)` (`/St` defaults to 1; a value below 1 counts as
  1) in style `/S`: `D` decimal, `R`/`r` roman upper/lower, `A`/`a` letters (A..Z, then AA..ZZ,
  AAA..: 27 is AA, 28 is BB); no `/S` means no numeric part. Roman and letter forms are used
  for values `1..3999` (`labelCap`); larger values fall back to decimal digits so that label
  length stays bounded (a `/St 1000000000` cannot produce a huge string). The labels of all
  pages (`pageLabels`) come from `LabelIdx` (task 13.33): the range of every page in one sweep
  over a bucket array of range starts, `O(n + r)` for `n` pages and `r` ranges.

## Work bounds

A tree walk and the outline walk each fetch at most `objectCount` nodes (one `getObject`
each, plus one-level resolutions of a bounded number of keys per node). Every outline item and
link may look up one named destination (one tree walk, pruned by `/Limits`), so the outline
costs at most `objectCount · (objectCount + c)` fetches in the worst case (an unpruned
adversarial name tree); with valid `/Limits` a lookup fetches the kids of the nodes on one
root-to-leaf path only (each kid is fetched to read its `/Limits`). Within one `pageLinks` (or
`outline`) call the node cache reads each node once, and a lookup costs `O(log n)` per node it walks
(`n` links into a flat tree of `n` entries: `O(n log n)`, not `O(n²)`). The visited tests of
both walks use a `VSet` (`O(log n)`). `pageIndex` is linear in the page count.

## Theorems

* Totality: by construction (structural recursion on fuel, lists, and pairs).
* `popFresh_fresh`, `popOutline_fresh`: a popped reference was not visited. The tree walk
  tests visited references in a `VSet` mirroring `visited` (`popFreshV_eq`, task 13.31).
  The outline walk tests visited references in a `VSet` that mirrors `visited ++ root`
  (`O(log n)`; task 13.26: a list scan made a flat outline of n items quadratic); the list
  stays the specification.
* `treeLoop_inv`, `treeLoop_nil`: the loop keeps the visited list duplicate-free and adds at
  most one node per unit of fuel; `visitTree_visited`; `treeWalk_visited_le` (**nodes visited ≤ objectCount**), `treeWalk_nodup`
  (**no node visited twice**); `treeLookup` and `treeEntries` are projections of `treeWalk`.
* `treeLookupC_eq` (the cached lookup is `treeLookup`, for every cache; via `lookupLoop_eq`,
  `nodeStep_kids`, `nodeStep_first`, `entIdx_get`), `namedValueC_eq`, `resolveDestC_eq`,
  `resolveActionC_eq`, `targetOfC_eq`, `linkOfC_eq`, `pageLinks_eq` (task 13.31);
  `outlineLoopC_eq` (the outline walk with the cache is `outlineLoop`), `outline_target`
  (every outline item carries `targetOf` of its dictionary), `filterMapSt_eq` (task 13.33).
* `rangeFor_zero`, `rangeFor_succ` (the range of page `i + 1` is the last range starting at
  `i + 1`, else that of page `i`), `startsArr_get`, `sweep_spec`, `LabelIdx.label_eq`,
  `pageLabels_eq` (task 13.33).
* `outlineLoop_inv`, `outline_ofState_inv`, `outline_inv`; `outline_visited_le`, `outline_nodup`, `outline_items_le` (**items ≤
  objectCount**), `outline_items_le_visited`.
* `labelTable_visited_le`, `labelTable_nodup`, `destsTree_visited_le`.
* Page-label formatting (`toRoman`, `toLetters`, `formatLabel`): `#guard` checks, including a
  round trip of `toRoman` on all of `1..3999`.
-/

set_option autoImplicit false

namespace SafePdf.Core.Doc.Nav

open SafePdf
open SafePdf.Core.Doc

/-! ## Lenient access (rule N1) -/

/-- Resolve one level, leniently: a reference is fetched once; a fetch error or a stream is
`null` (rule N1). -/
def res (doc : Doc) (limits : Limits) (o : PdfObject) : PdfObject :=
  match doc.resolveV limits o with
  | .ok v => v
  | .error _ => .null

/-- The value of key `k` resolved one level (rule N1); `null` if absent. -/
def getL (doc : Doc) (limits : Limits) (nd : Dict) (k : String) : PdfObject :=
  match Dict.get? nd (Name.ofString k) with
  | none => .null
  | some o => res doc limits o

/-- The raw (unresolved) value of key `k`. -/
def raw (nd : Dict) (k : String) : Option PdfObject := Dict.get? nd (Name.ofString k)

/-- Fetch object `n g` as a dictionary; `none` for anything else or a fetch error. -/
def fetchDict (doc : Doc) (limits : Limits) (n g : Nat) : Option Dict :=
  match doc.getObjectV limits n g with
  | .ok (.obj (.dict nd)) => some nd
  | _ => none

/-- Byte-lexicographic order on strings (name-tree key order, §7.9.6). -/
def bytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else bytesLe as bs

/-! ## Name trees and number trees (rules N2, N3) -/

/-- The kind of a tree: the entries key and the key type with its order. -/
structure TreeSpec (K : Type) where
  /-- `"Names"` (name tree) or `"Nums"` (number tree). -/
  entries : String
  /-- The key of an entry, if it has the right shape. -/
  keyOf : PdfObject → Option K
  /-- The key order. -/
  le : K → K → Bool

/-- Name trees (§7.9.6): string keys (names accepted leniently), byte order. -/
def nameTree : TreeSpec (List UInt8) where
  entries := "Names"
  keyOf := fun
    | .string s => some s.data.toList
    | .name n => some n.bytes
    | _ => none
  le := bytesLe

/-- Number trees (§7.9.7): integer keys. -/
def numberTree : TreeSpec Int where
  entries := "Nums"
  keyOf := fun
    | .int i => some i
    | _ => none
  le := fun a b => decide (a ≤ b)

/-- The key/value pairs of a `/Names` or `/Nums` array, and the number of bad pairs (a key of
the wrong shape, or a dangling last element). -/
def pairs {K : Type} (spec : TreeSpec K) : List PdfObject → List (K × PdfObject) × Nat
  | [] => ([], 0)
  | [_] => ([], 1)
  | k :: v :: rest =>
    let r := pairs spec rest
    match spec.keyOf k with
    | some key => ((key, v) :: r.1, r.2)
    | none => (r.1, r.2 + 1)

/-- Whether a `/Limits` value admits key `k` (rule N3); a malformed `/Limits` admits all. -/
def inLimits {K : Type} (spec : TreeSpec K) (k : K) : PdfObject → Bool
  | .array [lo, hi] =>
    match spec.keyOf lo, spec.keyOf hi with
    | some lo, some hi => spec.le lo k && spec.le k hi
    | _, _ => true
  | _ => true

/-- Key equality from the order. -/
def keyEq {K : Type} (spec : TreeSpec K) (a b : K) : Bool := spec.le a b && spec.le b a

/-- The walk state of a tree. -/
structure TreeState (K : Type) where
  /-- Kid references still to visit, next first. -/
  stack : List PdfObject
  /-- Object numbers of the visited nodes, newest first. -/
  visited : List Nat
  /-- An ordered set mirroring `visited` (the visited test in `O(log n)`; task 13.31, as the
  outline walk of 13.26: a list scan made a flat tree of n kids quadratic). -/
  seen : VSet visited
  /-- Entries found, newest first. -/
  out : List (K × PdfObject)
  /-- Problems skipped (rule N2). -/
  warnings : Nat

/-- What one node contributes (rules N2, N3): its kids, its (wanted) entries in order, and the
number of warnings. -/
def nodeStep {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K) (want : Option K)
    (nd : Dict) : List PdfObject × List (K × PdfObject) × Nat :=
  let skip : Bool :=
    match want with
    | some k => !inLimits spec k (getL doc limits nd "Limits")
    | none => false
  if skip then ([], [], 0)
  else
    let kids : List PdfObject × Nat :=
      match getL doc limits nd "Kids" with
      | .array xs => (xs, 0)
      | .null => ([], 0)
      | _ => ([], 1)
    let ents : List (K × PdfObject) × Nat :=
      match getL doc limits nd spec.entries with
      | .array xs => pairs spec xs
      | .null => ([], 0)
      | _ => ([], 1)
    let sel : List (K × PdfObject) :=
      match want with
      | some k => ents.1.filter (fun p => keyEq spec p.1 k)
      | none => ents.1
    (kids.1, sel, kids.2 + ents.2)

/-- Visit a node dictionary: push its kids (before the rest: preorder), record its entries. -/
def visitTree {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K) (want : Option K)
    (nd : Dict) (st : TreeState K) : TreeState K :=
  let r := nodeStep doc limits spec want nd
  { st with stack := r.1 ++ st.stack, out := r.2.1.reverse ++ st.out,
            warnings := st.warnings + r.2.2 }

/-- Pop the next fresh reference (rule N2): visited references and non-references are skipped
and counted. -/
def popFresh (visited : List Nat) :
    List PdfObject → Nat → Option (Nat × Nat × List PdfObject) × Nat
  | [], w => (none, w)
  | .ref n g :: rest, w =>
    if n ∈ visited then popFresh visited rest (w + 1) else (some (n, g, rest), w)
  | _ :: rest, w => popFresh visited rest (w + 1)

/-- `popFresh` with the visited test in the ordered set `seen` (`O(log n)` per test); equal to
`popFresh` (`popFreshV_eq`). -/
def popFreshV (visited : List Nat) (seen : VSet visited) :
    List PdfObject → Nat → Option (Nat × Nat × List PdfObject) × Nat
  | [], w => (none, w)
  | .ref n g :: rest, w =>
    if seen.has n then popFreshV visited seen rest (w + 1) else (some (n, g, rest), w)
  | _ :: rest, w => popFreshV visited seen rest (w + 1)

/-- **`popFreshV` is `popFresh`**: the set answers the list's membership test. -/
theorem popFreshV_eq (visited : List Nat) (seen : VSet visited) (s : List PdfObject) (w : Nat) :
    popFreshV visited seen s w = popFresh visited s w := by
  induction s generalizing w with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | ref n g =>
      unfold popFreshV popFresh
      by_cases h : n ∈ visited
      · have hs : seen.has n = true := (VSet.has_iff seen n).2 h
        simp only [hs, h, ↓reduceIte]
        exact ih (w + 1)
      · have hs : seen.has n = false := by
          cases hh : seen.has n
          · rfl
          · exact absurd ((VSet.has_iff seen n).1 hh) h
        simp only [hs, h, Bool.false_eq_true, ↓reduceIte]
    | _ => unfold popFreshV popFresh; exact ih (w + 1)

/-- The tree loop (rules N2, N3): one fresh node per unit of fuel. -/
def treeLoop {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K) (want : Option K) :
    Nat → TreeState K → TreeState K
  | 0, st => if st.stack.isEmpty then st else { st with warnings := st.warnings + 1 }
  | f + 1, st =>
    if want.isSome && !st.out.isEmpty then st
    else
      match popFreshV st.visited st.seen st.stack st.warnings with
      | (none, w) => { st with stack := [], warnings := w }
      | (some (n, g, rest), w) =>
        match fetchDict doc limits n g with
        | some nd =>
          treeLoop doc limits spec want f
            (visitTree doc limits spec want nd
              { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                        warnings := w })
        | none =>
          treeLoop doc limits spec want f
            { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                      warnings := w + 1 }

/-- The empty tree state with `w` warnings. -/
def TreeState.empty {K : Type} (w : Nat) : TreeState K := ⟨[], [], VSet.empty, [], w⟩

/-- **Walk a tree** from its root value (a reference, or a direct dictionary): fuel
`objectCount` (rule N2). -/
def treeWalk {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K) (want : Option K)
    (root : PdfObject) : TreeState K :=
  match root with
  | .ref _ _ => treeLoop doc limits spec want doc.file.objectCount ⟨[root], [], VSet.empty, [], 0⟩
  | .dict nd =>
    treeLoop doc limits spec want doc.file.objectCount
      (visitTree doc limits spec want nd (TreeState.empty 0))
  | .null => TreeState.empty 0
  | _ => TreeState.empty 1

/-- All entries of a tree, in document order. -/
def treeEntries {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (root : PdfObject) : List (K × PdfObject) :=
  (treeWalk doc limits spec none root).out.reverse

/-- The value of key `k` in a tree (rule N3), if found. -/
def treeLookup {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (root : PdfObject) (k : K) : Option PdfObject :=
  ((treeWalk doc limits spec (some k) root).out.reverse.head?).map Prod.snd

/-! ### Name-tree lookups through a node cache (task 13.31)

`treeLookup` walks the tree once per key and, at every node it does not prune, reads and
scans the node's whole `/Names` array: `n` string-named destinations of a flat tree (one node
of `n` entries) cost `O(n²)`. `treeLookupC` makes the same walk (same pruning, same visited
references, same fuel) but takes each node's `/Limits`, `/Kids` and an ordered index of its
entries (`NodeIdx`, first entry of a key wins) from a cache (`NameCache`) that is filled the
first time a node is reached and reused by every later lookup of the same call
(`pageLinksWith`). The cache only ever holds the value of the node it is keyed by
(`NameCache.hnodes`), so `treeLookupC_eq` holds for every cache. -/

/-- Byte order is reflexive. -/
theorem bytesLe_refl : ∀ a : List UInt8, bytesLe a a = true
  | [] => rfl
  | x :: xs => by
    unfold bytesLe
    simp only [UInt8.lt_irrefl, ↓reduceIte]
    exact bytesLe_refl xs

/-- Byte order is antisymmetric. -/
theorem bytesLe_antisymm : ∀ a b : List UInt8, bytesLe a b = true → bytesLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bytesLe] at h
  | _ :: _, [], h, _ => by simp [bytesLe] at h
  | x :: xs, y :: ys, h1, h2 => by
    unfold bytesLe at h1 h2
    by_cases hxy : x < y
    · have hyx : ¬ y < x := fun h => absurd (UInt8.lt_trans hxy h) (UInt8.lt_irrefl x)
      simp only [hxy, hyx, ↓reduceIte] at h2
      exact absurd h2 Bool.false_ne_true
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte] at h1
        exact absurd h1 Bool.false_ne_true
      · simp only [hxy, hyx, ↓reduceIte] at h1 h2
        have hx : x = y := by
          rw [UInt8.lt_iff_toNat_lt] at hxy hyx
          exact UInt8.toNat_inj.mp (by omega)
        rw [hx, bytesLe_antisymm xs ys h1 h2]

/-- Name-tree keys are equal exactly when they are equal as byte strings. -/
theorem keyEq_nameTree (a b : List UInt8) : keyEq nameTree a b = true ↔ a = b := by
  unfold keyEq
  simp only [nameTree, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact bytesLe_antisymm a b h1 h2
  · rintro rfl
    exact ⟨bytesLe_refl a, bytesLe_refl a⟩

/-- The ordered index of a node's entries: each key mapped to its first value. -/
def entIdx (l : List (List UInt8 × PdfObject)) : Std.TreeMap (List UInt8) PdfObject compare :=
  l.foldl (fun m kv => m.insertIfNew kv.1 kv.2) ∅

private theorem entIdx_fold_get (k : List UInt8) :
    ∀ (l : List (List UInt8 × PdfObject)) (m : Std.TreeMap (List UInt8) PdfObject compare),
      (l.foldl (fun m kv => m.insertIfNew kv.1 kv.2) m)[k]? =
        (match m[k]? with
          | some v => some v
          | none => ((l.filter fun p => keyEq nameTree p.1 k).head?).map Prod.snd)
  | [], m => by cases h : m[k]? <;> simp [h]
  | (k', v) :: rest, m => by
      simp only [List.foldl_cons]
      rw [entIdx_fold_get k rest, Std.TreeMap.getElem?_insertIfNew]
      by_cases hk : k' = k
      · subst hk
        have hkey : keyEq nameTree k' k' = true := (keyEq_nameTree k' k').2 rfl
        cases hm : m[k']? with
        | some v0 =>
          have hmem : k' ∈ m := by
            have h1 : (m[k']?).isSome = true := by simp [hm]
            rw [Std.TreeMap.isSome_getElem?_eq_contains] at h1
            exact Std.TreeMap.contains_iff_mem.mp h1
          simp [hmem]
        | none =>
          have hmem : ¬ k' ∈ m := by
            intro hin
            have h1 := Std.TreeMap.contains_iff_mem.mpr hin
            rw [← Std.TreeMap.isSome_getElem?_eq_contains] at h1
            simp [hm] at h1
          simp [hmem, hkey]
      · have hc : ¬ compare k' k = Ordering.eq := fun h => hk (by simpa using h)
        have hkey : keyEq nameTree k' k = false := by
          cases h : keyEq nameTree k' k
          · rfl
          · exact absurd ((keyEq_nameTree k' k).1 h) hk
        simp [hc, hkey]

/-- **The node index finds the first entry of a key** (the first entry the lookup's filter
keeps). -/
theorem entIdx_get (l : List (List UInt8 × PdfObject)) (k : List UInt8) :
    (entIdx l)[k]? = ((l.filter fun p => keyEq nameTree p.1 k).head?).map Prod.snd := by
  unfold entIdx
  rw [entIdx_fold_get]
  simp

/-- What a lookup needs of a name-tree node: `/Limits` and `/Kids` (resolved one level, rule
N1) and the index of its `/Names` entries (built on first use). -/
structure NodeIdx where
  /-- `/Limits`, resolved one level. -/
  lim : PdfObject
  /-- The `/Kids` array (empty if it is not an array). -/
  kids : List PdfObject
  /-- First value of each key of the `/Names` pairs. -/
  idx : Thunk (Std.TreeMap (List UInt8) PdfObject compare)

/-- The index of a node dictionary. -/
def NodeIdx.of (doc : Doc) (limits : Limits) (nd : Dict) : NodeIdx :=
  ⟨getL doc limits nd "Limits",
   (match getL doc limits nd "Kids" with
    | .array xs => xs
    | _ => []),
   Thunk.mk fun _ => match getL doc limits nd "Names" with
    | .array xs => entIdx (pairs nameTree xs).1
    | _ => ∅⟩

/-- The kids a lookup step pushes (rule N3): the node's kids unless `/Limits` exclude the
key. -/
theorem nodeStep_kids (doc : Doc) (limits : Limits) (k : List UInt8) (nd : Dict) :
    (nodeStep doc limits nameTree (some k) nd).1 =
      if inLimits nameTree k (NodeIdx.of doc limits nd).lim then (NodeIdx.of doc limits nd).kids
      else [] := by
  unfold nodeStep NodeIdx.of
  simp only []
  by_cases h : inLimits nameTree k (getL doc limits nd "Limits") = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases getL doc limits nd "Kids" <;> rfl
  · simp only [h, Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- The first entry a lookup step keeps: the node index's value of the key unless `/Limits`
exclude it. -/
theorem nodeStep_first (doc : Doc) (limits : Limits) (k : List UInt8) (nd : Dict) :
    ((nodeStep doc limits nameTree (some k) nd).2.1.head?).map Prod.snd =
      if inLimits nameTree k (NodeIdx.of doc limits nd).lim then
        (NodeIdx.of doc limits nd).idx.get[k]?
      else none := by
  unfold nodeStep NodeIdx.of
  simp only [thunk_get_mk]
  by_cases h : inLimits nameTree k (getL doc limits nd "Limits") = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have he : nameTree.entries = "Names" := rfl
    rw [he]
    cases getL doc limits nd "Names" with
    | array xs => rw [entIdx_get]
    | _ => simp
  · simp only [h, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rfl

/-- A list is empty exactly when its first element (mapped) is `none`. -/
private theorem head?_map_none {α β : Type} (f : α → β) (l : List α) :
    (l.head?).map f = none ↔ l = [] := by
  cases l <;> simp

/-- The node cache of a lookup call for the tree with root `root`: per object number, the
generation and the node's index (`none`: not a dictionary), and the root's index when the root
is a direct dictionary. Every stored value is that of its node (`hnodes`, `hroot`). -/
structure NameCache (doc : Doc) (limits : Limits) (root : PdfObject) where
  /-- Fetched nodes by object number. -/
  nodes : Std.TreeMap Nat (Nat × Option NodeIdx) compare
  /-- A stored node is the node of its reference. -/
  hnodes : ∀ n g o, nodes[n]? = some (g, o) → o = (fetchDict doc limits n g).map (NodeIdx.of doc limits)
  /-- The index of a direct root dictionary, once built. -/
  rootNode : Option NodeIdx
  /-- The stored root index is that of the root. -/
  hroot : ∀ nd ni, root = .dict nd → rootNode = some ni → ni = NodeIdx.of doc limits nd

/-- The empty cache. -/
def NameCache.empty {doc : Doc} {limits : Limits} {root : PdfObject} : NameCache doc limits root :=
  ⟨∅, fun n g o h => by simp at h, none, fun _ _ _ h => by simp at h⟩

/-- Fetch node `n g` and store it. -/
def NameCache.add {doc : Doc} {limits : Limits} {root : PdfObject} (c : NameCache doc limits root)
    (n g : Nat) : Option NodeIdx × NameCache doc limits root :=
  let o := (fetchDict doc limits n g).map (NodeIdx.of doc limits)
  (o, ⟨c.nodes.insert n (g, o), fun n' g' o' h => by
      rw [Std.TreeMap.getElem?_insert] at h
      by_cases hn : n = n'
      · subst hn
        simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rw [← h1, ← h2]
      · have hc : ¬ compare n n' = Ordering.eq := fun h => hn (by simpa using h)
        simp only [hc, ↓reduceIte] at h
        exact c.hnodes n' g' o' h,
    c.rootNode, c.hroot⟩)

/-- The node `n g`: from the cache, else fetched and stored. -/
def NameCache.node {doc : Doc} {limits : Limits} {root : PdfObject} (c : NameCache doc limits root)
    (n g : Nat) : Option NodeIdx × NameCache doc limits root :=
  match c.nodes[n]? with
  | some (g', o) => if g' = g then (o, c) else c.add n g
  | none => c.add n g

/-- The cache returns the node of the reference. -/
theorem NameCache.node_fst {doc : Doc} {limits : Limits} {root : PdfObject}
    (c : NameCache doc limits root) (n g : Nat) :
    (c.node n g).1 = (fetchDict doc limits n g).map (NodeIdx.of doc limits) := by
  unfold NameCache.node
  split
  · next g' o h =>
    split
    · next hg => subst hg; exact c.hnodes n g' o h
    · rfl
  · rfl

/-- The index of the direct root dictionary `nd`: from the cache, else built and stored. -/
def NameCache.rootOf {doc : Doc} {limits : Limits} {root : PdfObject} (c : NameCache doc limits root)
    (nd : Dict) (hr : root = .dict nd) : NodeIdx × NameCache doc limits root :=
  match c.rootNode with
  | some ni => (ni, c)
  | none =>
    let ni := NodeIdx.of doc limits nd
    (ni, ⟨c.nodes, c.hnodes, some ni, fun nd' ni' h' h => by
      rw [hr] at h'
      cases h'
      simp only [Option.some.injEq] at h
      exact h.symm⟩)

/-- The cache returns the root's index. -/
theorem NameCache.rootOf_fst {doc : Doc} {limits : Limits} {root : PdfObject}
    (c : NameCache doc limits root) (nd : Dict) (hr : root = .dict nd) :
    (c.rootOf nd hr).1 = NodeIdx.of doc limits nd := by
  unfold NameCache.rootOf
  split
  · next ni h => exact c.hroot nd ni hr h
  · rfl

/-- The tree loop of a lookup of key `k` (rules N2, N3) through the node cache: the walk of
`treeLoop` with `want = some k`, stopping at the first node with an entry of the key. -/
def lookupLoop (doc : Doc) (limits : Limits) (root : PdfObject) (k : List UInt8) :
    Nat → List PdfObject → (visited : List Nat) → VSet visited → NameCache doc limits root →
      Option PdfObject × NameCache doc limits root
  | 0, _, _, _, c => (none, c)
  | f + 1, stack, visited, seen, c =>
    match (popFreshV visited seen stack 0).1 with
    | none => (none, c)
    | some (n, g, rest) =>
      match c.node n g with
      | (some ni, c) =>
        if inLimits nameTree k ni.lim then
          match ni.idx.get[k]? with
          | some v => (some v, c)
          | none => lookupLoop doc limits root k f (ni.kids ++ rest) (n :: visited) (seen.insert n) c
        else lookupLoop doc limits root k f rest (n :: visited) (seen.insert n) c
      | (none, c) => lookupLoop doc limits root k f rest (n :: visited) (seen.insert n) c

/-- The popped reference does not depend on the warning count. -/
private theorem popFreshV_fst (visited : List Nat) (seen : VSet visited) (s : List PdfObject)
    (w w' : Nat) : (popFreshV visited seen s w).1 = (popFreshV visited seen s w').1 := by
  rw [popFreshV_eq, popFreshV_eq]
  induction s generalizing w w' with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | ref n g =>
      unfold popFresh
      split
      · exact ih _ _
      · rfl
    | _ => unfold popFresh; exact ih _ _

/-- Once a lookup has found its key, the loop stops (the entries are kept). -/
theorem treeLoop_found (doc : Doc) (limits : Limits) (k : List UInt8) :
    ∀ (f : Nat) (st : TreeState (List UInt8)), st.out ≠ [] →
      (treeLoop doc limits nameTree (some k) f st).out = st.out
  | 0, st, _ => by
    unfold treeLoop
    split <;> rfl
  | f + 1, st, h => by
    unfold treeLoop
    have hne : st.out.isEmpty = false := by
      cases hh : st.out with
      | nil => exact absurd hh h
      | cons _ _ => rfl
    simp only [Option.isSome_some, hne, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- **The cached loop is the tree loop** (for a state with no entry found yet, any cache). -/
theorem lookupLoop_eq (doc : Doc) (limits : Limits) (root : PdfObject) (k : List UInt8) :
    ∀ (f : Nat) (st : TreeState (List UInt8)) (stack : List PdfObject)
      (c : NameCache doc limits root), st.out = [] → st.stack = stack →
      (lookupLoop doc limits root k f stack st.visited st.seen c).1 =
        ((treeLoop doc limits nameTree (some k) f st).out.reverse.head?).map Prod.snd
  | 0, st, stack, c, hout, _ => by
    unfold treeLoop lookupLoop
    split <;> simp [hout]
  | f + 1, st, stack, c, hout, hst => by
    subst hst
    unfold treeLoop
    have hne : st.out.isEmpty = true := by rw [hout]; rfl
    simp only [Option.isSome_some, hne, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    unfold lookupLoop
    rw [popFreshV_fst st.visited st.seen st.stack 0 st.warnings]
    rcases hp : popFreshV st.visited st.seen st.stack st.warnings with ⟨_ | ⟨n, g, rest⟩, w⟩
    · simp [hout]
    · simp only []
      have hn := NameCache.node_fst c n g
      rcases hc : c.node n g with ⟨o, c'⟩
      rw [hc] at hn
      simp only [] at hn
      subst hn
      cases hf : fetchDict doc limits n g with
      | none =>
        simp only [Option.map_none]
        exact lookupLoop_eq doc limits root k f
          { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                    warnings := w + 1 } rest c' hout rfl
      | some nd =>
        simp only [Option.map_some]
        have hk := nodeStep_kids doc limits k nd
        have h1 := nodeStep_first doc limits k nd
        by_cases hin : inLimits nameTree k (NodeIdx.of doc limits nd).lim = true
        · simp only [hin, ↓reduceIte] at hk h1 ⊢
          cases hv : (NodeIdx.of doc limits nd).idx.get[k]? with
          | some v =>
            simp only []
            rw [hv] at h1
            have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 ≠ [] := by
              intro he
              rw [he] at h1
              simp at h1
            rw [treeLoop_found doc limits k f _ (by
              simp only [visitTree, hout, List.append_nil]
              intro he
              exact hsel (List.reverse_eq_nil_iff.mp he))]
            simp only [visitTree, hout, List.append_nil, List.reverse_reverse]
            exact h1.symm
          | none =>
            simp only []
            rw [hv] at h1
            have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 = [] :=
              (head?_map_none _ _).1 h1
            exact lookupLoop_eq doc limits root k f
              (visitTree doc limits nameTree (some k) nd
                { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                          warnings := w })
              _ c' (by simp only [visitTree, hsel, hout]; rfl) (by simp only [visitTree, hk])
        · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hk h1 ⊢
          have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 = [] :=
            (head?_map_none _ _).1 h1
          exact lookupLoop_eq doc limits root k f
            (visitTree doc limits nameTree (some k) nd
              { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                        warnings := w })
            _ c' (by simp only [visitTree, hsel, hout]; rfl) (by simp only [visitTree, hk]; rfl)

/-- The dictionary of a direct root. -/
def rootDict? : PdfObject → Option Dict
  | .dict nd => some nd
  | _ => none

/-- A root with a dictionary is that dictionary. -/
theorem rootDict?_eq {r : PdfObject} {nd : Dict} (h : rootDict? r = some nd) : r = .dict nd := by
  cases r <;> simp_all [rootDict?]

/-- Whether a root is a reference. -/
def isRefObj : PdfObject → Bool
  | .ref _ _ => true
  | _ => false

/-- **Lookup of key `k` through the node cache** `c` of the tree with root `root`: the walk of
`treeLookup` (`treeLookupC_eq`), each node read once per cache. Returns the cache extended
with the nodes this walk reached. -/
def treeLookupC (doc : Doc) (limits : Limits) (root : PdfObject) (c : NameCache doc limits root)
    (k : List UInt8) : Option PdfObject × NameCache doc limits root :=
  match h : rootDict? root with
  | some nd =>
    let (ni, c) := c.rootOf nd (rootDict?_eq h)
    if inLimits nameTree k ni.lim then
      match ni.idx.get[k]? with
      | some v => (some v, c)
      | none => lookupLoop doc limits root k doc.file.objectCount ni.kids [] VSet.empty c
    else lookupLoop doc limits root k doc.file.objectCount [] [] VSet.empty c
  | none =>
    if isRefObj root then lookupLoop doc limits root k doc.file.objectCount [root] [] VSet.empty c
    else (none, c)

/-- **`treeLookupC` is `treeLookup`** (rule N3) on a name tree, for every cache. -/
theorem treeLookupC_eq (doc : Doc) (limits : Limits) (root : PdfObject)
    (c : NameCache doc limits root) (k : List UInt8) :
    (treeLookupC doc limits root c k).1 = treeLookup doc limits nameTree root k := by
  unfold treeLookupC treeLookup treeWalk
  cases root with
  | ref n g =>
    simp only [rootDict?, isRefObj, ↓reduceIte]
    exact lookupLoop_eq doc limits (.ref n g) k _ ⟨[.ref n g], [], VSet.empty, [], 0⟩ [.ref n g] c
      rfl rfl
  | dict nd =>
    simp only [rootDict?]
    have hn := NameCache.rootOf_fst c nd rfl
    rcases hc : c.rootOf nd rfl with ⟨ni, c'⟩
    rw [hc] at hn
    simp only [] at hn
    subst hn
    simp only []
    have hk := nodeStep_kids doc limits k nd
    have h1 := nodeStep_first doc limits k nd
    by_cases hin : inLimits nameTree k (NodeIdx.of doc limits nd).lim = true
    · simp only [hin, ↓reduceIte] at hk h1 ⊢
      cases hv : (NodeIdx.of doc limits nd).idx.get[k]? with
      | some v =>
        simp only []
        rw [hv] at h1
        have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 ≠ [] := by
          intro he
          rw [he] at h1
          simp at h1
        rw [treeLoop_found doc limits k _ _ (by
          simp only [visitTree, TreeState.empty, List.append_nil]
          intro he
          exact hsel (List.reverse_eq_nil_iff.mp he))]
        simp only [visitTree, TreeState.empty, List.append_nil, List.reverse_reverse]
        exact h1.symm
      | none =>
        simp only []
        rw [hv] at h1
        have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 = [] :=
          (head?_map_none _ _).1 h1
        exact lookupLoop_eq doc limits (.dict nd) k _
          (visitTree doc limits nameTree (some k) nd (TreeState.empty 0)) _ c'
          (by simp only [visitTree, TreeState.empty, hsel]; rfl)
          (by simp only [visitTree, TreeState.empty, hk, List.append_nil])
    · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hk h1 ⊢
      have hsel : (nodeStep doc limits nameTree (some k) nd).2.1 = [] :=
        (head?_map_none _ _).1 h1
      exact lookupLoop_eq doc limits (.dict nd) k _
        (visitTree doc limits nameTree (some k) nd (TreeState.empty 0)) _ c'
        (by simp only [visitTree, TreeState.empty, hsel]; rfl)
        (by simp only [visitTree, TreeState.empty, hk]; rfl)
  | null => simp [rootDict?, isRefObj, TreeState.empty]
  | bool _ => simp [rootDict?, isRefObj, TreeState.empty]
  | int _ => simp [rootDict?, isRefObj, TreeState.empty]
  | real _ => simp [rootDict?, isRefObj, TreeState.empty]
  | string _ => simp [rootDict?, isRefObj, TreeState.empty]
  | name _ => simp [rootDict?, isRefObj, TreeState.empty]
  | array _ => simp [rootDict?, isRefObj, TreeState.empty]

/-! ## Destinations (rule N4) -/

/-- A fit specification (§12.3.2.2, Table 149); numbers are exact, `none` for `null`. -/
inductive Fit where
  /-- `/XYZ left top zoom`. -/
  | xyz (left top zoom : Option Decimal)
  /-- `/Fit`. -/
  | fit
  /-- `/FitH top`. -/
  | fitH (top : Option Decimal)
  /-- `/FitV left`. -/
  | fitV (left : Option Decimal)
  /-- `/FitR left bottom right top`. -/
  | fitR (left bottom right top : Option Decimal)
  /-- `/FitB`. -/
  | fitB
  /-- `/FitBH top`. -/
  | fitBH (top : Option Decimal)
  /-- `/FitBV left`. -/
  | fitBV (left : Option Decimal)
  /-- Another (or a missing: `[]`) fit name, kept as data. -/
  | unknown (name : List UInt8)
  deriving DecidableEq, Repr

/-- The `i`-th fit argument as a number, `none` if absent or not a number. -/
def fitArg (args : List PdfObject) (i : Nat) : Option Decimal := (args[i]?).bind numOf

/-- The fit spec of the elements after the page in an explicit destination. -/
def fitOf : List PdfObject → Fit
  | .name nm :: a =>
    if nm = Name.ofString "XYZ" then .xyz (fitArg a 0) (fitArg a 1) (fitArg a 2)
    else if nm = Name.ofString "Fit" then .fit
    else if nm = Name.ofString "FitH" then .fitH (fitArg a 0)
    else if nm = Name.ofString "FitV" then .fitV (fitArg a 0)
    else if nm = Name.ofString "FitR" then .fitR (fitArg a 0) (fitArg a 1) (fitArg a 2) (fitArg a 3)
    else if nm = Name.ofString "FitB" then .fitB
    else if nm = Name.ofString "FitBH" then .fitBH (fitArg a 0)
    else if nm = Name.ofString "FitBV" then .fitBV (fitArg a 0)
    else .unknown nm.bytes
  | _ => .unknown []

/-- The page designator of an explicit destination, as written. -/
inductive PageRef where
  /-- An indirect reference to a page object (§12.3.2.2). -/
  | ref (num gen : Nat)
  /-- An integer page index (remote destinations; also written by some producers locally). -/
  | index (i : Int)
  /-- Anything else. -/
  | other
  deriving DecidableEq, Repr

/-- An explicit destination in a document of `n` pages: the page as written, the page index if
it is one of the document's pages (else `none`: kept as data), and the fit. -/
structure Dest (n : Nat) where
  /-- The named destination this was reached through, if any. -/
  name : Option (List UInt8)
  /-- The page designator as written. -/
  target : PageRef
  /-- The resolved page index, if the designator is one of the document's pages. -/
  page : Option (Fin n)
  /-- The fit specification. -/
  fit : Fit
  deriving DecidableEq, Repr

/-- Where a link, an outline item or an action leads (rules N4, N5). -/
inductive Target (n : Nat) where
  /-- No destination or action (or a malformed one). -/
  | none
  /-- An explicit destination (possibly reached through a name). -/
  | dest (d : Dest n)
  /-- A named destination that was not found or whose value is malformed. -/
  | unresolved (name : List UInt8)
  /-- A URI action (`/S /URI`) with its `/URI` string, raw bytes of at most `maxUriBytes`
  (never followed). -/
  | uri (bytes : List UInt8)
  /-- Another action type, kept with its `/S` name bytes (not followed). -/
  | action (kind : List UInt8)
  deriving DecidableEq, Repr

/-- Longest `/URI` string kept by `Target.uri`; a longer one leaves a bare `Target.action`
(a URI is never truncated: a prefix could name another address). -/
def maxUriBytes : Nat := 8192

/-- The index of the page whose object number is `num`, if any. -/
def pageIndex (pages : Array Page) (num : Nat) : Option (Fin pages.size) :=
  pages.findFinIdx? (fun p => p.num == num)

/-- The page of a designator: a reference to one of the pages, or an in-range integer. -/
def pageOf (doc : Doc) : PdfObject → PageRef × Option (Fin doc.pages.size)
  | .ref n g => (.ref n g, pageIndex doc.pages n)
  | .int i =>
    (.index i, if h : 0 ≤ i ∧ i.toNat < doc.pages.size then some ⟨i.toNat, h.2⟩ else none)
  | _ => (.other, none)

/-- An explicit destination from its array elements; `none` for an empty array. -/
def explicitDest (doc : Doc) (name : Option (List UInt8)) :
    List PdfObject → Option (Dest doc.pages.size)
  | [] => none
  | p :: rest =>
    let t := pageOf doc p
    some ⟨name, t.1, t.2, fitOf rest⟩

/-- The catalog's `/Dests` dictionary (PDF 1.1), if any. -/
def destsDict (doc : Doc) (limits : Limits) : Option Dict :=
  match getL doc limits doc.catalog "Dests" with
  | .dict dd => some dd
  | _ => none

/-- `destsDict` is `destsDictOf` on the document's file and catalog. -/
theorem destsDict_eq (doc : Doc) (limits : Limits) :
    destsDict doc limits = destsDictOf doc.file limits doc.catalog := by
  unfold destsDict getL destsDictOf res
  cases Dict.get? doc.catalog (Name.ofString "Dests") with
  | none => rfl
  | some o =>
    simp only [Doc.resolveV_eq]
    cases resolveShared doc.file limits o with
    | error e => rfl
    | ok v => cases v <;> rfl

/-- The entry `k` of the catalog's `/Dests` dictionary (`Dict.get?`), through the document's
ordered index when `limits` are those it was built under (`O(log n)`), else by scanning
`destsDict` (task 13.24). -/
def destsLookup (doc : Doc) (limits : Limits) (k : Name) : Option PdfObject :=
  if limits = doc.dests.limits then
    match doc.dests.idx.get with
    | some m => Dict.getIdx m k
    | none => none
  else
    match destsDict doc limits with
    | some dd => Dict.get? dd k
    | none => none

/-- **`destsLookup` is the list scan** `Dict.get?` on `destsDict`, for every document and every
`limits` (duplicate keys included: both take the first entry). -/
theorem destsLookup_eq (doc : Doc) (limits : Limits) (k : Name) :
    destsLookup doc limits k =
      (match destsDict doc limits with
        | some dd => Dict.get? dd k
        | none => none) := by
  unfold destsLookup
  split
  · rename_i hl
    have h := doc.dests.h
    rw [← hl] at h
    rw [destsDict_eq]
    rw [h]
    cases destsDictOf doc.file limits doc.catalog with
    | none => rfl
    | some dd => exact Dict.getIdx_index dd k
  · rfl

/-- The root of the `/Names /Dests` name tree, unresolved (`null` if absent). -/
def destsRoot (doc : Doc) (limits : Limits) : PdfObject :=
  match getL doc limits doc.catalog "Names" with
  | .dict nd => (raw nd "Dests").getD .null
  | _ => .null

/-- The value of a named destination (rule N4): names try `/Dests` first, strings the name
tree first. -/
def namedValue (doc : Doc) (limits : Limits) (isName : Bool) (s : List UInt8) :
    Option PdfObject :=
  let viaDict : Unit → Option PdfObject := fun _ => destsLookup doc limits ⟨s⟩
  let viaTree : Unit → Option PdfObject := fun _ =>
    treeLookup doc limits nameTree (destsRoot doc limits) s
  if isName then (viaDict ()).orElse viaTree else (viaTree ()).orElse viaDict

/-- The target of a named destination's value: an array, or a dictionary with `/D`. -/
def namedTarget (doc : Doc) (limits : Limits) (s : List UInt8) (v : PdfObject) :
    Target doc.pages.size :=
  let arr : PdfObject :=
    match res doc limits v with
    | .dict dd => getL doc limits dd "D"
    | o => o
  match arr with
  | .array xs =>
    match explicitDest doc (some s) xs with
    | some d => .dest d
    | none => .unresolved s
  | _ => .unresolved s

/-- Resolve a destination value (rule N4): an explicit array, or a name or string naming one. -/
def resolveDest (doc : Doc) (limits : Limits) (o : PdfObject) : Target doc.pages.size :=
  let named (isName : Bool) (s : List UInt8) : Target doc.pages.size :=
    match namedValue doc limits isName s with
    | some v => namedTarget doc limits s v
    | none => .unresolved s
  match res doc limits o with
  | .array xs =>
    match explicitDest doc none xs with
    | some d => .dest d
    | none => .none
  | .name nm => named true nm.bytes
  | .string s => named false s.data.toList
  | _ => .none

/-- Resolve an action (rule N5): `GoTo` resolves its `/D`; `URI` keeps its string; other types
are kept by name. -/
def resolveAction (doc : Doc) (limits : Limits) (a : PdfObject) : Target doc.pages.size :=
  match res doc limits a with
  | .dict ad =>
    match getL doc limits ad "S" with
    | .name s =>
      if s = Name.ofString "GoTo" then resolveDest doc limits ((raw ad "D").getD .null)
      else if s = Name.ofString "URI" then
        match getL doc limits ad "URI" with
        | .string u => if u.size ≤ maxUriBytes then .uri u.data.toList else .action s.bytes
        | _ => .action s.bytes
      else .action s.bytes
    | _ => .none
  | _ => .none

/-- The target of an outline item or link annotation: `/Dest`, else `/A` (rule N5). -/
def targetOf (doc : Doc) (limits : Limits) (nd : Dict) : Target doc.pages.size :=
  match raw nd "Dest" with
  | some d => resolveDest doc limits d
  | none =>
    match raw nd "A" with
    | some a => resolveAction doc limits a
    | none => .none

/-! ### Destinations through the name-tree cache (task 13.31) -/

/-- The node cache of the document's `/Names /Dests` tree. -/
abbrev DestsCache (doc : Doc) (limits : Limits) : Type := NameCache doc limits (destsRoot doc limits)

/-- `namedValue` through the name-tree cache `c` (`namedValueC_eq`). -/
def namedValueC (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (isName : Bool)
    (s : List UInt8) : Option PdfObject × DestsCache doc limits :=
  if isName then
    match destsLookup doc limits ⟨s⟩ with
    | some v => (some v, c)
    | none => treeLookupC doc limits _ c s
  else
    match treeLookupC doc limits _ c s with
    | (some v, c) => (some v, c)
    | (none, c) => (destsLookup doc limits ⟨s⟩, c)

/-- **`namedValueC` is `namedValue`**, for every cache. -/
theorem namedValueC_eq (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (isName : Bool)
    (s : List UInt8) : (namedValueC doc limits c isName s).1 = namedValue doc limits isName s := by
  have ht := treeLookupC_eq doc limits _ c s
  unfold namedValueC namedValue
  cases isName with
  | true =>
    simp only [↓reduceIte]
    cases destsLookup doc limits ⟨s⟩ with
    | some v => rfl
    | none => simp only [Option.orElse, ht]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hc : treeLookupC doc limits (destsRoot doc limits) c s with ⟨r, c'⟩
    rw [hc] at ht
    simp only [] at ht
    rw [← ht]
    cases r <;> rfl

/-- `resolveDest` through the name-tree cache `c` (`resolveDestC_eq`). -/
def resolveDestC (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (o : PdfObject) :
    Target doc.pages.size × DestsCache doc limits :=
  let named (isName : Bool) (s : List UInt8) : Target doc.pages.size × DestsCache doc limits :=
    match namedValueC doc limits c isName s with
    | (some v, c) => (namedTarget doc limits s v, c)
    | (none, c) => (.unresolved s, c)
  match res doc limits o with
  | .array xs =>
    (match explicitDest doc none xs with
      | some d => .dest d
      | none => .none, c)
  | .name nm => named true nm.bytes
  | .string s => named false s.data.toList
  | _ => (.none, c)

/-- **`resolveDestC` is `resolveDest`**, for every cache. -/
theorem resolveDestC_eq (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (o : PdfObject) :
    (resolveDestC doc limits c o).1 = resolveDest doc limits o := by
  have hn : ∀ (isName : Bool) (s : List UInt8),
      (match namedValueC doc limits c isName s with
        | (some v, c) => ((namedTarget doc limits s v, c) : Target doc.pages.size × DestsCache doc limits)
        | (none, c) => (.unresolved s, c)).1 =
      (match namedValue doc limits isName s with
        | some v => namedTarget doc limits s v
        | none => .unresolved s) := by
    intro isName s
    have h := namedValueC_eq doc limits c isName s
    rcases hc : namedValueC doc limits c isName s with ⟨r, c'⟩
    rw [hc] at h
    simp only [] at h
    rw [← h]
    cases r <;> rfl
  unfold resolveDestC resolveDest
  cases res doc limits o with
  | name nm => exact hn true nm.bytes
  | string s => exact hn false s.data.toList
  | array xs => rfl
  | _ => rfl

/-- `resolveAction` through the name-tree cache `c` (`resolveActionC_eq`). -/
def resolveActionC (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (a : PdfObject) :
    Target doc.pages.size × DestsCache doc limits :=
  match res doc limits a with
  | .dict ad =>
    match getL doc limits ad "S" with
    | .name s =>
      if s = Name.ofString "GoTo" then resolveDestC doc limits c ((raw ad "D").getD .null)
      else if s = Name.ofString "URI" then
        match getL doc limits ad "URI" with
        | .string u => (if u.size ≤ maxUriBytes then .uri u.data.toList else .action s.bytes, c)
        | _ => (.action s.bytes, c)
      else (.action s.bytes, c)
    | _ => (.none, c)
  | _ => (.none, c)

/-- **`resolveActionC` is `resolveAction`**, for every cache. -/
theorem resolveActionC_eq (doc : Doc) (limits : Limits) (c : DestsCache doc limits)
    (a : PdfObject) : (resolveActionC doc limits c a).1 = resolveAction doc limits a := by
  unfold resolveActionC resolveAction
  cases res doc limits a with
  | dict ad =>
    simp only []
    cases getL doc limits ad "S" with
    | name s =>
      simp only []
      split
      · exact resolveDestC_eq doc limits c _
      · split
        · cases getL doc limits ad "URI" <;> rfl
        · rfl
    | _ => rfl
  | _ => rfl

/-- `targetOf` through the name-tree cache `c` (`targetOfC_eq`). -/
def targetOfC (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (nd : Dict) :
    Target doc.pages.size × DestsCache doc limits :=
  match raw nd "Dest" with
  | some d => resolveDestC doc limits c d
  | none =>
    match raw nd "A" with
    | some a => resolveActionC doc limits c a
    | none => (.none, c)

/-- **`targetOfC` is `targetOf`**, for every cache. -/
theorem targetOfC_eq (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (nd : Dict) :
    (targetOfC doc limits c nd).1 = targetOf doc limits nd := by
  unfold targetOfC targetOf
  cases raw nd "Dest" with
  | some d => exact resolveDestC_eq doc limits c d
  | none =>
    cases raw nd "A" with
    | some a => exact resolveActionC_eq doc limits c a
    | none => rfl

/-! ## Outline (rule N6) -/

/-- An outline item (§12.3.3), in a flat preorder list. -/
structure OutlineItem (n : Nat) where
  /-- Object number of the item dictionary. -/
  num : Nat
  /-- Generation of the item dictionary. -/
  gen : Nat
  /-- `/Title`, raw bytes (PDFDocEncoding or UTF-16; decoded in phase 6). -/
  title : List UInt8
  /-- Where the item leads. -/
  target : Target n
  /-- Nesting depth: 0 for top-level items. -/
  depth : Nat
  /-- `/Count`, if an integer (its sign says open or closed). -/
  count : Option Int
  deriving Repr

/-- The outline walk state. -/
structure OutlineState (n : Nat) (root : List Nat) where
  /-- Item references to visit with their depths, next first. -/
  stack : List (PdfObject × Nat)
  /-- Object numbers of visited items, newest first. -/
  visited : List Nat
  /-- An ordered set mirroring `visited ++ root` (the visited test in `O(log n)`; task 13.26:
  a list scan made a flat outline of n items quadratic). -/
  seen : VSet (visited ++ root)
  /-- Items, newest first. -/
  items : List (OutlineItem n)
  /-- Cut branches and malformed items (rule N6). -/
  warnings : Nat

/-- Pop the next fresh item reference: seen references and non-references are cut and
counted. -/
def popOutline (l : List Nat) (seen : VSet l) :
    List (PdfObject × Nat) → Nat → Option (Nat × Nat × Nat × List (PdfObject × Nat)) × Nat
  | [], w => (none, w)
  | (.ref n g, dp) :: rest, w =>
    if seen.has n then popOutline l seen rest (w + 1) else (some (n, g, dp, rest), w)
  | _ :: rest, w => popOutline l seen rest (w + 1)

/-- The item of a visited node with target `t`. -/
def outlineItemT (doc : Doc) (limits : Limits) (n g dp : Nat) (nd : Dict)
    (t : Target doc.pages.size) : OutlineItem doc.pages.size where
  num := n
  gen := g
  title := match getL doc limits nd "Title" with
    | .string s => s.data.toList
    | _ => []
  target := t
  depth := dp
  count := match getL doc limits nd "Count" with
    | .int c => some c
    | _ => none

/-- The item of a visited node. -/
def outlineItem (doc : Doc) (limits : Limits) (n g dp : Nat) (nd : Dict) :
    OutlineItem doc.pages.size :=
  outlineItemT doc limits n g dp nd (targetOf doc limits nd)

/-- What a visited item pushes: its `/First` (one deeper), then its `/Next`. -/
def outlineKids (nd : Dict) (dp : Nat) : List (PdfObject × Nat) :=
  ((raw nd "First").map (·, dp + 1)).toList ++ ((raw nd "Next").map (·, dp)).toList

/-- The outline loop (rule N6): `root` lists the outline root's object number (never an item). -/
def outlineLoop (doc : Doc) (limits : Limits) (root : List Nat) :
    Nat → OutlineState doc.pages.size root → OutlineState doc.pages.size root
  | 0, st => if st.stack.isEmpty then st else { st with warnings := st.warnings + 1 }
  | f + 1, st =>
    match popOutline _ st.seen st.stack st.warnings with
    | (none, w) => { st with stack := [], warnings := w }
    | (some (n, g, dp, rest), w) =>
      match fetchDict doc limits n g with
      | some nd =>
        outlineLoop doc limits root f
          { stack := outlineKids nd dp ++ rest, visited := n :: st.visited,
            seen := st.seen.insert n,
            items := outlineItem doc limits n g dp nd :: st.items, warnings := w }
      | none =>
        outlineLoop doc limits root f
          { stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
            items := st.items, warnings := w + 1 }

/-- `outlineLoop` with one name-tree node cache for the targets of all items (task 13.33:
`n` items naming string destinations of a flat tree of `n` entries were quadratic);
`outlineLoopC_eq`. -/
def outlineLoopC (doc : Doc) (limits : Limits) (root : List Nat) :
    Nat → OutlineState doc.pages.size root → DestsCache doc limits →
      OutlineState doc.pages.size root
  | 0, st, _ => if st.stack.isEmpty then st else { st with warnings := st.warnings + 1 }
  | f + 1, st, c =>
    match popOutline _ st.seen st.stack st.warnings with
    | (none, w) => { st with stack := [], warnings := w }
    | (some (n, g, dp, rest), w) =>
      match fetchDict doc limits n g with
      | some nd =>
        match targetOfC doc limits c nd with
        | (t, c) =>
          outlineLoopC doc limits root f
            { stack := outlineKids nd dp ++ rest, visited := n :: st.visited,
              seen := st.seen.insert n,
              items := outlineItemT doc limits n g dp nd t :: st.items, warnings := w } c
      | none =>
        outlineLoopC doc limits root f
          { stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
            items := st.items, warnings := w + 1 } c

/-- **`outlineLoopC` is `outlineLoop`**, for every cache. -/
theorem outlineLoopC_eq (doc : Doc) (limits : Limits) (root : List Nat) :
    ∀ (f : Nat) (st : OutlineState doc.pages.size root) (c : DestsCache doc limits),
      outlineLoopC doc limits root f st c = outlineLoop doc limits root f st
  | 0, st, c => by unfold outlineLoopC outlineLoop; rfl
  | f + 1, st, c => by
    unfold outlineLoopC outlineLoop
    rcases popOutline _ st.seen st.stack st.warnings with ⟨_ | ⟨n, g, dp, rest⟩, w⟩
    · rfl
    · simp only []
      cases fetchDict doc limits n g with
      | none => exact outlineLoopC_eq doc limits root f _ c
      | some nd =>
        simp only []
        have h := targetOfC_eq doc limits c nd
        rcases hc : targetOfC doc limits c nd with ⟨t, c'⟩
        rw [hc] at h
        simp only [] at h
        subst h
        exact outlineLoopC_eq doc limits root f _ c'

/-- The document outline. -/
structure Outline (n : Nat) where
  /-- Items in preorder (document order), with depths. -/
  items : List (OutlineItem n)
  /-- Cut cycles, repeated nodes and malformed items (rule N6). -/
  warnings : Nat
  /-- Object numbers of the visited items (for the theorems). -/
  visited : List Nat

/-- The outline of a run of the loop. -/
def Outline.ofState {n : Nat} {root : List Nat} (st : OutlineState n root) : Outline n :=
  ⟨st.items.reverse, st.warnings, st.visited⟩

/-- The object number of the outline root, if it is a reference (it is never an item). -/
def rootNums : PdfObject → List Nat
  | .ref n _ => [n]
  | _ => []

/-- Folding inserts into a set adds exactly the folded elements. -/
theorem foldl_insert_contains (l : List Nat) :
    ∀ (init : NumSet) (x : Nat),
      (l.foldl (fun (v : NumSet) y => v.insert y) init).contains x = true ↔
        init.contains x = true ∨ x ∈ l := by
  induction l with
  | nil => intro init x; simp
  | cons y t ih =>
    intro init x
    have h1 : (compare y x == Ordering.eq) = true ↔ y = x := by simp
    rw [List.foldl_cons, ih, Std.TreeSet.contains_insert, List.mem_cons, Bool.or_eq_true, h1]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h

/-- The seen-set of the empty visited list: just the root. -/
def rootSeen (root : List Nat) : VSet ([] ++ root) :=
  ⟨root.foldl (fun (v : NumSet) y => v.insert y) ∅, fun x => by
    rw [foldl_insert_contains]
    simp⟩

/-- `outline` on a document as given (without a fresh call window). -/
def outlineW (doc : Doc) (limits : Limits) : Outline doc.pages.size :=
  match raw doc.catalog "Outlines" with
  | none => ⟨[], 0, []⟩
  | some o =>
    match res doc limits o with
    | .dict od =>
      match raw od "First" with
      | some f =>
        Outline.ofState
          (outlineLoopC doc limits (rootNums o) doc.file.objectCount
            ⟨[(f, 0)], [], rootSeen (rootNums o), [], 0⟩ NameCache.empty)
      | none => ⟨[], 0, []⟩
    | .null => ⟨[], 0, []⟩
    | _ => ⟨[], 1, []⟩

/-- `outlineW` on the windowed document is `outlineW` on the document. -/
theorem outlineW_withWindow (doc : Doc) (limits : Limits) :
    outlineW doc.withWindow limits = outlineW doc limits := by
  cases doc
  simp only [Doc.withWindow]
  rw [ObjStmIdx.withWindow_eq]

/-- **The document outline** (rule N6); empty if there is none. The items' targets share one
name-tree node cache (`outlineLoopC`, equal to `outlineLoop` by `outlineLoopC_eq`). The call
runs on the document with a fresh call window (`Doc.withWindow`, task 13.53). -/
def outline (doc : Doc) (limits : Limits) : Outline doc.pages.size :=
  outlineW doc.withWindow limits

/-- `outline` is `outlineW` on the document itself. -/
theorem outline_eq_outlineW (doc : Doc) (limits : Limits) :
    outline doc limits = outlineW doc limits :=
  outlineW_withWindow doc limits

/-! ## Links (rule N7) -/

/-- A link annotation: its (normalized) rectangle and its target. -/
structure LinkAnnot (n : Nat) where
  /-- `/Rect`, normalized (§7.9.5). -/
  rect : Rect
  /-- Where it leads. -/
  target : Target n

/-- Whether an annotation dictionary is a `/Link` (§12.5.6.5). -/
def isLink (doc : Doc) (limits : Limits) (ad : Dict) : Bool :=
  match getL doc limits ad "Subtype" with
  | .name s => s = Name.ofString "Link"
  | _ => false

/-- The link annotation of one `/Annots` element, if it is a link with a valid rectangle. -/
def linkOf (doc : Doc) (limits : Limits) (a : PdfObject) : Option (LinkAnnot doc.pages.size) :=
  match res doc limits a with
  | .dict ad =>
    if isLink doc limits ad then
      (rectOf (getL doc limits ad "Rect")).map fun r => ⟨r, targetOf doc limits ad⟩
    else none
  | _ => none

/-- The link annotation of one `/Annots` element through the name-tree cache `c`
(`linkOfC_eq`). -/
def linkOfC (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (a : PdfObject) :
    Option (LinkAnnot doc.pages.size) × DestsCache doc limits :=
  match res doc limits a with
  | .dict ad =>
    if isLink doc limits ad then
      match rectOf (getL doc limits ad "Rect") with
      | some r =>
        let (t, c) := targetOfC doc limits c ad
        (some ⟨r, t⟩, c)
      | none => (none, c)
    else (none, c)
  | _ => (none, c)

/-- **`linkOfC` is `linkOf`**, for every cache. -/
theorem linkOfC_eq (doc : Doc) (limits : Limits) (c : DestsCache doc limits) (a : PdfObject) :
    (linkOfC doc limits c a).1 = linkOf doc limits a := by
  unfold linkOfC linkOf
  cases res doc limits a with
  | dict ad =>
    simp only []
    split
    · cases rectOf (getL doc limits ad "Rect") with
      | some r =>
        simp only [Option.map_some]
        have h := targetOfC_eq doc limits c ad
        rcases hc : targetOfC doc limits c ad with ⟨t, c'⟩
        rw [hc] at h
        simp only [] at h
        rw [h]
      | none => rfl
    · rfl
  | _ => rfl

/-- The links of `/Annots` elements, one name-tree cache for all of them (`linksAux_eq`). -/
def linksAux (doc : Doc) (limits : Limits) :
    List PdfObject → DestsCache doc limits → List (LinkAnnot doc.pages.size) →
      List (LinkAnnot doc.pages.size)
  | [], _, acc => acc.reverse
  | a :: rest, c, acc =>
    match linkOfC doc limits c a with
    | (some l, c) => linksAux doc limits rest c (l :: acc)
    | (none, c) => linksAux doc limits rest c acc

/-- **`linksAux` is `filterMap linkOf`**, for every cache. -/
theorem linksAux_eq (doc : Doc) (limits : Limits) :
    ∀ (xs : List PdfObject) (c : DestsCache doc limits) (acc : List (LinkAnnot doc.pages.size)),
      linksAux doc limits xs c acc = acc.reverse ++ xs.filterMap (linkOf doc limits)
  | [], _, acc => by simp [linksAux]
  | a :: rest, c, acc => by
    unfold linksAux
    have h := linkOfC_eq doc limits c a
    rcases hc : linkOfC doc limits c a with ⟨l, c'⟩
    rw [hc] at h
    simp only [] at h
    cases l with
    | some l =>
      simp only []
      rw [linksAux_eq doc limits rest c' (l :: acc), List.filterMap_cons, ← h]
      simp
    | none =>
      simp only []
      rw [linksAux_eq doc limits rest c' acc, List.filterMap_cons, ← h]

/-- `pageLinks` on a document as given (without a fresh call window). -/
def pageLinksW (doc : Doc) (limits : Limits) (i : Fin doc.pages.size) :
    List (LinkAnnot doc.pages.size) :=
  let p := doc.pages[i]
  match fetchDict doc limits p.num p.gen with
  | none => []
  | some pd =>
    match getL doc limits pd "Annots" with
    | .array xs => linksAux doc limits xs NameCache.empty []
    | _ => []

/-- `pageLinksW` on the windowed document is `pageLinksW` on the document. -/
theorem pageLinksW_withWindow (doc : Doc) (limits : Limits) (i : Fin doc.pages.size) :
    pageLinksW doc.withWindow limits i = pageLinksW doc limits i := by
  cases doc
  simp only [Doc.withWindow]
  rw [ObjStmIdx.withWindow_eq]

/-- **The links of page `i`** (rule N7), in `/Annots` order: `filterMap linkOf` of the
page's `/Annots` (`pageLinks_eq`), with one name-tree node cache for all its links (task 13.31:
`n` links to string-named destinations of a flat tree were quadratic). The call runs on the
document with a fresh call window (`Doc.withWindow`, task 13.53). -/
def pageLinks (doc : Doc) (limits : Limits) (i : Fin doc.pages.size) :
    List (LinkAnnot doc.pages.size) :=
  pageLinksW doc.withWindow limits i

/-- **`pageLinks` is the specification** (`linkOf` on each `/Annots` element). -/
theorem pageLinks_eq (doc : Doc) (limits : Limits) (i : Fin doc.pages.size) :
    pageLinks doc limits i =
      (match fetchDict doc limits doc.pages[i].num doc.pages[i].gen with
        | none => []
        | some pd =>
          match getL doc limits pd "Annots" with
          | .array xs => xs.filterMap (linkOf doc limits)
          | _ => []) := by
  unfold pageLinks
  rw [pageLinksW_withWindow]
  unfold pageLinksW
  simp only []
  cases fetchDict doc limits doc.pages[i].num doc.pages[i].gen with
  | none => rfl
  | some pd =>
    simp only []
    cases getL doc limits pd "Annots" with
    | array xs => exact (linksAux_eq doc limits xs NameCache.empty []).trans (by simp)
    | _ => rfl

/-- `filterMap` through a stateful step `f` (a name-tree cache threaded from element to
element), for the callers outside this module that read more than `linkOf` per element
(`Api.pageAnnotations`; task 13.33). Equal to `filterMap g` when every step's value is `g`'s
(`filterMapSt_eq`). -/
def filterMapSt {σ α β : Type} (f : σ → α → Option β × σ) : List α → σ → List β → List β
  | [], _, acc => acc.reverse
  | a :: rest, s, acc =>
    match f s a with
    | (some b, s) => filterMapSt f rest s (b :: acc)
    | (none, s) => filterMapSt f rest s acc

/-- **`filterMapSt f` is `filterMap g`** when `f` computes `g` in every state. -/
theorem filterMapSt_eq {σ α β : Type} (f : σ → α → Option β × σ) (g : α → Option β)
    (h : ∀ s a, (f s a).1 = g a) :
    ∀ (xs : List α) (s : σ) (acc : List β), filterMapSt f xs s acc = acc.reverse ++ xs.filterMap g
  | [], _, acc => by simp [filterMapSt]
  | a :: rest, s, acc => by
    unfold filterMapSt
    have ha := h s a
    rcases hc : f s a with ⟨b, s'⟩
    rw [hc] at ha
    simp only [] at ha
    cases b with
    | some b =>
      simp only []
      rw [filterMapSt_eq f g h rest s' (b :: acc), List.filterMap_cons, ← ha]
      simp
    | none =>
      simp only []
      rw [filterMapSt_eq f g h rest s' acc, List.filterMap_cons, ← ha]

/-! ## Page labels (rule N8) -/

/-- Numbering styles (§12.4.2, Table 161). -/
inductive LabelStyle where
  /-- `/D`: decimal. -/
  | decimal
  /-- `/R`: upper-case roman. -/
  | romanUpper
  /-- `/r`: lower-case roman. -/
  | romanLower
  /-- `/A`: upper-case letters. -/
  | lettersUpper
  /-- `/a`: lower-case letters. -/
  | lettersLower
  /-- No `/S`: prefix only. -/
  | none
  deriving DecidableEq, Repr

/-- A labelling range: from page index `start`, style, prefix, first value. -/
structure LabelRange where
  /-- First page index of the range. -/
  start : Nat
  /-- Numbering style. -/
  style : LabelStyle
  /-- `/P`, raw bytes. -/
  pfx : List UInt8
  /-- `/St`, at least 1. -/
  first : Nat
  deriving DecidableEq, Repr

/-- The largest value formatted as roman numerals or letters (rule N8). -/
def labelCap : Nat := 3999

/-- Decimal digits of `v` as ASCII bytes. -/
def digits (v : Nat) : List UInt8 := (Nat.toDigits 10 v).map (fun c => c.toNat.toUInt8)

/-- Roman numeral symbols in decreasing value. -/
def romanTable : List (Nat × String) :=
  [(1000, "M"), (900, "CM"), (500, "D"), (400, "CD"), (100, "C"), (90, "XC"), (50, "L"),
   (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]

/-- Greedy roman numeral of `n` over a symbol table. -/
def romanAux : List (Nat × String) → Nat → List UInt8
  | [], _ => []
  | (v, s) :: rest, n =>
    (List.replicate (n / v) s.toUTF8.toList).flatten ++ romanAux rest (n % v)

/-- Upper-case roman numeral for `1..3999`; decimal digits otherwise (rule N8). -/
def toRoman (n : Nat) : List UInt8 :=
  if 1 ≤ n ∧ n ≤ labelCap then romanAux romanTable n else digits n

/-- ASCII lower case. -/
def lower (bs : List UInt8) : List UInt8 :=
  bs.map fun b => if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- Upper-case letters (A..Z, AA..ZZ, AAA..) for `1..3999`; decimal digits otherwise. -/
def toLetters (n : Nat) : List UInt8 :=
  if 1 ≤ n ∧ n ≤ labelCap then List.replicate ((n - 1) / 26 + 1) (65 + (n - 1) % 26).toUInt8
  else digits n

/-- The numeric part of a label in a style. -/
def styled : LabelStyle → Nat → List UInt8
  | .decimal, v => digits v
  | .romanUpper, v => toRoman v
  | .romanLower, v => lower (toRoman v)
  | .lettersUpper, v => toLetters v
  | .lettersLower, v => lower (toLetters v)
  | .none, _ => []

/-- The label of page `i` in range `r` (with `r.start ≤ i`). -/
def formatLabel (r : LabelRange) (i : Nat) : List UInt8 :=
  r.pfx ++ styled r.style (r.first + (i - r.start))

/-- The style of a resolved `/S` value. -/
def styleOf : PdfObject → LabelStyle
  | .name s =>
    if s = Name.ofString "D" then .decimal
    else if s = Name.ofString "R" then .romanUpper
    else if s = Name.ofString "r" then .romanLower
    else if s = Name.ofString "A" then .lettersUpper
    else if s = Name.ofString "a" then .lettersLower
    else .none
  | _ => .none

/-- The range of one number-tree entry; `none` for a negative key or a non-dictionary. -/
def rangeOf (doc : Doc) (limits : Limits) (k : Int) (v : PdfObject) : Option LabelRange :=
  if k < 0 then none
  else
    match res doc limits v with
    | .dict ld =>
      some { start := k.toNat, style := styleOf (getL doc limits ld "S"),
             pfx := (match getL doc limits ld "P" with
               | .string s => s.data.toList
               | _ => []),
             first := (match getL doc limits ld "St" with
               | .int s => if 1 ≤ s then s.toNat else 1
               | _ => 1) }
    | _ => none

/-- The page-label table of a document (rule N8). -/
structure LabelTable where
  /-- The ranges in number-tree order. -/
  ranges : List LabelRange
  /-- Problems skipped (tree warnings and bad entries). -/
  warnings : Nat
  /-- Object numbers of the visited tree nodes (for the theorems). -/
  visited : List Nat

/-- The ranges of number-tree entries, and the count of bad entries. -/
def rangesOf (doc : Doc) (limits : Limits) : List (Int × PdfObject) → List LabelRange × Nat
  | [] => ([], 0)
  | (k, v) :: rest =>
    let r := rangesOf doc limits rest
    match rangeOf doc limits k v with
    | some x => (x :: r.1, r.2)
    | none => (r.1, r.2 + 1)

/-- `labelTable` on a document as given (without a fresh call window). -/
@[noinline] def labelTableW (doc : Doc) (limits : Limits) : LabelTable :=
  match raw doc.catalog "PageLabels" with
  | none => ⟨[], 0, []⟩
  | some root =>
    let st := treeWalk doc limits numberTree none root
    let r := rangesOf doc limits st.out.reverse
    ⟨r.1, st.warnings + r.2, st.visited⟩

/-- **The page-label table** (rule N8): the `/PageLabels` number tree, enumerated once, on the
document with a call window (`Doc.withWindow`, task 13.57; `labelTable_eq_W`). -/
def labelTable (doc : Doc) (limits : Limits) : LabelTable :=
  labelTableW doc.withWindow limits

/-- The call window changes nothing (task 13.57). -/
theorem labelTable_eq_W (doc : Doc) (limits : Limits) :
    labelTable doc limits = labelTableW doc limits := by
  unfold labelTable
  rw [Doc.withWindow_eq]

/-- One step of `rangeFor`: keep the range with the greatest start `≤ i`, the later one on
ties. -/
def rangeStep (i : Nat) (best : Option LabelRange) (r : LabelRange) : Option LabelRange :=
  if r.start ≤ i then
    match best with
    | some b => if b.start ≤ r.start then some r else best
    | none => some r
  else best

/-- The range for page `i`: the greatest start `≤ i`, the later one on ties. -/
def rangeFor (rs : List LabelRange) (i : Nat) : Option LabelRange :=
  rs.foldl (rangeStep i) none

/-- The label of page `i` from a table (decimal `i + 1` if no range applies). -/
def LabelTable.label (t : LabelTable) (i : Nat) : List UInt8 :=
  match rangeFor t.ranges i with
  | some r => formatLabel r i
  | none => digits (i + 1)

/-- **The label of page `i`** (rule N8). -/
def pageLabel (doc : Doc) (limits : Limits) (i : Nat) : List UInt8 :=
  (labelTable doc limits).label i

/-! ### The page-label index (task 13.33)

`rangeFor` scans every range, so labelling all `n` pages of a document with `r` ranges cost
`n · r`. `LabelIdx.of t n` computes the range of every page `< n` in `O(n + r)`: a bucket
array holds the last range starting at each page (`startsArr`), and one sweep carries the
range forward (`rangeFor_zero`, `rangeFor_succ`). `LabelIdx.label_eq`: its labels are
`LabelTable.label`. -/

/-- One step of `lastAt`. -/
def lastStep (s : Nat) (acc : Option LabelRange) (r : LabelRange) : Option LabelRange :=
  if r.start = s then some r else acc

/-- The last range of `rs` that starts at page `s`. -/
def lastAt (rs : List LabelRange) (s : Nat) : Option LabelRange :=
  rs.foldl (lastStep s) none

/-- At page 0 only the ranges starting at 0 apply. -/
private theorem fold_rangeStep_zero :
    ∀ (rs : List LabelRange) (b : Option LabelRange), (∀ x, b = some x → x.start = 0) →
      rs.foldl (rangeStep 0) b = rs.foldl (lastStep 0) b
  | [], _, _ => rfl
  | r :: rest, b, hb => by
    simp only [List.foldl_cons]
    by_cases h0 : r.start = 0
    · have h1 : rangeStep 0 b r = some r := by
        unfold rangeStep
        cases b with
        | none => simp [h0]
        | some x => simp [h0, hb x rfl]
      have h2 : lastStep 0 b r = some r := by simp [lastStep, h0]
      rw [h1, h2]
      exact fold_rangeStep_zero rest _ (by intro x hx; cases hx; exact h0)
    · have h1 : rangeStep 0 b r = b := by
        unfold rangeStep
        simp [show ¬ r.start ≤ 0 by omega]
      have h2 : lastStep 0 b r = b := by simp [lastStep, h0]
      rw [h1, h2]
      exact fold_rangeStep_zero rest b hb

/-- A step for page `i` keeps a best range starting at or before `i`. -/
private theorem rangeStep_le (i : Nat) (b : Option LabelRange) (r : LabelRange)
    (hb : ∀ x, b = some x → x.start ≤ i) : ∀ x, rangeStep i b r = some x → x.start ≤ i := by
  intro x hx
  unfold rangeStep at hx
  by_cases h : r.start ≤ i
  · simp only [h, ↓reduceIte] at hx
    cases b with
    | none => cases hx; exact h
    | some y =>
      simp only [] at hx
      split at hx
      · cases hx; exact h
      · exact hb x hx
  · simp only [h, ↓reduceIte] at hx
    exact hb x hx

/-- Page `i + 1` takes the last range starting at `i + 1`, else the range of page `i`
(generalised over the folds' starting values). -/
private theorem fold_rangeStep_succ (i : Nat) :
    ∀ (rs : List LabelRange) (b t : Option LabelRange),
      (∀ x, b = some x → x.start ≤ i) → (∀ x, t = some x → x.start = i + 1) →
      rs.foldl (rangeStep (i + 1)) (t.or b) =
        (rs.foldl (lastStep (i + 1)) t).or (rs.foldl (rangeStep i) b)
  | [], _, _, _, _ => rfl
  | r :: rest, b, t, hb, ht => by
    simp only [List.foldl_cons]
    by_cases h1 : r.start = i + 1
    · have e1 : rangeStep (i + 1) (t.or b) r = (some r).or b := by
        rw [Option.some_or]
        unfold rangeStep
        simp only [show r.start ≤ i + 1 by omega, ↓reduceIte]
        cases t with
        | some x => simp [ht x rfl, h1]
        | none =>
          rw [Option.none_or]
          cases b with
          | none => rfl
          | some y =>
            have := hb y rfl
            simp only [show y.start ≤ r.start by omega, ↓reduceIte]
      have e2 : lastStep (i + 1) t r = some r := by simp [lastStep, h1]
      have e3 : rangeStep i b r = b := by
        unfold rangeStep
        simp [show ¬ r.start ≤ i by omega]
      rw [e1, e2, e3]
      exact fold_rangeStep_succ i rest b (some r) hb (by intro x hx; cases hx; exact h1)
    · have e2 : lastStep (i + 1) t r = t := by simp [lastStep, h1]
      have e1 : rangeStep (i + 1) (t.or b) r = t.or (rangeStep i b r) := by
        by_cases h2 : r.start ≤ i
        · cases t with
          | some x =>
            have := ht x rfl
            rw [Option.some_or, Option.some_or]
            unfold rangeStep
            simp only [show r.start ≤ i + 1 by omega, ↓reduceIte,
              show ¬ x.start ≤ r.start by omega]
          | none =>
            rw [Option.none_or, Option.none_or]
            unfold rangeStep
            simp only [show r.start ≤ i + 1 by omega, h2, ↓reduceIte]
        · have e4 : rangeStep i b r = b := by
            unfold rangeStep
            simp [h2]
          rw [e4]
          unfold rangeStep
          simp [show ¬ r.start ≤ i + 1 by omega]
      rw [e1, e2]
      exact fold_rangeStep_succ i rest (rangeStep i b r) t (rangeStep_le i b r hb) ht

/-- **The range of page 0** is the last range starting at 0. -/
theorem rangeFor_zero (rs : List LabelRange) : rangeFor rs 0 = lastAt rs 0 :=
  fold_rangeStep_zero rs none (by simp)

/-- **The range of page `i + 1`** is the last range starting at `i + 1`, else the range of
page `i`. -/
theorem rangeFor_succ (rs : List LabelRange) (i : Nat) :
    rangeFor rs (i + 1) = (lastAt rs (i + 1)).or (rangeFor rs i) :=
  fold_rangeStep_succ i rs none none (by simp) (by simp)

/-- The bucket array of `n` pages: entry `s` is the last range starting at page `s`. -/
def startsArr (rs : List LabelRange) (n : Nat) : Array (Option LabelRange) :=
  rs.foldl (fun a r => a.setIfInBounds r.start (some r)) (Array.replicate n none)

/-- Folding `setIfInBounds` over ranges stores the last range of each start. -/
private theorem fold_set_get (s : Nat) :
    ∀ (rs : List LabelRange) (a : Array (Option LabelRange)),
      (rs.foldl (fun a r => a.setIfInBounds r.start (some r)) a)[s]? =
        a[s]?.map (fun o => rs.foldl (lastStep s) o)
  | [], a => by
    simp only [List.foldl_nil]
    cases a[s]? <;> rfl
  | r :: rest, a => by
    simp only [List.foldl_cons]
    rw [fold_set_get s rest, Array.getElem?_setIfInBounds]
    by_cases h : r.start = s
    · subst h
      by_cases hs : r.start < a.size
      · simp only [↓reduceIte, hs, Option.map_some, lastStep]
        rw [Array.getElem?_eq_getElem hs]
        simp
      · simp only [↓reduceIte, hs, Option.map_none]
        rw [Array.getElem?_eq_none (by omega)]
        rfl
    · simp only [h, ↓reduceIte]
      cases a[s]? with
      | none => rfl
      | some o => simp [lastStep, h]

/-- **Entry `s < n` of the bucket array** is the last range starting at `s`. -/
theorem startsArr_get (rs : List LabelRange) (n s : Nat) (hs : s < n) :
    (startsArr rs n)[s]? = some (lastAt rs s) := by
  unfold startsArr
  rw [fold_set_get, Array.getElem?_replicate]
  simp [hs, lastAt]

/-- The sweep: entry `i` is the bucket entry of `i`, else the previous page's range. -/
def sweep (bk : Array (Option LabelRange)) :
    Nat → Option LabelRange → Array (Option LabelRange) → Array (Option LabelRange)
  | 0, _, acc => acc
  | k + 1, prev, acc =>
    let cur := (bk[acc.size]?.join).or prev
    sweep bk k cur (acc.push cur)

/-- **The sweep computes `rangeFor`** for every page below `n`. -/
theorem sweep_spec (rs : List LabelRange) (n : Nat) :
    ∀ (k : Nat) (prev : Option LabelRange) (acc : Array (Option LabelRange)),
      acc.size + k ≤ n → (∀ j (h : j < acc.size), acc[j] = rangeFor rs j) →
      prev = (if acc.size = 0 then none else rangeFor rs (acc.size - 1)) →
      (sweep (startsArr rs n) k prev acc).size = acc.size + k ∧
      ∀ j (h : j < (sweep (startsArr rs n) k prev acc).size),
        (sweep (startsArr rs n) k prev acc)[j] = rangeFor rs j
  | 0, _, acc, _, hacc, _ => ⟨rfl, hacc⟩
  | k + 1, prev, acc, hk, hacc, hprev => by
    have hcur : (((startsArr rs n)[acc.size]?).join).or prev = rangeFor rs acc.size := by
      rw [startsArr_get rs n acc.size (by omega), Option.join_some, hprev]
      cases hsz : acc.size with
      | zero => simp [rangeFor_zero]
      | succ m => simp [rangeFor_succ]
    have ih := sweep_spec rs n k (rangeFor rs acc.size) (acc.push (rangeFor rs acc.size))
      (by rw [Array.size_push]; omega)
      (by
        intro j hj
        rw [Array.getElem_push]
        split
        · exact hacc j (by assumption)
        · rw [Array.size_push] at hj
          have : j = acc.size := by omega
          subst this
          rfl)
      (by simp)
    have heq : sweep (startsArr rs n) (k + 1) prev acc =
        sweep (startsArr rs n) k (rangeFor rs acc.size) (acc.push (rangeFor rs acc.size)) := by
      rw [← hcur]
      rfl
    rw [heq]
    rw [Array.size_push] at ih
    exact ⟨by rw [ih.1]; omega, ih.2⟩

/-- The page-label index of a document of `n` pages: the table and the range of every page
below `n`. -/
structure LabelIdx where
  /-- The label table. -/
  table : LabelTable
  /-- The range of each page `i < n`: `rangeFor table.ranges i`. -/
  cur : Array (Option LabelRange)
  /-- The stored ranges are those of `rangeFor`. -/
  hcur : ∀ j (h : j < cur.size), cur[j] = rangeFor table.ranges j

/-- The index of table `t` for `n` pages (`O(n + r)` for `r` ranges). -/
def LabelIdx.of (t : LabelTable) (n : Nat) : LabelIdx :=
  ⟨t, sweep (startsArr t.ranges n) n none #[],
    (sweep_spec t.ranges n n none #[] (by simp) (by simp) (by simp)).2⟩

/-- The label of page `i` through the index (pages beyond the index: `rangeFor`). -/
def LabelIdx.label (ix : LabelIdx) (i : Nat) : List UInt8 :=
  match (if h : i < ix.cur.size then ix.cur[i] else rangeFor ix.table.ranges i) with
  | some r => formatLabel r i
  | none => digits (i + 1)

/-- **The index gives the table's labels.** -/
theorem LabelIdx.label_eq (ix : LabelIdx) (i : Nat) : ix.label i = ix.table.label i := by
  unfold LabelIdx.label LabelTable.label
  have : (if h : i < ix.cur.size then ix.cur[i] else rangeFor ix.table.ranges i) =
      rangeFor ix.table.ranges i := by
    split
    · exact ix.hcur i (by assumption)
    · rfl
  rw [this]

/-- The labels of all pages, with one tree enumeration and the label index (`O(n + r)` for
`n` pages and `r` ranges; `pageLabels_eq`). -/
def pageLabels (doc : Doc) (limits : Limits) : List (List UInt8) :=
  let ix := LabelIdx.of (labelTable doc limits) doc.pages.size
  (List.range doc.pages.size).map ix.label

/-- **`pageLabels` is the label of every page** (`LabelTable.label`). -/
theorem pageLabels_eq (doc : Doc) (limits : Limits) :
    pageLabels doc limits = (List.range doc.pages.size).map (labelTable doc limits).label := by
  unfold pageLabels
  simp only []
  apply List.map_congr_left
  intro i _
  exact LabelIdx.label_eq _ i

/-! ## Theorems -/

/-- A reference popped by `popFresh` was not visited. -/
theorem popFresh_fresh {visited : List Nat} :
    ∀ {s : List PdfObject} {w w' n g : Nat} {rest : List PdfObject},
      popFresh visited s w = (some (n, g, rest), w') → n ∉ visited
  | [], _, _, _, _, _, h => by simp [popFresh] at h
  | .ref m k :: s, w, w', n, g, rest, h => by
    unfold popFresh at h
    split at h
    · exact popFresh_fresh h
    · next hm => cases h; exact hm
  | .null :: s, _, _, _, _, _, h | .bool _ :: s, _, _, _, _, _, h
  | .int _ :: s, _, _, _, _, _, h | .real _ :: s, _, _, _, _, _, h
  | .string _ :: s, _, _, _, _, _, h | .name _ :: s, _, _, _, _, _, h
  | .array _ :: s, _, _, _, _, _, h | .dict _ :: s, _, _, _, _, _, h => by
    unfold popFresh at h; exact popFresh_fresh h

/-- Visiting a node does not change the visited list. -/
theorem visitTree_visited {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (want : Option K) (nd : Dict) (st : TreeState K) :
    (visitTree doc limits spec want nd st).visited = st.visited := rfl

/-- **Tree loop invariant**: the visited list stays duplicate-free and grows by at most one
node per unit of fuel. -/
theorem treeLoop_inv {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (want : Option K) :
    ∀ (f : Nat) (st : TreeState K), st.visited.Nodup →
      (treeLoop doc limits spec want f st).visited.Nodup ∧
      (treeLoop doc limits spec want f st).visited.length ≤ st.visited.length + f
  | 0, st, h => by
    unfold treeLoop
    split <;> exact ⟨h, by simp⟩
  | f + 1, st, h => by
    unfold treeLoop
    split
    · exact ⟨h, by omega⟩
    · split
      · exact ⟨h, by simp⟩
      · next n g rest w hp =>
        rw [popFreshV_eq] at hp
        have hf := popFresh_fresh hp
        have hnd : (n :: st.visited).Nodup := List.nodup_cons.2 ⟨hf, h⟩
        split
        · next nd _ =>
          have := treeLoop_inv doc limits spec want f
            (visitTree doc limits spec want nd
              { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                        warnings := w }) hnd
          simp only [visitTree_visited, List.length_cons] at this
          exact ⟨this.1, by omega⟩
        · have := treeLoop_inv doc limits spec want f
            { st with stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
                      warnings := w + 1 } hnd
          simp only [List.length_cons] at this
          exact ⟨this.1, by omega⟩

/-- The tree loop from an empty visited list. -/
theorem treeLoop_nil {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (want : Option K) (f : Nat) (st : TreeState K) (h : st.visited = []) :
    (treeLoop doc limits spec want f st).visited.Nodup ∧
    (treeLoop doc limits spec want f st).visited.length ≤ f := by
  have := treeLoop_inv doc limits spec want f st (h ▸ List.nodup_nil)
  rw [h] at this
  simpa using this

/-- **Tree work bound** (Plan.md §5.2): a tree walk visits at most `objectCount` nodes. -/
theorem treeWalk_visited_le {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (want : Option K) (root : PdfObject) :
    (treeWalk doc limits spec want root).visited.length ≤ doc.file.objectCount := by
  unfold treeWalk
  split
  · exact (treeLoop_nil doc limits spec want _ _ rfl).2
  · exact (treeLoop_nil doc limits spec want _ _ rfl).2
  · simp [TreeState.empty]
  · simp [TreeState.empty]

/-- **No node visited twice** in a tree walk. -/
theorem treeWalk_nodup {K : Type} (doc : Doc) (limits : Limits) (spec : TreeSpec K)
    (want : Option K) (root : PdfObject) :
    (treeWalk doc limits spec want root).visited.Nodup := by
  unfold treeWalk
  split
  · exact (treeLoop_nil doc limits spec want _ _ rfl).1
  · exact (treeLoop_nil doc limits spec want _ _ rfl).1
  · exact List.nodup_nil
  · exact List.nodup_nil

/-- A named-destination lookup in the name tree visits at most `objectCount` nodes. -/
theorem destsTree_visited_le (doc : Doc) (limits : Limits) (s : List UInt8) :
    (treeWalk doc limits nameTree (some s) (destsRoot doc limits)).visited.length ≤
      doc.file.objectCount :=
  treeWalk_visited_le doc limits nameTree (some s) _

/-- A reference popped by `popOutline` was not seen. -/
theorem popOutline_fresh {l : List Nat} {seen : VSet l} :
    ∀ {s : List (PdfObject × Nat)} {w w' n g dp : Nat} {rest : List (PdfObject × Nat)},
      popOutline l seen s w = (some (n, g, dp, rest), w') → n ∉ l
  | [], _, _, _, _, _, _, h => by simp [popOutline] at h
  | (.ref m k, d) :: s, w, w', n, g, dp, rest, h => by
    unfold popOutline at h
    split at h
    · exact popOutline_fresh h
    · next hm =>
      cases h
      exact fun hmem => hm ((seen.has_iff _).2 hmem)
  | (.null, _) :: s, _, _, _, _, _, _, h | (.bool _, _) :: s, _, _, _, _, _, _, h
  | (.int _, _) :: s, _, _, _, _, _, _, h | (.real _, _) :: s, _, _, _, _, _, _, h
  | (.string _, _) :: s, _, _, _, _, _, _, h | (.name _, _) :: s, _, _, _, _, _, _, h
  | (.array _, _) :: s, _, _, _, _, _, _, h | (.dict _, _) :: s, _, _, _, _, _, _, h => by
    unfold popOutline at h; exact popOutline_fresh h

/-- **Outline loop invariant**: visited items are duplicate-free and disjoint from the root,
at most one item is visited per unit of fuel, and there are no more items than visited
nodes. -/
theorem outlineLoop_inv (doc : Doc) (limits : Limits) (root : List Nat) :
    ∀ (f : Nat) (st : OutlineState doc.pages.size root),
      st.visited.Nodup → st.items.length ≤ st.visited.length →
      (outlineLoop doc limits root f st).visited.Nodup ∧
      (outlineLoop doc limits root f st).visited.length ≤ st.visited.length + f ∧
      (outlineLoop doc limits root f st).items.length ≤
        (outlineLoop doc limits root f st).visited.length
  | 0, st, h, hi => by
    unfold outlineLoop
    split <;> exact ⟨h, by simp, hi⟩
  | f + 1, st, h, hi => by
    unfold outlineLoop
    split
    · exact ⟨h, by simp, hi⟩
    · next n g dp rest w hp =>
      have hf : n ∉ st.visited := fun hm =>
        popOutline_fresh hp (List.mem_append_left _ hm)
      have hnd : (n :: st.visited).Nodup := List.nodup_cons.2 ⟨hf, h⟩
      split
      · next nd _ =>
        have := outlineLoop_inv doc limits root f
          { stack := outlineKids nd dp ++ rest, visited := n :: st.visited,
            seen := st.seen.insert n,
            items := outlineItem doc limits n g dp nd :: st.items, warnings := w } hnd
          (by simp only [List.length_cons]; omega)
        simp only [List.length_cons] at this
        exact ⟨this.1, by omega, this.2.2⟩
      · have := outlineLoop_inv doc limits root f
          { stack := rest, visited := n :: st.visited, seen := st.seen.insert n,
            items := st.items, warnings := w + 1 } hnd
          (by simp only [List.length_cons]; omega)
        simp only [List.length_cons] at this
        exact ⟨this.1, by omega, this.2.2⟩

/-- The outline of a loop run from one root item. -/
theorem outline_ofState_inv (doc : Doc) (limits : Limits) (root : List Nat) (f : PdfObject) :
    let o := Outline.ofState
      (outlineLoop doc limits root doc.file.objectCount ⟨[(f, 0)], [], rootSeen root, [], 0⟩)
    o.visited.Nodup ∧ o.visited.length ≤ doc.file.objectCount ∧
    o.items.length ≤ o.visited.length := by
  have := outlineLoop_inv doc limits root doc.file.objectCount
    ⟨[(f, 0)], [], rootSeen root, [], 0⟩ List.nodup_nil (by simp)
  simp only [Outline.ofState, List.length_reverse, List.length_nil, Nat.zero_add] at this ⊢
  exact this

/-- The outline's visited items are duplicate-free, at most `objectCount`, and bound the items. -/
theorem outline_inv (doc : Doc) (limits : Limits) :
    (outline doc limits).visited.Nodup ∧
    (outline doc limits).visited.length ≤ doc.file.objectCount ∧
    (outline doc limits).items.length ≤ (outline doc limits).visited.length := by
  rw [outline_eq_outlineW]
  unfold outlineW
  split
  · simp
  · split
    · split
      · rw [outlineLoopC_eq]
        exact outline_ofState_inv doc limits _ _
      · simp
    · simp
    · simp

/-- An outline item carries the target of its node (`targetOf` of the dictionary its
reference fetches). -/
def ItemOk (doc : Doc) (limits : Limits) (it : OutlineItem doc.pages.size) : Prop :=
  ∀ nd, fetchDict doc limits it.num it.gen = some nd → it.target = targetOf doc limits nd

/-- The outline loop only adds items that carry the target of their node. -/
theorem outlineLoop_target (doc : Doc) (limits : Limits) (root : List Nat) :
    ∀ (f : Nat) (st : OutlineState doc.pages.size root),
      (∀ it ∈ st.items, ItemOk doc limits it) →
      ∀ it ∈ (outlineLoop doc limits root f st).items, ItemOk doc limits it
  | 0, st, h => by
    unfold outlineLoop
    split
    · exact h
    · exact h
  | f + 1, st, h => by
    unfold outlineLoop
    split
    · exact h
    · next n g dp rest w hp =>
      split
      · next nd hnd =>
        apply outlineLoop_target doc limits root f
        intro it hit
        rcases List.mem_cons.1 hit with he | hm
        · subst he
          intro nd' h'
          have : fetchDict doc limits n g = some nd' := h'
          rw [hnd] at this
          cases this
          rfl
        · exact h it hm
      · exact outlineLoop_target doc limits root f _ h

/-- **Every outline item carries the target of its node** (what `Api.outline` reads). -/
theorem outline_target (doc : Doc) (limits : Limits) :
    ∀ it ∈ (outline doc limits).items, ItemOk doc limits it := by
  rw [outline_eq_outlineW]
  unfold outlineW
  split
  · simp
  · split
    · split
      · rw [outlineLoopC_eq]
        intro it hit
        simp only [Outline.ofState, List.mem_reverse] at hit
        exact outlineLoop_target doc limits _ _ _ (by simp) it hit
      · simp
    · simp
    · simp

/-- **Outline work bound**: at most `objectCount` items are visited. -/
theorem outline_visited_le (doc : Doc) (limits : Limits) :
    (outline doc limits).visited.length ≤ doc.file.objectCount :=
  (outline_inv doc limits).2.1

/-- **No outline item visited twice** (cycles are cut). -/
theorem outline_nodup (doc : Doc) (limits : Limits) : (outline doc limits).visited.Nodup :=
  (outline_inv doc limits).1

/-- Every outline item comes from a distinct visit. -/
theorem outline_items_le_visited (doc : Doc) (limits : Limits) :
    (outline doc limits).items.length ≤ (outline doc limits).visited.length :=
  (outline_inv doc limits).2.2

/-- **Outline size bound**: at most `objectCount` items. -/
theorem outline_items_le (doc : Doc) (limits : Limits) :
    (outline doc limits).items.length ≤ doc.file.objectCount :=
  Nat.le_trans (outline_items_le_visited doc limits) (outline_visited_le doc limits)

/-- **Page-label work bound**: the label tree walk visits at most `objectCount` nodes. -/
theorem labelTable_visited_le (doc : Doc) (limits : Limits) :
    (labelTable doc limits).visited.length ≤ doc.file.objectCount := by
  rw [labelTable_eq_W]
  unfold labelTableW
  split
  · simp
  · exact treeWalk_visited_le doc limits numberTree none _

/-- No page-label tree node is visited twice. -/
theorem labelTable_nodup (doc : Doc) (limits : Limits) : (labelTable doc limits).visited.Nodup := by
  rw [labelTable_eq_W]
  unfold labelTableW
  split
  · exact List.nodup_nil
  · exact treeWalk_nodup doc limits numberTree none _

/-! ## Tests -/

section Tests

/-- Test helper: a PDF whose objects `1 …` are the given bodies, with a correct xref table and
`/Root 1 0 R`. -/
private def mkPdf (objs : List String) : ByteArray := Id.run do
  let mut body := "%PDF-1.4\n"
  let mut offs : List Nat := []
  let mut i := 1
  for o in objs do
    offs := offs ++ [body.utf8ByteSize]
    body := body ++ s!"{i} 0 obj\n{o}\nendobj\n"
    i := i + 1
  let row (o : Nat) : String :=
    let s := toString o
    String.ofList (List.replicate (10 - s.length) '0') ++ s ++ " 00000 n \n"
  let x := body.utf8ByteSize
  let rows := String.join (offs.map row)
  (body ++ s!"xref\n0 {objs.length + 1}\n0000000000 65535 f \n" ++ rows ++
    s!"trailer\n<< /Size {objs.length + 1} /Root 1 0 R >>\nstartxref\n{x}\n%%EOF\n").toUTF8

/-- Test helper: run a check on the opened document. -/
private def withDoc (b : ByteArray) (p : Doc → Bool) : Bool :=
  match openDoc Limits.default b with
  | .ok doc => p doc
  | .error _ => false

/-- Test helper: bytes of a string. -/
private def B (s : String) : List UInt8 := s.toUTF8.toList

/-- Test helper: a target as (page index, name, fit). -/
private def tp {n : Nat} : Target n → Option Nat × Option (List UInt8) × Option Fit
  | .dest d => (d.page.map Fin.val, d.name, some d.fit)
  | .unresolved s => (none, some s, none)
  | _ => (none, none, none)

/-- Test helper: the outline as (title, depth, page). -/
private def ol (doc : Doc) : List (List UInt8 × Nat × Option Nat) :=
  (outline doc Limits.default).items.map fun it => (it.title, it.depth, (tp it.target).1)

/-- Test helper: decimal. -/
private def Dc (i : Int) : Option Decimal := some ⟨i, 0⟩

/-- Four pages, a nested outline, `/Dests`, a two-level name tree, page labels, links. -/
private def navPdf : ByteArray := mkPdf [
  "<< /Type /Catalog /Pages 2 0 R /Outlines 7 0 R /Dests 11 0 R /Names << /Dests 12 0 R >> " ++
    "/PageLabels << /Nums [0 << /S /r >> 2 << /S /D /St 1 /P (A-) >>] >> >>",
  "<< /Type /Pages /Kids [3 0 R 4 0 R 5 0 R 6 0 R] /Count 4 /MediaBox [0 0 612 792] >>",
  "<< /Type /Page /Parent 2 0 R /Annots [16 0 R 17 0 R 18 0 R] >>",
  "<< /Type /Page /Parent 2 0 R >>",
  "<< /Type /Page /Parent 2 0 R >>",
  "<< /Type /Page /Parent 2 0 R >>",
  "<< /Type /Outlines /First 8 0 R /Last 9 0 R /Count 3 >>",
  "<< /Title (Chapter 1) /Parent 7 0 R /Next 9 0 R /First 10 0 R /Last 10 0 R " ++
    "/Dest [3 0 R /XYZ 0 792 null] /Count 1 >>",
  "<< /Title (Chapter 2) /Parent 7 0 R /Prev 8 0 R /Dest /intro >>",
  "<< /Title (Section 1.1) /Parent 8 0 R /A << /S /GoTo /D (zeta) >> >>",
  "<< /intro [5 0 R /Fit] /second << /D [4 0 R /XYZ 10 20 0] >> >>",
  "<< /Kids [13 0 R 14 0 R] >>",
  "<< /Limits [(alpha) (beta)] /Names [(alpha) [3 0 R /Fit] (beta) 15 0 R] >>",
  "<< /Limits [(gamma) (zeta)] /Names [(gamma) [5 0 R /FitR 1 2 3 4] (zeta) [6 0 R /FitV 5]] >>",
  "<< /D [4 0 R /FitB] >>",
  "<< /Type /Annot /Subtype /Link /Rect [100 30 10 10] /A << /S /GoTo /D [4 0 R /Fit] >> >>",
  "<< /Type /Annot /Subtype /Link /Rect [0 0 5 5] /A << /S /URI /URI (http://x) >> >>",
  "<< /Type /Annot /Subtype /Text /Rect [0 0 5 5] >>"]

-- Nested outline, preorder with depths; targets via explicit, name-tree and `/Dests` names.
#guard withDoc navPdf fun doc =>
  ol doc == [(B "Chapter 1", 0, some 0), (B "Section 1.1", 1, some 3), (B "Chapter 2", 0, some 2)]
  && (outline doc Limits.default).warnings == 0
  && ((outline doc Limits.default).items.map (fun it => (tp it.target).2.2)) ==
    [some (.xyz (Dc 0) (Dc 792) none), some (.fitV (Dc 5)), some .fit]
  && ((outline doc Limits.default).items.map OutlineItem.count) == [some 1, none, none]

-- Named destinations: `/Dests` dictionary (array value, `/D` dictionary value).
#guard withDoc navPdf fun doc =>
  tp (resolveDest doc Limits.default (.name (Name.ofString "intro"))) ==
    (some 2, some (B "intro"), some .fit) &&
  tp (resolveDest doc Limits.default (.name (Name.ofString "second"))) ==
    (some 1, some (B "second"), some (.xyz (Dc 10) (Dc 20) (Dc 0)))

-- Name tree, two levels with `/Limits`: lookups (array, `/D` dictionary), missing name.
#guard withDoc navPdf fun doc =>
  tp (resolveDest doc Limits.default (.string (B "alpha").toByteArray)) == (some 0, some (B "alpha"), some .fit) &&
  tp (resolveDest doc Limits.default (.string (B "beta").toByteArray)) == (some 1, some (B "beta"), some .fitB) &&
  tp (resolveDest doc Limits.default (.string (B "zeta").toByteArray)) ==
    (some 3, some (B "zeta"), some (.fitV (Dc 5))) &&
  resolveDest doc Limits.default (.string (B "nope").toByteArray) == .unresolved (B "nope") &&
  -- a name is found in the tree when `/Dests` lacks it
  (tp (resolveDest doc Limits.default (.name (Name.ofString "alpha")))).1 == some 0

-- `/Limits` pruning: looking up `alpha` stops after the first leaf; `zeta` fetches the first
-- leaf (to read its `/Limits`) but collects nothing from it; `delta` lies between the leaves.
#guard withDoc navPdf fun doc =>
  (treeWalk doc Limits.default nameTree (some (B "alpha")) (destsRoot doc Limits.default)).visited
    == [13, 12] &&
  (treeWalk doc Limits.default nameTree (some (B "zeta")) (destsRoot doc Limits.default)).out.length
    == 1 &&
  treeLookup doc Limits.default nameTree (destsRoot doc Limits.default) (B "delta") == none &&
  (treeEntries doc Limits.default nameTree (destsRoot doc Limits.default)).map Prod.fst ==
    [B "alpha", B "beta", B "gamma", B "zeta"] &&
  tp (resolveDest doc Limits.default (.string (B "gamma").toByteArray)) ==
    (some 2, some (B "gamma"), some (.fitR (Dc 1) (Dc 2) (Dc 3) (Dc 4)))

-- Page labels: `/S /r`, then `/S /D /St 1 /P (A-)`.
#guard withDoc navPdf fun doc =>
  pageLabels doc Limits.default == [B "i", B "ii", B "A-1", B "A-2"] &&
  pageLabel doc Limits.default 2 == B "A-1" &&
  (labelTable doc Limits.default).warnings == 0

-- URI actions keep their string; a missing or over-long string leaves a bare action.
#guard withDoc navPdf fun doc => resolveAction doc Limits.default
    (.dict [(Name.ofString "S", .name (Name.ofString "URI")), (Name.ofString "URI", .string (B "a(b)").toByteArray)]) ==
  .uri (B "a(b)")
#guard withDoc navPdf fun doc => resolveAction doc Limits.default
    (.dict [(Name.ofString "S", .name (Name.ofString "URI"))]) == .action (B "URI")
#guard withDoc navPdf fun doc => resolveAction doc Limits.default
    (.dict [(Name.ofString "S", .name (Name.ofString "URI")),
            (Name.ofString "URI", .string (List.replicate (maxUriBytes + 1) 0x61).toByteArray)]) == .action (B "URI")
#guard withDoc navPdf fun doc => resolveAction doc Limits.default
    (.dict [(Name.ofString "S", .name (Name.ofString "URI")),
            (Name.ofString "URI", .string (List.replicate maxUriBytes 0x61).toByteArray)]) ==
  .uri (List.replicate maxUriBytes 0x61)

-- Links on page 0: a GoTo link (rect normalized), a URI link kept as an action; the text
-- annotation is skipped. Page 1 has none.
#guard withDoc navPdf fun doc =>
  if h : 1 < doc.pages.size then
    (pageLinks doc Limits.default ⟨0, by omega⟩).map (fun l => (tp l.target, l.target)) ==
      [((some 1, none, some .fit), (resolveAction doc Limits.default
          (.dict [(Name.ofString "S", .name (Name.ofString "GoTo")),
                  (Name.ofString "D", .array [.ref 4 0, .name (Name.ofString "Fit")])]))),
       ((none, none, none), .uri (B "http://x"))] &&
    (pageLinks doc Limits.default ⟨0, by omega⟩).map (fun l => (l.rect.llx, l.rect.lly, l.rect.urx,
      l.rect.ury)) == [(⟨10, 0⟩, ⟨10, 0⟩, ⟨100, 0⟩, ⟨30, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩)] &&
    (pageLinks doc Limits.default ⟨1, h⟩).isEmpty
  else false

/-- A two-page document with outline items `items` (objects 5 …) under root 4. -/
private def outlinePdf (items : List String) : ByteArray := mkPdf ([
  "<< /Type /Catalog /Pages 2 0 R /Outlines 4 0 R >>",
  "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
  "<< /Type /Page /Parent 2 0 R >>",
  "<< /Type /Outlines /First 5 0 R >>"] ++ items)

-- An outline `/Next` cycle: 5 → 6 → 5 is cut once.
#guard withDoc (outlinePdf [
    "<< /Title (A) /Next 6 0 R /Dest [3 0 R /Fit] >>",
    "<< /Title (B) /Next 5 0 R >>"]) fun doc =>
  ol doc == [(B "A", 0, some 0), (B "B", 0, none)] && (outline doc Limits.default).warnings == 1

-- A `/First` pointing to an ancestor (5 → 6 → 5), and one pointing to the outline root.
#guard withDoc (outlinePdf [
    "<< /Title (A) /First 6 0 R >>",
    "<< /Title (A.1) /First 5 0 R /Next 7 0 R >>",
    "<< /Title (A.2) /First 4 0 R >>"]) fun doc =>
  ol doc == [(B "A", 0, none), (B "A.1", 1, none), (B "A.2", 1, none)] &&
  (outline doc Limits.default).warnings == 2

-- A self-loop `/Next` and a dangling item reference.
#guard withDoc (outlinePdf [
    "<< /Title (A) /Next 5 0 R /First 99 0 R >>"]) fun doc =>
  ol doc == [(B "A", 0, none)] && (outline doc Limits.default).warnings == 2

-- No outline at all.
#guard withDoc (mkPdf [
    "<< /Type /Catalog /Pages 2 0 R >>",
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
    "<< /Type /Page /Parent 2 0 R >>"]) fun doc =>
  (outline doc Limits.default).items.isEmpty && pageLabels doc Limits.default == [B "1"]

-- A name tree whose kid points back at the root (cycle cut, counted), and a non-reference kid.
#guard withDoc (mkPdf [
    "<< /Type /Catalog /Pages 2 0 R /Names << /Dests 4 0 R >> >>",
    "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
    "<< /Type /Page /Parent 2 0 R >>",
    "<< /Kids [5 0 R 4 0 R 7] >>",
    "<< /Names [(x) [3 0 R /FitH 7] (y)] /Kids [4 0 R] >>"]) fun doc =>
  let st := treeWalk doc Limits.default nameTree none (destsRoot doc Limits.default)
  st.out.map Prod.fst == [B "x"] && st.warnings == 4 && st.visited == [5, 4] &&
  tp (resolveDest doc Limits.default (.string (B "x").toByteArray)) == (some 0, some (B "x"), some (.fitH (Dc 7)))

-- Page labels with an indirect number tree (two levels), letters and a prefix-only range.
#guard withDoc (mkPdf [
    "<< /Type /Catalog /Pages 2 0 R /PageLabels 7 0 R >>",
    "<< /Type /Pages /Kids [3 0 R 4 0 R 5 0 R 6 0 R] /Count 4 >>",
    "<< /Type /Page /Parent 2 0 R >>",
    "<< /Type /Page /Parent 2 0 R >>",
    "<< /Type /Page /Parent 2 0 R >>",
    "<< /Type /Page /Parent 2 0 R >>",
    "<< /Kids [8 0 R 9 0 R] >>",
    "<< /Limits [0 1] /Nums [0 << /S /A /St 26 >>] >>",
    "<< /Limits [3 3] /Nums [3 << /P (Cover) >>] >>"]) fun doc =>
  pageLabels doc Limits.default == [B "Z", B "AA", B "BB", B "Cover"] &&
  (labelTable doc Limits.default).visited == [9, 8, 7]

-- Label formatting.
#guard toLetters 1 == B "A" && toLetters 26 == B "Z" && toLetters 27 == B "AA" &&
  toLetters 28 == B "BB" && toLetters 52 == B "ZZ" && toLetters 53 == B "AAA"
#guard lower (toLetters 27) == B "aa"
#guard toRoman 1 == B "I" && toRoman 4 == B "IV" && toRoman 9 == B "IX" && toRoman 14 == B "XIV" &&
  toRoman 40 == B "XL" && toRoman 90 == B "XC" && toRoman 400 == B "CD" &&
  toRoman 1994 == B "MCMXCIV" && toRoman 2024 == B "MMXXIV" && toRoman 3999 == B "MMMCMXCIX"
#guard lower (toRoman 3) == B "iii"
#guard toRoman 4000 == B "4000" && toRoman 0 == B "0" && toLetters 4000 == B "4000"
#guard formatLabel ⟨5, .decimal, B "p-", 10⟩ 7 == B "p-12"
#guard formatLabel ⟨0, .none, B "Cover", 1⟩ 0 == B "Cover"
#guard rangeFor [⟨0, .romanLower, [], 1⟩, ⟨2, .decimal, [], 1⟩] 1 ==
  some ⟨0, .romanLower, [], 1⟩

/-- Test helper: the value of a roman numeral (subtractive rule). -/
private def fromRoman (bs : List UInt8) : Nat :=
  let v : UInt8 → Nat := fun c =>
    if c = 73 then 1 else if c = 86 then 5 else if c = 88 then 10 else if c = 76 then 50
    else if c = 67 then 100 else if c = 68 then 500 else if c = 77 then 1000 else 0
  let rec go : List UInt8 → Int
    | [] => 0
    | [a] => v a
    | a :: b :: rest => (if v a < v b then -(v a : Int) else v a) + go (b :: rest)
  (go bs).toNat

/-- Test helper: canonical roman numerals use only `IVXLCDM` with at most three repeats. -/
private def canonicalRoman (bs : List UInt8) : Bool :=
  bs.all (fun c => c ∈ B "IVXLCDM") && !(String.fromUTF8? ⟨bs.toArray⟩ |>.map
    (fun s => ["IIII", "XXXX", "CCCC", "MMMM", "VV", "LL", "DD"].any (fun p => (s.splitOn p).length > 1))
    |>.getD true)

-- `toRoman` on all of 1..3999: canonical shape, and the value round-trips.
#guard (List.range 3999).all fun k => fromRoman (toRoman (k + 1)) == k + 1
#guard (List.range 3999).all fun k => canonicalRoman (toRoman (k + 1))

end Tests

end SafePdf.Core.Doc.Nav
