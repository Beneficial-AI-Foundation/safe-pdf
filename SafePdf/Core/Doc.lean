import SafePdf.Core.Open
import SafePdf.Core.DictIndex

/-!
# Document structure: catalog and page tree (task 4.1)

Plan.md §6 Phase 4 ("Catalog, page tree with inheritance (`Resources`, `MediaBox`, `CropBox`,
`Rotate`); acyclicity proof; `getPage : Document → Fin n → Page` total"), §5.2 ("Page tree:
depth bounded by node count; visited-set on node ids; `/Kids` cycles rejected"), §4 S2
(totality). ISO 32000-2 §7.7.2 (catalog), §7.7.3 (page tree, inheritable attributes),
§14.11.2 (page boxes).

All failure happens at open time (`openDoc`): the result is a `Doc` whose pages are an array,
so `Doc.getPage` is total and trivial.

## The walk

* W1. From the trailer `/Root` (the catalog, a dictionary: `Open.openFile_root`) to its
  `/Pages`, which must be an indirect reference (§7.7.2); otherwise `malformed`.
* W2. **Worklist, preorder.** The walk keeps a stack of entries (object number, generation,
  depth, inherited attributes). Popping an entry whose object number is already **visited**
  is `Error.cycle` (offset: the object's xref offset, else 0). This rejects a `/Kids` cycle
  (an ancestor is visited before its kids are pushed) and also a node reached twice through
  two parents (a DAG): the page list must consist of distinct objects.
  The visited list is the specification; the test uses an ordered set that mirrors it
  (`VSet`, `O(log n)`; task 13.22: a list scan made a flat `/Kids` of n pages quadratic).
* W3. A popped reference that resolves to `null` (free, absent, generation mismatch: D-001) is
  **skipped** and counted in `Doc.skippedKids` (qpdf also ignores dangling kids). It is not
  marked visited.
* W4. **Node kind**, lenient by structure: `/Type /Pages` ⇒ intermediate; `/Type /Page` ⇒
  leaf; no `/Type` name ⇒ intermediate iff `/Kids` is present, else leaf; any other `/Type`
  name (e.g. `/Catalog`) ⇒ `malformed`. A node that is not a dictionary (a stream, a number)
  ⇒ `malformed`.
* W5. **`/Kids`** is resolved one level (it may be a reference to an array); a missing
  `/Kids` on an intermediate node is an empty array; every element must be an indirect
  reference (§7.7.3.2), else `malformed`. Kids are pushed in order before the rest of the
  stack, so pages come out in document order.
* W6. **Bounds.** Depth above `limits.maxObjectDepth` ⇒ `limitExceeded .objectDepth`. The
  number of visited nodes is bounded by fuel `objectCount`; exhausting it with live work left
  ⇒ `limitExceeded .objects` (in a consistent file every live node has its own xref entry, so
  this cannot happen: `Spec.PageTree.walk_fuel_irrelevant`, `popLive_exhausted`). Every node visit costs at most 6
  `getObject` calls (node, `/Kids`, four attributes): the work is `O(objectCount)` fetches.
* W7. **`/Count`** is advisory: the root's `/Count` is kept as `Doc.declaredCount` and a
  mismatch is reported by `Doc.countMismatch`, never as an error.

## Attributes and inheritance (§7.7.3.4)

* A1. `/Resources`, `/MediaBox`, `/CropBox`, `/Rotate` are each resolved **one level** (a
  reference to the value is followed once; a reference that resolves to a stream counts as
  absent). `/Resources` is kept as `Option Dict`; references *inside* it stay unresolved.
* A2. A value of the wrong shape (a `/MediaBox` that is not an array of four numbers, a
  non-dictionary `/Resources`, a non-number `/Rotate`) counts as **absent**, so inheritance
  continues to the ancestor's value.
* A3. **Inheritance**: each attribute is the node's own if present, else the nearest
  ancestor's (`Attrs.merge`, `foldl_merge_mediaBox`).
* A4. **Missing `/MediaBox`** everywhere (it is required): US Letter `[0 0 612 792]`, the
  common practice of viewers; `Page.mediaBoxDefaulted` records it.
* A5. **`/Rotate`** is taken modulo 360 (so `-90` is `270`); a value that is not a multiple of
  90 (or a non-integral real) is treated as `0`, as pdf.js does.
* A6. **Rectangles** are normalized (§7.9.5: any two opposite corners): `llx ≤ urx`,
  `lly ≤ ury`, exact `Decimal`s in canonical form. **`/CropBox`** defaults to the MediaBox and
  is intersected with it (§14.11.2); if the intersection is empty the MediaBox is used.
* A7. `/Contents` is kept unresolved (the page's own value only: it is not inheritable).

Encrypted documents: page-tree keys are names, numbers, references and arrays, which are not
encrypted, so the walk works before string/stream decryption exists (task 4.3b).

## Decoded-bytes accounting (task 3.10, Plan.md §4 S3)

Streams decoded on demand go through `Filter.decodeStreamB`, which charges a `Filter.Budget`
(start: `Filter.Budget.init limits` = `limits.maxDecodedTotalBytes`; rules B1–B5 of
`Core.Filter`). The caller threads the budget through every access of the document (page
contents, and later fonts, images, forms), so the decoded bytes of all of them together stay
within `maxDecodedTotalBytes` or end in `Error.limitExceeded .decodedTotalBytes`.

* D1. `Doc.decodeStreamOf doc limits budget n g` fetches object `n g` and decodes it under
  the budget; a non-stream is `malformed`. A failed fetch charges nothing.
* D2. `/Filter` and `/DecodeParms` are resolved one level first (`resolveStreamDict`: the
  value, or each element of an array; a reference to a stream is `malformed`), since
  `Filter.decodeStream` rejects references.
* D3. `Doc.decodeContentsB doc limits budget page`: the page's `/Contents` (a stream, an array
  of streams, or a reference to such an array; ISO 32000-2 §7.7.3.3) decoded in order and
  returned as separate parts (not concatenated: no extra copy). A reference to a missing
  object is skipped (as W3); a content stream ending in an image codec is `malformed`.

**Charged since task 4.5** (they were bounded per call only): the xref streams at open time
and the object streams decoded inside `Open.getObject` are charged when the document is opened
and walked in a session (`openDocS`, `ofSession`, section "Sessions"), and the stream access of
D1–D3 has session twins `decodeStreamS`, `decodeContentsS` whose fetches are charged as well.
`ofOpen`, `openDoc`, `Doc.decodeStreamOf`, `Doc.decodeContentsB` stay as they were (the
theorems of `Spec.Doc` are stated over them); with enough budget left the session functions
return exactly what they return (`ofSession_eq`, `openDocS_eq`).

## Theorems

* Totality: by construction (structural recursion on fuel and on the stack).
* `walk_visits_le`: at most `objectCount` nodes are visited; `ofOpen_pages_le`: so at most
  `objectCount` pages.
* `walk_no_repeat`: the visited list and the page object numbers are duplicate-free, and every
  page was visited; `ofOpen_pages_nodup`.
* `loop_cycle`: popping an already visited node is `Error.cycle`; `visitNode_visited`: a node
  is visited before its kids are pushed (so a `/Kids` entry pointing to an ancestor or to the
  node itself is popped while visited).
* `foldl_merge_mediaBox`, `foldl_merge_rotate`: the inherited value is the nearest one along
  the path; `mkPage_mediaBox`.
* `cropBox_sub_media`: every page's CropBox lies inside its MediaBox.
* Budget (task 3.10): `Doc.decodeStreamOf_le`, `Doc.decodeRefsB_le`, `Doc.decodeContentsB_le`
  (the budget never grows); `Doc.decodeStreamOf_charge` (a decoded stream's size plus the
  budget left is at most the budget before); `Doc.decodeStreamOf_size_le` (per-stream bound);
  `Doc.decodeRefsB_total`, `Doc.decodeContentsB_total` (the decoded parts plus the budget
  left are at most the budget before).
* Sessions (task 4.5): `Sim` and the `…B_sim` lemmas, `ofSession_le`, `ofSession_eq`,
  `openDocS_eq`, `decodeStreamS_le`, `decodeStreamS_charge`, `decodeContentsS_total` (section
  "Sessions").
* Object-stream cache (tasks 13.25, 13.43, 13.53): `Doc.getObjectC_eq`, `Doc.resolveC_eq`
  (the cached fetch is the uncached one), `Doc.objs_held_le` (the document's cache holds at most
  `maxCachedObjStmBytes`), `Doc.withWindow_eq` (a call window changes nothing),
  `ObjStmWin.over_held_le`, `Doc.withWindow_held_le` (a call's window holds at most
  `maxDecodedTotalBytes`); `ObjStmIdx.overDec_eq` (task 13.66: a container whose document
  slot's cost hint is over its window share skips the window and is decoded by the container
  stage, which is what the window gives anyway).
* Viewer fetch (task 13.57): `Doc.getObjectV_eq`, `Doc.resolveV_eq` (the fetch of navigation,
  text, rendering and annotations is `getObjectShared`: an object-stream container decoded under
  its share of a call's decode budget, `shareLimits`); `objStmCost_le_share` (such a decode fits
  its window slot), `windowTableS_kept`, `ObjStmWin.over_decodes`, `Doc.withWindow_decodes`
  (in a call's window each container is decoded at most once, each decode outputs at most the
  share's per-stream cap, and the `N` caps sum to at most `maxDecodedTotalBytes`:
  `shareLimits_mul_le`); `Doc.objsS_held_le`, `ObjStmWin.over_heldS_le` (held bytes).
-/

set_option autoImplicit false

namespace SafePdf.Core.Doc

open SafePdf
open SafePdf.Core.Open (OpenDoc)

/-! ## Exact coordinates -/

/-- Order on exact decimals: `a ≤ b` by cross-multiplying the scales. -/
def numLe (a b : Decimal) : Bool :=
  decide (a.mantissa * (10 : Int) ^ b.scale ≤ b.mantissa * (10 : Int) ^ a.scale)

/-- `numLe` is reflexive. -/
theorem numLe_refl (a : Decimal) : numLe a a = true := by
  simp [numLe]

/-- `numLe` is total. -/
theorem numLe_of_not {a b : Decimal} (h : numLe a b = false) : numLe b a = true := by
  simp only [numLe, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  exact Int.le_of_lt (Int.not_le.mp h)

/-- The larger of two decimals (by `numLe`). -/
def dmax (x y : Decimal) : Decimal := if numLe x y then y else x

/-- The smaller of two decimals (by `numLe`). -/
def dmin (x y : Decimal) : Decimal := if numLe x y then x else y

/-- `x ≤ max x y`. -/
theorem le_dmax_left (x y : Decimal) : numLe x (dmax x y) = true := by
  unfold dmax; split
  · assumption
  · exact numLe_refl x

/-- `y ≤ max x y`. -/
theorem le_dmax_right (x y : Decimal) : numLe y (dmax x y) = true := by
  unfold dmax; split
  · exact numLe_refl y
  · next h => exact numLe_of_not (Bool.eq_false_iff.mpr h)

/-- `min x y ≤ x`. -/
theorem dmin_le_left (x y : Decimal) : numLe (dmin x y) x = true := by
  unfold dmin; split
  · exact numLe_refl x
  · next h => exact numLe_of_not (Bool.eq_false_iff.mpr h)

/-- `min x y ≤ y`. -/
theorem dmin_le_right (x y : Decimal) : numLe (dmin x y) y = true := by
  unfold dmin; split
  · assumption
  · exact numLe_refl y

/-- `min x y ≤ max x y`. -/
theorem dmin_le_dmax (x y : Decimal) : numLe (dmin x y) (dmax x y) = true := by
  unfold dmin dmax; split
  · assumption
  · next h => exact numLe_of_not (Bool.eq_false_iff.mpr h)

/-! ## Rectangles -/

/-- A normalized rectangle (ISO 32000-2 §7.9.5): lower-left and upper-right corners, exact. -/
structure Rect where
  /-- Lower-left x. -/
  llx : Decimal
  /-- Lower-left y. -/
  lly : Decimal
  /-- Upper-right x. -/
  urx : Decimal
  /-- Upper-right y. -/
  ury : Decimal
  /-- `llx ≤ urx`. -/
  hx : numLe llx urx = true
  /-- `lly ≤ ury`. -/
  hy : numLe lly ury = true

/-- The rectangle with two opposite corners `(a, b)` and `(c, d)`, in any order. -/
def Rect.ofCorners (a b c d : Decimal) : Rect :=
  ⟨dmin a c, dmin b d, dmax a c, dmax b d, dmin_le_dmax a c, dmin_le_dmax b d⟩

/-- `r ⊆ s`: every edge of `r` lies inside `s`. -/
def Rect.sub (r s : Rect) : Bool :=
  numLe s.llx r.llx && numLe s.lly r.lly && numLe r.urx s.urx && numLe r.ury s.ury

/-- `⊆` is reflexive. -/
theorem Rect.sub_refl (r : Rect) : r.sub r = true := by
  simp [Rect.sub, numLe_refl]

/-- The intersection of `c` and `m`, or `m` if it is empty (rule A6). -/
def clip (c m : Rect) : Rect :=
  if h : numLe (dmax c.llx m.llx) (dmin c.urx m.urx) = true ∧
      numLe (dmax c.lly m.lly) (dmin c.ury m.ury) = true then
    ⟨dmax c.llx m.llx, dmax c.lly m.lly, dmin c.urx m.urx, dmin c.ury m.ury, h.1, h.2⟩
  else m

/-- The clipped rectangle lies inside `m`. -/
theorem clip_sub (c m : Rect) : (clip c m).sub m = true := by
  unfold clip; split
  · simp [Rect.sub, le_dmax_right, dmin_le_right]
  · exact Rect.sub_refl m

/-- The page's CropBox: the declared one clipped to the MediaBox, else the MediaBox (A6). -/
def cropOf : Option Rect → Rect → Rect
  | none, m => m
  | some c, m => clip c m

/-- The CropBox lies inside the MediaBox. -/
theorem cropOf_sub (c : Option Rect) (m : Rect) : (cropOf c m).sub m = true := by
  cases c
  · exact Rect.sub_refl m
  · exact clip_sub _ m

/-- US Letter, the default MediaBox (rule A4). -/
def letter : Rect := Rect.ofCorners ⟨0, 0⟩ ⟨0, 0⟩ ⟨612, 0⟩ ⟨792, 0⟩

/-! ## Rotation -/

/-- A page rotation, clockwise in degrees (§7.7.3.3 `/Rotate`). -/
inductive Rotation where
  /-- 0°. -/
  | r0
  /-- 90°. -/
  | r90
  /-- 180°. -/
  | r180
  /-- 270°. -/
  | r270
  deriving DecidableEq, Repr, Inhabited

/-- The rotation of an integer `/Rotate` (rule A5). -/
def rotationOfInt (i : Int) : Rotation :=
  let r := i % 360
  if r = 0 then .r0 else if r = 90 then .r90 else if r = 180 then .r180
  else if r = 270 then .r270 else .r0

/-- The rotation of a resolved `/Rotate` value; `none` if it is not a number (rule A2). -/
def rotateOf : PdfObject → Option Rotation
  | .int i => some (rotationOfInt i)
  | .real r =>
    if r.normalize.scale = 0 then some (rotationOfInt r.normalize.mantissa) else some .r0
  | _ => none

/-! ## Attributes -/

/-- A number as an exact canonical decimal. -/
def numOf : PdfObject → Option Decimal
  | .int i => some ⟨i, 0⟩
  | .real r => some r.normalize
  | _ => none

/-- A rectangle from a resolved value: an array of exactly four numbers (rule A2). -/
def rectOf : PdfObject → Option Rect
  | .array [a, b, c, d] =>
    match numOf a, numOf b, numOf c, numOf d with
    | some a, some b, some c, some d => some (Rect.ofCorners a b c d)
    | _, _, _, _ => none
  | _ => none

/-- The inheritable page attributes of one node, or as inherited (§7.7.3.4). -/
structure Attrs where
  /-- `/Resources`. -/
  resources : Option Dict := none
  /-- `/MediaBox`. -/
  mediaBox : Option Rect := none
  /-- `/CropBox` (unclipped). -/
  cropBox : Option Rect := none
  /-- `/Rotate`. -/
  rotate : Option Rotation := none

/-- Inheritance step (rule A3): the node's own value if present, else the inherited one. -/
def Attrs.merge (inh own : Attrs) : Attrs where
  resources := own.resources.or inh.resources
  mediaBox := own.mediaBox.or inh.mediaBox
  cropBox := own.cropBox.or inh.cropBox
  rotate := own.rotate.or inh.rotate

/-- The xref offset of an object, for error messages (0 if not a plain in-use object). -/
def offsetOf (d : OpenDoc) (n : Nat) : Nat :=
  match d.lookup n with
  | some (.inUse off _) => off
  | _ => 0

/-- Resolve one level (rule A1): a reference is fetched once; a stream counts as `null`. -/
def resolve (d : OpenDoc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .ref n g =>
    match d.getObject limits n g with
    | .error e => .error e
    | .ok (.obj o) => .ok o
    | .ok (.stream _) => .ok .null
  | o => .ok o

/-- The value of key `k`, resolved one level; `null` if absent. -/
def key (d : OpenDoc) (limits : Limits) (nd : Dict) (k : String) : Except Error PdfObject :=
  match Dict.get? nd (Name.ofString k) with
  | none => .ok .null
  | some o => resolve d limits o

/-- The node's own inheritable attributes (rules A1, A2). -/
def attrsOf (d : OpenDoc) (limits : Limits) (nd : Dict) : Except Error Attrs := do
  let r ← key d limits nd "Resources"
  let m ← key d limits nd "MediaBox"
  let c ← key d limits nd "CropBox"
  let t ← key d limits nd "Rotate"
  pure { resources := (match r with | .dict x => some x | _ => none),
         mediaBox := rectOf m, cropBox := rectOf c, rotate := rotateOf t }

/-! ## Pages -/

/-- A page: its object, its effective (inherited, defaulted) attributes. -/
structure Page where
  /-- Object number of the page dictionary. -/
  num : Nat
  /-- Generation of the page dictionary. -/
  gen : Nat
  /-- Effective MediaBox (rule A4 if none was found). -/
  mediaBox : Rect
  /-- Whether `mediaBox` is the Letter default (no `/MediaBox` on the page or an ancestor). -/
  mediaBoxDefaulted : Bool
  /-- Effective CropBox, inside the MediaBox (rule A6). -/
  cropBox : Rect
  /-- Effective rotation (rule A5). -/
  rotate : Rotation
  /-- Effective `/Resources`, resolved one level (rule A1). -/
  resources : Option Dict
  /-- The page's own `/Contents`, unresolved (rule A7). -/
  contents : Option PdfObject
  /-- The CropBox lies inside the MediaBox. -/
  cropBox_sub : cropBox.sub mediaBox = true

/-- The page of a leaf with merged attributes `a`. -/
def mkPage (num gen : Nat) (a : Attrs) (contents : Option PdfObject) : Page where
  num := num
  gen := gen
  mediaBox := a.mediaBox.getD letter
  mediaBoxDefaulted := a.mediaBox.isNone
  cropBox := cropOf a.cropBox (a.mediaBox.getD letter)
  rotate := a.rotate.getD .r0
  resources := a.resources
  contents := contents
  cropBox_sub := cropOf_sub _ _

/-! ## The walk -/

/-- A stack entry: a node to visit, with what it inherits. -/
structure Entry where
  /-- Object number. -/
  num : Nat
  /-- Generation. -/
  gen : Nat
  /-- Depth below the root `/Pages` node. -/
  depth : Nat
  /-- Attributes inherited from the ancestors. -/
  inh : Attrs

/-- An ordered set of object numbers (a balanced tree: `O(log n)` per operation in the worst
case; task 13.22: the visited test was a scan of a list, quadratic on a flat `/Kids`). -/
abbrev NumSet := Std.TreeSet Nat compare

/-- A set of object numbers that mirrors the list `l`: the membership test of `l` in
`O(log n)`. The list stays the specification (all theorems are about it); the set is the
index that makes the test fast. -/
def VSet (l : List Nat) : Type := { s : NumSet // ∀ x : Nat, s.contains x = true ↔ x ∈ l }

/-- The empty set mirrors the empty list. -/
def VSet.empty : VSet [] := ⟨∅, fun x => by simp⟩

/-- Membership in the set: `O(log n)`. -/
def VSet.has {l : List Nat} (v : VSet l) (x : Nat) : Bool := v.1.contains x

/-- The set test agrees with list membership. -/
theorem VSet.has_iff {l : List Nat} (v : VSet l) (x : Nat) : v.has x = true ↔ x ∈ l :=
  v.2 x

/-- Adding an element to the set mirrors consing it onto the list. -/
def VSet.insert {l : List Nat} (v : VSet l) (x : Nat) : VSet (x :: l) :=
  ⟨v.1.insert x, fun y => by
    rw [Std.TreeSet.contains_insert, List.mem_cons]
    have h1 : (compare x y == Ordering.eq) = true ↔ x = y := by
      simp
    rw [Bool.or_eq_true, h1, v.2 y, eq_comm (a := x)]⟩

/-- The walk state. -/
structure WalkState where
  /-- Nodes still to visit, next first. -/
  stack : List Entry
  /-- Object numbers of the visited nodes, newest first. -/
  visited : List Nat
  /-- The visited nodes as an ordered set (the fast membership test; mirrors `visited`). -/
  seen : VSet visited
  /-- Pages found, newest first. -/
  pages : List Page
  /-- References skipped because they resolve to `null` (rule W3). -/
  skipped : Nat

/-- Node kinds (rule W4). -/
inductive Kind where
  /-- An intermediate `/Pages` node. -/
  | inner
  /-- A `/Page` leaf. -/
  | leaf
  /-- Another `/Type`. -/
  | bad
  deriving DecidableEq, Repr

/-- The kind of a node dictionary (rule W4). -/
def kindOf (nd : Dict) : Kind :=
  match Dict.get? nd (Name.ofString "Type") with
  | some (.name n) =>
    if n = Name.ofString "Pages" then .inner
    else if n = Name.ofString "Page" then .leaf
    else .bad
  | _ => if (Dict.get? nd (Name.ofString "Kids")).isSome then .inner else .leaf

/-- The references of a `/Kids` array; `none` if an element is not a reference (W5). -/
def refsOf : List PdfObject → Option (List (Nat × Nat))
  | [] => some []
  | .ref n g :: rest => (refsOf rest).map ((n, g) :: ·)
  | _ :: _ => none

/-- The kids of a resolved `/Kids` value (rule W5). -/
def kidsOf : PdfObject → Option (List (Nat × Nat))
  | .null => some []
  | .array xs => refsOf xs
  | _ => none

/-- Pop the next live entry (rules W2, W3): a visited one is a cycle, a `null` one is
skipped. Returns the entry, its body, the rest of the stack, and the skip count. -/
def popLive (d : OpenDoc) (limits : Limits) (visited : List Nat) (seen : VSet visited) :
    List Entry → Nat → Except Error (Option (Entry × IndirectBody × List Entry) × Nat)
  | [], k => .ok (none, k)
  | e :: rest, k =>
    if seen.has e.num then .error (.cycle (offsetOf d e.num) "page tree /Kids cycle")
    else
      match d.getObject limits e.num e.gen with
      | .error x => .error x
      | .ok (.obj .null) => popLive d limits visited seen rest (k + 1)
      | .ok b => .ok (some (e, b, rest), k)

/-- Visit a live node (rules W4–W6): mark it visited, then push its kids or record its
page. `st.stack` is already the rest of the stack. -/
def visitNode (d : OpenDoc) (limits : Limits) (e : Entry) (b : IndirectBody)
    (st : WalkState) : Except Error WalkState :=
  if limits.maxObjectDepth < e.depth then .error (.limitExceeded .objectDepth)
  else
    match b with
    | .obj (.dict nd) =>
      match attrsOf d limits nd with
      | .error x => .error x
      | .ok own =>
        match kindOf nd with
        | .inner =>
          match key d limits nd "Kids" with
          | .error x => .error x
          | .ok ko =>
            match kidsOf ko with
            | none => .error (.malformed (offsetOf d e.num)
                s!"page tree node {e.num}: /Kids is not an array of references")
            | some ks =>
              .ok { st with
                    stack := ks.map (fun r => ⟨r.1, r.2, e.depth + 1, e.inh.merge own⟩) ++
                      st.stack
                    visited := e.num :: st.visited, seen := st.seen.insert e.num }
        | .leaf =>
          .ok { st with
                visited := e.num :: st.visited
                seen := st.seen.insert e.num
                pages := mkPage e.num e.gen (e.inh.merge own)
                  (Dict.get? nd (Name.ofString "Contents")) :: st.pages }
        | .bad => .error (.malformed (offsetOf d e.num)
            s!"page tree node {e.num} has an unexpected /Type")
    | _ => .error (.malformed (offsetOf d e.num)
        s!"page tree node {e.num} is not a dictionary")

/-- The walk loop: at most `fuel` node visits (rule W6). -/
def loop (d : OpenDoc) (limits : Limits) : Nat → WalkState → Except Error WalkState
  | 0, st =>
    match popLive d limits st.visited st.seen st.stack st.skipped with
    | .error x => .error x
    | .ok (none, k) => .ok { st with stack := [], skipped := k }
    | .ok (some _, _) => .error (.limitExceeded .objects)
  | f + 1, st =>
    match popLive d limits st.visited st.seen st.stack st.skipped with
    | .error x => .error x
    | .ok (none, k) => .ok { st with stack := [], skipped := k }
    | .ok (some (e, b, rest), k) =>
      match visitNode d limits e b { st with stack := rest, skipped := k } with
      | .error x => .error x
      | .ok st' => loop d limits f st'

/-- The initial state: the root `/Pages` node `n g`, nothing inherited. -/
def initState (n g : Nat) : WalkState := ⟨[⟨n, g, 0, {}⟩], [], VSet.empty, [], 0⟩

/-- Walk the page tree rooted at `n g` with fuel `objectCount`. -/
def walk (d : OpenDoc) (limits : Limits) (n g : Nat) : Except Error WalkState :=
  loop d limits d.objectCount (initState n g)

/-! ## The document -/

deriving instance DecidableEq for Limits

/-! ### Object streams in the viewer paths (task 13.57)

A call (a page's text or render, an annotation listing, the outline) decodes each object-stream
container through a call window (task 13.53) that gives each of the `N` containers of the file
an equal share `maxDecodedTotalBytes / N` of the call's decode budget. A container larger than
its share (only possible when the containers together decode to more than the budget) used to
be decoded again at every fetch. The viewer paths (`Doc.getObjectV`, used by navigation, text,
rendering and annotations) therefore decode a container under **its share**
(`shareLimits limits N`): the per-stream output cap becomes three quarters of the share and the
member count a 512th of it, so every decode that succeeds fits its window slot
(`objStmCost_le_share`) and is decoded at most once per call (`ObjStmWin.over_decodes`), and the
`N` decodes of a call output at most `maxDecodedTotalBytes` (`shareLimits_mul_le`). A larger
container ends in `limitExceeded` (its members read as fetch errors, which every viewer path
already treats leniently). The writer keeps the plain fetch (`Doc.getObjectC`, the strict
parser's view, `Spec.Write`). -/

/-- Bytes charged per header entry of a cached container, for its constant-time index
(task 13.43): a list cell (24 bytes) and a pair (24) of `ObjStm.entries`, an array slot (8) of
`ObjStmIx.arr` and a tree node (48) of `ObjStmIx.ix`, 104 bytes on a 64-bit runtime, rounded
up. -/
def objStmEntryCost : Nat := 128

/-- The container numbers named by compressed cross-reference entries. -/
def objStmKeys (file : OpenDoc) : Std.TreeMap Nat Unit compare :=
  file.xref.entries.foldl (fun m e =>
    match e.2 with
    | .compressed c _ => m.insert c ()
    | _ => m) ∅

/-- The number of object-stream containers of a file (task 13.57): the containers named by its
compressed cross-reference entries. -/
def objStmCount (file : OpenDoc) : Nat := (objStmKeys file).size

/-- **The limits a container is decoded under in the viewer paths** (task 13.57), for a file of
`n` containers: `limits` with the per-stream output cap lowered to `s - 128 · ⌊s / 512⌋` and the
member count (`/N`) to `⌊s / 512⌋`, where `s = maxDecodedTotalBytes / n` is the container's
share of a call's decode budget. A container decoded under them costs at most `s`
(`objStmCost_le_share`); the `n` containers together output at most `maxDecodedTotalBytes`
(`shareLimits_mul_le`). At the defaults a file of 48 containers gets 16 MiB and 43,690 members
per container. -/
def shareLimits (limits : Limits) (n : Nat) : Limits :=
  { limits with
    maxDecodedStreamBytes := min limits.maxDecodedStreamBytes
      (limits.maxDecodedTotalBytes / n - objStmEntryCost * (limits.maxDecodedTotalBytes / n / 512))
    maxObjects := min limits.maxObjects (limits.maxDecodedTotalBytes / n / 512) }

/-- **The `n` containers of a call together output at most its decode budget** (task 13.57):
`n` times the per-stream cap of `shareLimits limits n` is at most `maxDecodedTotalBytes`. -/
theorem shareLimits_mul_le (limits : Limits) (n : Nat) :
    n * (shareLimits limits n).maxDecodedStreamBytes ≤ limits.maxDecodedTotalBytes := by
  simp only [shareLimits]
  refine Nat.le_trans (Nat.mul_le_mul_left n (Nat.le_trans (Nat.min_le_right _ _)
    (Nat.sub_le _ _))) ?_
  exact Nat.mul_div_le _ _

/-- **Object fetch of the viewer paths** (task 13.57), the specification of `Doc.getObjectV`:
`OpenDoc.getObject`, except that an object-stream member is fetched under `shareLimits`, so
that its container is decoded under its share of a call's decode budget. -/
def getObjectShared (file : OpenDoc) (limits : Limits) (num gen : Nat) :
    Except Error IndirectBody :=
  match file.lookup num with
  | some (.compressed _ _) => file.getObject (shareLimits limits (objStmCount file)) num gen
  | _ => file.getObject limits num gen

/-- `resolve` with the fetch of the viewer paths (`getObjectShared`, task 13.57). -/
def resolveShared (d : OpenDoc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .ref n g =>
    match getObjectShared d limits n g with
    | .error e => .error e
    | .ok (.obj o) => .ok o
    | .ok (.stream _) => .ok .null
  | o => .ok o

/-- The catalog's `/Dests` dictionary (PDF 1.1; the entry resolved one level, leniently: a
fetch error or a non-dictionary is no dictionary), fetched as the viewer paths fetch
(`resolveShared`, task 13.57). -/
def destsDictOf (d : OpenDoc) (limits : Limits) (cat : Dict) : Option Dict :=
  match Dict.get? cat (Name.ofString "Dests") with
  | none => none
  | some o =>
    match resolveShared d limits o with
    | .ok (.dict dd) => some dd
    | _ => none

/-- The ordered index of the catalog's `/Dests` dictionary (task 13.24), built on the first
named-destination lookup and reused by every later one, for the limits the document was opened
with (`limits`). `h` ties it to `destsDictOf`; `Dict.index_get?` ties the index to
`Dict.lookup` (first entry of a key, duplicates included). -/
structure DestsIdx (file : OpenDoc) (cat : Dict) where
  /-- The limits the index was built under (the fetch of an indirect `/Dests` depends on them). -/
  limits : Limits
  /-- The index, `none` when there is no `/Dests` dictionary. -/
  idx : Thunk (Option (Std.TreeMap (List UInt8) PdfObject compare))
  /-- The index is that of the dictionary. -/
  h : idx.get = (destsDictOf file limits cat).map Dict.index

/-- The `/Dests` index of a catalog, built lazily. -/
def DestsIdx.of (limits : Limits) (file : OpenDoc) (cat : Dict) : DestsIdx file cat :=
  ⟨limits, Thunk.mk fun _ => (destsDictOf file limits cat).map Dict.index, thunk_get_mk _⟩

open SafePdf.Core.Xref (XrefEntry)

/-- The container stage of fetching an object-stream member (rule O6) for container `c` of
`file`: parse and decode the container whose entry is `inUse off _`. (Any other entry gives a
placeholder error; fetches never ask for it.) The result carries the constant-time header
(`ObjStmIx`). -/
def containerOf (file : OpenDoc) (limits : Limits) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match file.lookup c with
  | some (.inUse off _) =>
    (Xref.ObjStm.containerDecode file.pre file.lookup limits file.bytes file.objectCount off
      c).map Xref.ObjStm.ObjStmIx.of
  | _ => .error (.malformed 0 "no object stream container")

/-! ### The bounded container cache (task 13.43)

The cache of decoded containers lives as long as the document, so its memory is capped by
`Limits.maxCachedObjStmBytes`. A `Doc` is a persistent value (no mutable state to evict from),
so the policy is decided without decoding, when the table is built: each of the `N` containers
named by the cross-reference data gets an equal share `maxCachedObjStmBytes / N`. A decode
whose cost (`objStmCost`) fits its share is kept; one over it is dropped (`.ok none`), and every
later fetch from that container decodes it again through the uncached container stage, which
gives the same result (`Doc.getObjectC_eq` is unchanged). The cache's charged bytes, counted
as if every container were decoded, are at most the cap (`ObjStmIdx.held_le`,
`Doc.objs_held_le`). -/

/-- The bytes a cached container is charged (task 13.43): its decoded data plus
`objStmEntryCost` per header entry. -/
def objStmCost (x : Xref.ObjStm.ObjStmIx) : Nat :=
  x.os.data.size + objStmEntryCost * x.arr.size

/-- The decoded bytes of a container are part of its cost. -/
theorem data_size_le_objStmCost (x : Xref.ObjStm.ObjStmIx) : x.os.data.size ≤ objStmCost x :=
  Nat.le_add_right _ _

/-- A cache slot (task 13.43): a decode kept in the cache (`.ok (some x)`), a decode over its
share that is not kept (`.ok none`: each fetch decodes the container again), or a failed
decode (`.error e`, kept: an error holds no decoded data). -/
abbrev ObjStmSlot := Except Error (Option Xref.ObjStm.ObjStmIx)

/-- The slot of a container decode under a share of `share` bytes. -/
def admitSlot (share : Nat) : Except Error Xref.ObjStm.ObjStmIx → ObjStmSlot
  | .ok x => if objStmCost x ≤ share then .ok (some x) else .ok none
  | .error e => .error e

/-- The bytes a slot holds: the cost of a kept decode, else nothing. -/
def slotCost : ObjStmSlot → Nat
  | .ok (some x) => objStmCost x
  | _ => 0

/-- **A slot holds at most its share.** -/
theorem slotCost_admitSlot_le (share : Nat) (r : Except Error Xref.ObjStm.ObjStmIx) :
    slotCost (admitSlot share r) ≤ share := by
  cases r with
  | error e => simp only [admitSlot, slotCost]; exact Nat.zero_le _
  | ok x =>
    by_cases h : objStmCost x ≤ share
    · rw [show admitSlot share (.ok x) = .ok (some x) from ite_eq_left h]
      exact h
    · rw [show admitSlot share (.ok x) = .ok none from ite_eq_right h]
      exact Nat.zero_le _

/-- The decode of a container through its slot: the kept decode or the error, else
(over its share) the uncached container stage `r ()`. -/
def slotDec (sl : ObjStmSlot) (r : Unit → Except Error Xref.ObjStm.ObjStmIx) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match sl with
  | .ok (some x) => .ok x
  | .ok none => r ()
  | .error e => .error e

/-- **Decoding through a slot is the decode** the slot was made from. -/
theorem slotDec_admitSlot (share : Nat) (r : Unit → Except Error Xref.ObjStm.ObjStmIx)
    (v : Except Error Xref.ObjStm.ObjStmIx) (hv : r () = v) :
    slotDec (admitSlot share v) r = v := by
  cases v with
  | error e => rfl
  | ok x =>
    by_cases h : objStmCost x ≤ share
    · rw [show admitSlot share (.ok x) = .ok (some x) from ite_eq_left h]
      rfl
    · rw [show admitSlot share (.ok x) = .ok none from ite_eq_right h]
      exact hv

/-- A container's slot under a share of `share` bytes, with its cost hint (task 13.66): the
decode's cost (`objStmCost`) when it succeeded, else `0`. The hint tells the cached fetch
(`Doc.containerDec`) that a container over its document share is also over its share of a
call window, so that the window does not decode it only to drop it. -/
def admitHint (share : Nat) (r : Except Error Xref.ObjStm.ObjStmIx) : ObjStmSlot × Nat :=
  (admitSlot share r, match r with
    | .ok x => objStmCost x
    | .error _ => 0)

/-- The document's container slots with their cost hints (task 13.66): for each container
named by a compressed entry, a `Thunk` of its slot under the equal share
`limits.maxCachedObjStmBytes / N` and of the decode's cost, both from one decode. -/
def objStmPairs (file : OpenDoc) (limits : Limits) :
    Std.TreeMap Nat (Thunk (ObjStmSlot × Nat)) compare :=
  let ks := objStmKeys file
  let share := limits.maxCachedObjStmBytes / ks.size
  ks.map fun c _ => Thunk.mk fun _ => admitHint share (containerOf file limits c)

/-- The slots of a table of pairs (task 13.66): a slot is forced with its pair. -/
def slotsOf (ps : Std.TreeMap Nat (Thunk (ObjStmSlot × Nat)) compare) :
    Std.TreeMap Nat (Thunk ObjStmSlot) compare :=
  ps.map fun _ p => Thunk.mk fun _ => p.get.1

/-- The cost hints of a table of pairs (task 13.66): a hint read after its slot was forced
costs no decode. -/
def hintsOf (ps : Std.TreeMap Nat (Thunk (ObjStmSlot × Nat)) compare) :
    Std.TreeMap Nat (Thunk Nat) compare :=
  ps.map fun _ p => Thunk.mk fun _ => p.get.2

/-- The lazily decoded containers: for each container number named by a compressed entry, a
`Thunk` of its slot. The table only holds thunks (nothing is decoded when it is built); a
container is decoded the first time one of its members is fetched and then reused by every
later fetch (task 13.25: each fetch used to inflate the whole container again, which made `n`
members quadratic) if it fits its equal share of `limits.maxCachedObjStmBytes` (task 13.43).
Since task 13.66 the slots are read from the pairs of `objStmPairs` (`slotsOf`), so that the
document's index can also read each container's cost from the same decode (`hintsOf`). -/
def objStmTable (file : OpenDoc) (limits : Limits) :
    Std.TreeMap Nat (Thunk ObjStmSlot) compare :=
  slotsOf (objStmPairs file limits)

/-- The bytes a container table holds, **counting every container as decoded** (a thunk not
yet forced holds nothing, so the bytes actually held are at most this). -/
def objStmHeld (m : Std.TreeMap Nat (Thunk ObjStmSlot) compare) : Nat :=
  (m.toList.map fun p => slotCost p.2.get).sum

private theorem sum_map_le_length_mul {α : Type} (f : α → Nat) (s : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ s) → (l.map f).sum ≤ l.length * s
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := sum_map_le_length_mul f s l (fun b hb => h b (by simp [hb]))
    rw [Nat.succ_mul]
    omega

/-- **The table holds at most the cap.** -/
theorem objStmTable_held_le (file : OpenDoc) (limits : Limits) :
    objStmHeld (objStmTable file limits) ≤ limits.maxCachedObjStmBytes := by
  unfold objStmHeld objStmTable slotsOf objStmPairs
  simp only [Std.TreeMap.toList_map, List.map_map]
  refine Nat.le_trans (sum_map_le_length_mul _
    (limits.maxCachedObjStmBytes / (objStmKeys file).size) _ ?_) ?_
  · intro a _
    simp only [Function.comp_def, thunk_get_mk]
    exact slotCost_admitSlot_le _ _
  · rw [Std.TreeMap.length_toList]
    exact Nat.mul_div_le _ _

/-- Every slot of the table is made from the container stage. -/
theorem objStmTable_get (file : OpenDoc) (limits : Limits) (c : Nat) (t : Thunk ObjStmSlot)
    (ht : (objStmTable file limits)[c]? = some t) :
    ∃ s, t.get = admitSlot s (containerOf file limits c) := by
  unfold objStmTable slotsOf objStmPairs at ht
  simp only [Std.TreeMap.getElem?_map] at ht
  cases hk : (objStmKeys file)[c]? with
  | none => simp [hk] at ht
  | some u =>
    simp only [hk, Option.map_some, Option.some.injEq] at ht
    subst ht
    exact ⟨_, by simp only [thunk_get_mk]; rfl⟩

/-! ### Decoding under the share (task 13.57) -/

private theorem mkObjStm_data {first : Nat} {ext : Option (Nat × Nat)} {data : ByteArray}
    {entries : List (Nat × Nat)} {os : Xref.ObjStm.ObjStm}
    (h : Xref.ObjStm.mkObjStm first ext data entries = .ok os) : os.data = data := by
  unfold Xref.ObjStm.mkObjStm at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- **The data of a decoded object stream is within the per-stream cap** of the limits it was
decoded under. -/
theorem decodeObjStm_data_le {limits : Limits} {st : SafePdf.Stream} {os : Xref.ObjStm.ObjStm}
    (h : Xref.ObjStm.decodeObjStm limits st = .ok os) :
    os.data.size ≤ limits.maxDecodedStreamBytes := by
  unfold Xref.ObjStm.decodeObjStm at h
  split at h
  · split at h
    · cases h
    · rename_i data hd
      split at h
      · split at h
        · cases h
        · rw [mkObjStm_data h]
          exact Xref.ObjStm.decodeData_size_le hd
      · cases h
  all_goals cases h

/-- **A decoded container is within the decode limits** (task 13.57): its data within the
per-stream cap, its header within the member count `maxObjects`. -/
theorem containerOf_le {file : OpenDoc} {limits : Limits} {c : Nat} {x : Xref.ObjStm.ObjStmIx}
    (h : containerOf file limits c = .ok x) :
    x.os.data.size ≤ limits.maxDecodedStreamBytes ∧ x.arr.size ≤ limits.maxObjects := by
  unfold containerOf at h
  split at h
  · unfold Xref.ObjStm.containerDecode at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i st _
            cases hd : Xref.ObjStm.decodeObjStm limits st with
            | error e => rw [hd] at h; cases h
            | ok os =>
              rw [hd] at h
              simp only [Except.map, Except.ok.injEq] at h
              subst h
              refine ⟨decodeObjStm_data_le hd, ?_⟩
              simp only [Xref.ObjStm.ObjStmIx.of, List.size_toArray]
              exact Xref.ObjStm.decodeObjStm_count_le hd
      · cases h
  · cases h

/-- **A container decoded under its share fits it** (task 13.57): a decode under
`shareLimits limits n` costs (`objStmCost`: decoded data plus `objStmEntryCost` per header
entry) at most the share `maxDecodedTotalBytes / n`. -/
theorem objStmCost_le_share {file : OpenDoc} {limits : Limits} {n c : Nat}
    {x : Xref.ObjStm.ObjStmIx} (h : containerOf file (shareLimits limits n) c = .ok x) :
    objStmCost x ≤ limits.maxDecodedTotalBytes / n := by
  obtain ⟨hd, ha⟩ := containerOf_le h
  simp only [shareLimits] at hd ha
  have hd' := Nat.le_trans hd (Nat.min_le_right _ _)
  have ha' := Nat.le_trans ha (Nat.min_le_right _ _)
  unfold objStmCost
  unfold objStmEntryCost at hd' ⊢
  generalize limits.maxDecodedTotalBytes / n = s at hd' ha' ⊢
  have : 128 * (s / 512) ≤ s := by omega
  have := Nat.mul_le_mul_left 128 ha'
  omega

/-- The document's table of containers **decoded under their share** (task 13.57), for the
viewer paths (`Doc.getObjectV`): as `objStmTable` (lazily decoded, each of the `N` containers
kept if it fits `maxCachedObjStmBytes / N`), but each decoded under `shareLimits limits N`. -/
def objStmTableS (file : OpenDoc) (limits : Limits) :
    Std.TreeMap Nat (Thunk ObjStmSlot) compare :=
  let ks := objStmKeys file
  let share := limits.maxCachedObjStmBytes / ks.size
  let dl := shareLimits limits ks.size
  ks.map fun c _ => Thunk.mk fun _ => admitSlot share (containerOf file dl c)

/-- **The shared table holds at most the cap** (task 13.57). -/
theorem objStmTableS_held_le (file : OpenDoc) (limits : Limits) :
    objStmHeld (objStmTableS file limits) ≤ limits.maxCachedObjStmBytes := by
  unfold objStmHeld objStmTableS
  simp only [Std.TreeMap.toList_map, List.map_map]
  refine Nat.le_trans (sum_map_le_length_mul _
    (limits.maxCachedObjStmBytes / (objStmKeys file).size) _ ?_) ?_
  · intro a _
    simp only [Function.comp_def, thunk_get_mk]
    exact slotCost_admitSlot_le _ _
  · rw [Std.TreeMap.length_toList]
    exact Nat.mul_div_le _ _

/-- Every slot of the shared table is a container decoded under its share. -/
theorem objStmTableS_get (file : OpenDoc) (limits : Limits) (c : Nat) (t : Thunk ObjStmSlot)
    (ht : (objStmTableS file limits)[c]? = some t) :
    ∃ s, t.get = admitSlot s (containerOf file (shareLimits limits (objStmCount file)) c) := by
  unfold objStmTableS at ht
  simp only [Std.TreeMap.getElem?_map] at ht
  cases hk : (objStmKeys file)[c]? with
  | none => simp [hk] at ht
  | some u =>
    simp only [hk, Option.map_some, Option.some.injEq] at ht
    subst ht
    exact ⟨_, thunk_get_mk _⟩

/-- The shared table has one slot per container. -/
theorem objStmTableS_size (file : OpenDoc) (limits : Limits) :
    (objStmTableS file limits).size = objStmCount file := by
  unfold objStmTableS objStmCount
  exact Std.TreeMap.size_map

/-! ### The call window (task 13.53)

A container over its share of the document's cache was decoded again at every fetch, so `n`
fetches from it cost `n` decodes of the whole container (13.25's quadratic, back for that
container). A **window** is a second table of slots made for one call (a page's text, a render,
an annotation listing): it gives each of the `N` containers an equal share of the call's
decode budget `Limits.maxDecodedTotalBytes / N` (16 times the document share at the defaults)
and keeps a decode that fits it for as long as the call holds the window, so every later fetch
of the call from that container reuses it. The window is made by `Doc.withWindow` at the start
of a call (`Text.docSource`, `Text.extractDocPage`, `Annot.extractDocPageAnnots`,
`Raster.Glyph.renderDocPagePartial`, `Api.pageAnnotations`, `Nav.pageLinks`, `Nav.outline`,
`Nav.labelTable`) and freed with it; the document itself holds an empty window. Since task
13.57 `Doc.withWindow` keeps a window already opened (`ObjStmWin.fresh`), so the nested entry
points of one call share the outermost one's window, and the window has a second table for the
viewer paths (`ObjStmWin.tblS`: containers decoded under their share, `windowTableS`), in which
no container is over its share (`windowTableS_kept`). It is kept in a `Squash`, so a document
with a window **is** the document (`Doc.withWindow_eq`): every result and every theorem about a
document holds unchanged for the windowed one. Its slots hold at most the call's decode budget
(`ObjStmWin.held_le`, `ObjStmWin.over_held_le`). -/

/-- The slots of a call window over the containers `keys` (task 13.53): each a lazily decoded
slot under the equal share `limits.maxDecodedTotalBytes / N` of the `N` keys. -/
def windowTable (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) :
    Std.TreeMap Nat (Thunk ObjStmSlot) compare :=
  let share := limits.maxDecodedTotalBytes / keys.size
  keys.map fun c _ => Thunk.mk fun _ => admitSlot share (containerOf file limits c)

/-- **A window table holds at most the call's decode budget**, counting every container as
decoded. -/
theorem windowTable_held_le (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) :
    objStmHeld (windowTable file limits keys) ≤ limits.maxDecodedTotalBytes := by
  unfold objStmHeld windowTable
  simp only [Std.TreeMap.toList_map, List.map_map]
  refine Nat.le_trans (sum_map_le_length_mul _
    (limits.maxDecodedTotalBytes / keys.size) _ ?_) ?_
  · intro a _
    simp only [Function.comp_def, thunk_get_mk]
    exact slotCost_admitSlot_le _ _
  · rw [Std.TreeMap.length_toList]
    exact Nat.mul_div_le _ _

/-- Every slot of a window table is made from the container stage. -/
theorem windowTable_get (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) (c : Nat) (t : Thunk ObjStmSlot)
    (ht : (windowTable file limits keys)[c]? = some t) :
    ∃ s, t.get = admitSlot s (containerOf file limits c) := by
  unfold windowTable at ht
  simp only [Std.TreeMap.getElem?_map] at ht
  cases hk : keys[c]? with
  | none => simp [hk] at ht
  | some u =>
    simp only [hk, Option.map_some, Option.some.injEq] at ht
    subst ht
    exact ⟨_, thunk_get_mk _⟩

/-- The slots of a call window for the viewer paths (task 13.57): as `windowTable`, each of
the `N` keys under the share `limits.maxDecodedTotalBytes / N`, but decoded under that share
(`shareLimits limits N`), so that every decode fits its slot (`windowTableS_kept`). -/
def windowTableS (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) :
    Std.TreeMap Nat (Thunk ObjStmSlot) compare :=
  let share := limits.maxDecodedTotalBytes / keys.size
  let dl := shareLimits limits keys.size
  keys.map fun c _ => Thunk.mk fun _ => admitSlot share (containerOf file dl c)

/-- **A shared window table holds at most the call's decode budget** (task 13.57). -/
theorem windowTableS_held_le (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) :
    objStmHeld (windowTableS file limits keys) ≤ limits.maxDecodedTotalBytes := by
  unfold objStmHeld windowTableS
  simp only [Std.TreeMap.toList_map, List.map_map]
  refine Nat.le_trans (sum_map_le_length_mul _
    (limits.maxDecodedTotalBytes / keys.size) _ ?_) ?_
  · intro a _
    simp only [Function.comp_def, thunk_get_mk]
    exact slotCost_admitSlot_le _ _
  · rw [Std.TreeMap.length_toList]
    exact Nat.mul_div_le _ _

/-- Every slot of a shared window table is a container decoded under its share. -/
theorem windowTableS_get (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) (c : Nat) (t : Thunk ObjStmSlot)
    (ht : (windowTableS file limits keys)[c]? = some t) :
    t.get = admitSlot (limits.maxDecodedTotalBytes / keys.size)
      (containerOf file (shareLimits limits keys.size) c) := by
  unfold windowTableS at ht
  simp only [Std.TreeMap.getElem?_map] at ht
  cases hk : keys[c]? with
  | none => simp [hk] at ht
  | some u =>
    simp only [hk, Option.map_some, Option.some.injEq] at ht
    subst ht
    exact thunk_get_mk _

/-- **A shared window keeps every decode** (task 13.57): no slot of a shared window table is
over its share (`.ok none`), so a fetch through it never decodes its container again; each
slot holds the decode or its error. -/
theorem windowTableS_kept (file : OpenDoc) (limits : Limits)
    (keys : Std.TreeMap Nat (Thunk ObjStmSlot) compare) (c : Nat) (t : Thunk ObjStmSlot)
    (ht : (windowTableS file limits keys)[c]? = some t) : t.get ≠ .ok none := by
  rw [windowTableS_get file limits keys c t ht]
  cases hx : containerOf file (shareLimits limits keys.size) c with
  | error e => simp [admitSlot]
  | ok x =>
    have hc := objStmCost_le_share hx
    simp [admitSlot, hc]

/-- **A call window** (task 13.53) over the containers of `file`, for fetches under `limits`:
slots tied to `containerOf` (`h`) that hold at most the call's decode budget
`limits.maxDecodedTotalBytes` (`held_le`); since task 13.57 also the slots of the viewer paths,
decoded under their share (`tblS`, `kS`, `hS`, `heldS_le`), and whether it was opened for a
call (`fresh`). -/
structure ObjStmWin (file : OpenDoc) (limits : Limits) where
  /-- The window's slots, built on the first fetch through the window. -/
  tbl : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)
  /-- Every slot is made from the container stage. -/
  h : ∀ c t, tbl.get[c]? = some t → ∃ s, t.get = admitSlot s (containerOf file limits c)
  /-- The slots hold at most the call's decode budget, counting every container as decoded. -/
  held_le : objStmHeld tbl.get ≤ limits.maxDecodedTotalBytes
  /-- `true` for a window opened for a call (`ObjStmWin.over`), `false` for the empty window a
  document holds between calls; `ObjStmIdx.withWindow` keeps a fresh window (task 13.57). -/
  fresh : Bool
  /-- The viewer paths' slots (task 13.57), built on the first fetch through them. -/
  tblS : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)
  /-- The container count the viewer paths' slots were decoded for (`shareLimits`). -/
  kS : Thunk Nat
  /-- Every viewer slot is a container decoded under `shareLimits limits kS`. -/
  hS : ∀ c t, tblS.get[c]? = some t →
    ∃ s, t.get = admitSlot s (containerOf file (shareLimits limits kS.get) c)
  /-- The viewer slots hold at most the call's decode budget. -/
  heldS_le : objStmHeld tblS.get ≤ limits.maxDecodedTotalBytes

/-- The window of one call over the containers `keys` (the keys of the document's table): its
slots are made on the first fetch through it (`windowTable`, `windowTableS`). -/
def ObjStmWin.over (file : OpenDoc) (limits : Limits)
    (keys : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)) : ObjStmWin file limits :=
  ⟨Thunk.mk fun _ => windowTable file limits keys.get,
    fun c t ht => windowTable_get file limits keys.get c t (by rwa [thunk_get_mk] at ht),
    by rw [thunk_get_mk]; exact windowTable_held_le file limits keys.get,
    true,
    Thunk.mk fun _ => windowTableS file limits keys.get,
    Thunk.mk fun _ => keys.get.size,
    fun c t ht => ⟨_, by
      rw [thunk_get_mk]
      exact windowTableS_get file limits keys.get c t (by rwa [thunk_get_mk] at ht)⟩,
    by rw [thunk_get_mk]; exact windowTableS_held_le file limits keys.get⟩

/-- The empty window (the one a document holds between calls): a window over no container, so
a fetch from a container over its document share decodes it again. Not fresh, so the next call
opens its own (`ObjStmIdx.withWindow`). -/
def ObjStmWin.empty (file : OpenDoc) (limits : Limits) : ObjStmWin file limits :=
  { ObjStmWin.over file limits (Thunk.mk fun _ => ∅) with fresh := false }

/-- **A call window holds at most the call's decode budget** (task 13.53): the bytes the
slots of `ObjStmWin.over` keep for one call — counting every container as decoded, decoded
data plus `objStmEntryCost` per header entry — are at most `limits.maxDecodedTotalBytes`. -/
theorem ObjStmWin.over_held_le (file : OpenDoc) (limits : Limits)
    (keys : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)) :
    objStmHeld (ObjStmWin.over file limits keys).tbl.get ≤ limits.maxDecodedTotalBytes :=
  (ObjStmWin.over file limits keys).held_le

/-- The decode of container `c` through the window: its slot (kept, failed, or over its share
and decoded again), else the container stage. -/
def ObjStmWin.dec {file : OpenDoc} {limits : Limits} (w : ObjStmWin file limits) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match w.tbl.get[c]? with
  | some t => slotDec t.get fun _ => containerOf file limits c
  | none => containerOf file limits c

/-- **Decoding through a window is the container stage**, for every window. -/
theorem ObjStmWin.dec_eq {file : OpenDoc} {limits : Limits} (w : ObjStmWin file limits)
    (c : Nat) : w.dec c = containerOf file limits c := by
  unfold ObjStmWin.dec
  split
  · rename_i t ht
    obtain ⟨s, hs⟩ := w.h c t ht
    rw [hs]
    exact slotDec_admitSlot s _ _ rfl
  · rfl

/-- The decode of container `c` through the window's viewer slots (task 13.57): the kept
decode or its error, else (never, for a window opened by `ObjStmWin.over`:
`ObjStmWin.over_decodes`) the container decoded under `shareLimits limits kS`. -/
def ObjStmWin.decS {file : OpenDoc} {limits : Limits} (w : ObjStmWin file limits) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match w.tblS.get[c]? with
  | some t => slotDec t.get fun _ => containerOf file (shareLimits limits w.kS.get) c
  | none => containerOf file (shareLimits limits w.kS.get) c

/-- **Decoding through the viewer slots is the container decoded under its share.** -/
theorem ObjStmWin.decS_eq {file : OpenDoc} {limits : Limits} (w : ObjStmWin file limits)
    (c : Nat) : w.decS c = containerOf file (shareLimits limits w.kS.get) c := by
  unfold ObjStmWin.decS
  split
  · rename_i t ht
    obtain ⟨s, hs⟩ := w.hS c t ht
    rw [hs]
    exact slotDec_admitSlot s _ _ rfl
  · rfl

/-- **A call's decodes stay within its budget** (task 13.57): in the window a call opens
(`ObjStmWin.over`), (1) no viewer slot is over its share, so each of the `N` containers is
decoded at most once in the call (its slot keeps the decode or its error, `windowTableS_kept`);
(2) a decode outputs at most the per-stream cap of `shareLimits limits N` (every filter stage
is held to it, `Filter.decodeBytes_size_le`; here the data of a successful decode); (3) `N`
times that cap is at most `limits.maxDecodedTotalBytes`. So the bytes a call decodes from object
streams are within its decode budget, not only the bytes it holds (`over_held_le`). -/
theorem ObjStmWin.over_decodes (file : OpenDoc) (limits : Limits)
    (keys : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)) :
    (∀ (c : Nat) (t : Thunk ObjStmSlot),
      (ObjStmWin.over file limits keys).tblS.get[c]? = some t → t.get ≠ .ok none) ∧
    (∀ c x, containerOf file (shareLimits limits (ObjStmWin.over file limits keys).kS.get) c =
        .ok x →
      x.os.data.size ≤
        (shareLimits limits (ObjStmWin.over file limits keys).kS.get).maxDecodedStreamBytes) ∧
    (ObjStmWin.over file limits keys).kS.get *
        (shareLimits limits (ObjStmWin.over file limits keys).kS.get).maxDecodedStreamBytes ≤
      limits.maxDecodedTotalBytes :=
  ⟨fun c t ht => windowTableS_kept file limits keys.get c t ht,
    fun _ _ hx => (containerOf_le hx).1,
    shareLimits_mul_le limits _⟩

/-- **The viewer slots of a call window hold at most the call's decode budget** (task
13.57). -/
theorem ObjStmWin.over_heldS_le (file : OpenDoc) (limits : Limits)
    (keys : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)) :
    objStmHeld (ObjStmWin.over file limits keys).tblS.get ≤ limits.maxDecodedTotalBytes :=
  (ObjStmWin.over file limits keys).heldS_le

/-- The decoded containers of a document, for the limits it was opened with. `h` ties every
slot to `containerOf` (the uncached container stage); `held_le` bounds the bytes the slots hold
by `Limits.maxCachedObjStmBytes` (task 13.43). -/
structure ObjStmIdx (file : OpenDoc) where
  /-- The limits the table was built under (the decode depends on them). -/
  limits : Limits
  /-- The lazily decoded containers. -/
  tbl : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)
  /-- Every slot is made from the container stage. -/
  h : ∀ c t, tbl.get[c]? = some t → ∃ s, t.get = admitSlot s (containerOf file limits c)
  /-- The slots hold at most the cap, counting every container as decoded. -/
  held_le : objStmHeld tbl.get ≤ limits.maxCachedObjStmBytes
  /-- The containers decoded under their share, for the viewer paths (task 13.57,
  `objStmTableS`). -/
  tblS : Thunk (Std.TreeMap Nat (Thunk ObjStmSlot) compare)
  /-- Every viewer slot is a container decoded under its share. -/
  hS : ∀ c t, tblS.get[c]? = some t →
    ∃ s, t.get = admitSlot s (containerOf file (shareLimits limits (objStmCount file)) c)
  /-- The viewer slots hold at most the cap. -/
  heldS_le : objStmHeld tblS.get ≤ limits.maxCachedObjStmBytes
  /-- One viewer slot per container (so the table's size is the container count). -/
  sizeS : tblS.get.size = objStmCount file
  /-- The window of the current call (task 13.53): empty in a document between calls, fresh
  in the copy a call makes with `Doc.withWindow`. A `Squash`, so it never tells two indexes
  apart (`ObjStmIdx.withWindow_eq`). -/
  win : Squash (ObjStmWin file limits)
  /-- The cost hints of the slots (task 13.66, `hintsOf`): read from the same decodes as `tbl`.
  Only a hint for the cached fetch (`ObjStmIdx.overDec`); no result depends on it. -/
  hints : Thunk (Std.TreeMap Nat (Thunk Nat) compare)

/-- The container table of a file from the table of pairs `ps` (`objStmPairs`, task 13.66):
the slots and the cost hints read the same pairs, so a hint costs no decode of its own. Not
inlined, so that `ps` is one thunk shared by both (13.28). -/
@[noinline] def ObjStmIdx.ofPairs (limits : Limits) (file : OpenDoc)
    (ps : Thunk (Std.TreeMap Nat (Thunk (ObjStmSlot × Nat)) compare))
    (hps : ps.get = objStmPairs file limits) : ObjStmIdx file :=
  ⟨limits, Thunk.mk fun _ => slotsOf ps.get,
    fun c t ht => objStmTable_get file limits c t (by rwa [thunk_get_mk, hps] at ht),
    by rw [thunk_get_mk, hps]; exact objStmTable_held_le file limits,
    Thunk.mk fun _ => objStmTableS file limits,
    fun c t ht => objStmTableS_get file limits c t (by rwa [thunk_get_mk] at ht),
    by rw [thunk_get_mk]; exact objStmTableS_held_le file limits,
    by rw [thunk_get_mk]; exact objStmTableS_size file limits,
    Squash.mk (ObjStmWin.empty file limits),
    Thunk.mk fun _ => hintsOf ps.get⟩

/-- The container table of a file, built on the first compressed fetch, with an empty
window. -/
def ObjStmIdx.of (limits : Limits) (file : OpenDoc) : ObjStmIdx file :=
  ObjStmIdx.ofPairs limits file (Thunk.mk fun _ => objStmPairs file limits) (thunk_get_mk _)

/-- The decode of container `c` through the index's window (task 13.53). The window is read
through `Quot.lift`, which is sound because every window decodes as the container stage
(`ObjStmWin.dec_eq`). -/
def ObjStmIdx.winDec {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  Quot.lift (fun w : ObjStmWin file idx.limits => w.dec c)
    (fun a b _ => by rw [a.dec_eq, b.dec_eq]) idx.win

/-- **The window's decode is the container stage.** -/
theorem ObjStmIdx.winDec_eq {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    idx.winDec c = containerOf file idx.limits c :=
  Quot.inductionOn (motive := fun q =>
      Quot.lift (fun w : ObjStmWin file idx.limits => w.dec c)
        (fun a b _ => by rw [a.dec_eq, b.dec_eq]) q = containerOf file idx.limits c)
    idx.win fun w => w.dec_eq c

/-- The decode of container `c` under its share through the index's window (task 13.57): the
window's viewer slots when they were made for this file's container count, else the container
decoded under its share. Read through `Quot.lift`, sound because both are that decode
(`ObjStmWin.decS_eq`). -/
def ObjStmIdx.winDecS {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  Quot.lift (fun w : ObjStmWin file idx.limits =>
      if w.kS.get = idx.tblS.get.size then w.decS c
      else containerOf file (shareLimits idx.limits idx.tblS.get.size) c)
    (fun a b _ => by
      have e : ∀ w : ObjStmWin file idx.limits,
          (if w.kS.get = idx.tblS.get.size then w.decS c
            else containerOf file (shareLimits idx.limits idx.tblS.get.size) c) =
          containerOf file (shareLimits idx.limits idx.tblS.get.size) c := fun w => by
        split
        · rename_i hk; rw [w.decS_eq, hk]
        · rfl
      rw [e a, e b]) idx.win

/-- **The window's decode under the share is the container decoded under its share.** -/
theorem ObjStmIdx.winDecS_eq {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    idx.winDecS c = containerOf file (shareLimits idx.limits (objStmCount file)) c := by
  unfold ObjStmIdx.winDecS
  rw [← idx.sizeS]
  generalize idx.win = q
  induction q using Quot.ind with
  | mk w =>
    show (if w.kS.get = idx.tblS.get.size then w.decS c
      else containerOf file (shareLimits idx.limits idx.tblS.get.size) c) = _
    split
    · rename_i hk; rw [w.decS_eq, hk]
    · rfl

/-- The index for one call given the window it holds (task 13.57): itself when that window
was opened for a call (`fresh`), else with a fresh window over the containers of the index's
table (`ObjStmWin.over`, each container with its share of `limits.maxDecodedTotalBytes`). -/
def ObjStmIdx.renew {file : OpenDoc} (idx : ObjStmIdx file) (w : ObjStmWin file idx.limits) :
    ObjStmIdx file :=
  if w.fresh then idx else { idx with win := Squash.mk (ObjStmWin.over file idx.limits idx.tbl) }

/-- `renew` does not change the index (the window lives in a `Squash`). -/
theorem ObjStmIdx.renew_eq {file : OpenDoc} (idx : ObjStmIdx file)
    (w : ObjStmWin file idx.limits) : idx.renew w = idx := by
  unfold ObjStmIdx.renew
  split
  · rfl
  · cases idx with
    | mk limits tbl h held_le tblS hS heldS_le sizeS win hints =>
      simp only
      congr 1
      exact Subsingleton.elim _ _

/-- The index with a window for one call (task 13.53): its slots cover the containers of the
index's table, each with its share of `limits.maxDecodedTotalBytes`. Since task 13.57 a window
already opened for a call is kept (`ObjStmIdx.renew`), so the nested entry points of one call
(a render runs the text extraction, the annotation pass and several resource loaders) share
the window of the outermost one. -/
def ObjStmIdx.withWindow {file : OpenDoc} (idx : ObjStmIdx file) : ObjStmIdx file :=
  Quot.lift idx.renew (fun a b _ => by rw [idx.renew_eq a, idx.renew_eq b]) idx.win

/-- **A fresh window does not change the index** (it lives in a `Squash`). -/
theorem ObjStmIdx.withWindow_eq {file : OpenDoc} (idx : ObjStmIdx file) :
    idx.withWindow = idx := by
  unfold ObjStmIdx.withWindow
  generalize idx.win = q
  induction q using Quot.ind with
  | mk w => exact idx.renew_eq w

/-- Whether container `c` is known to be over its share of a call window (task 13.66): its
cost hint (the cost of the document slot's decode, `hintsOf`) is above the window share
`limits.maxDecodedTotalBytes / N` of the `N` containers of the table (`windowTable` over the
index's table, `ObjStmIdx.renew`). Read only after the document slot was forced and found over
its share, so the hint is already computed. -/
def ObjStmIdx.overWin {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) : Bool :=
  match idx.hints.get[c]? with
  | some h => decide (idx.limits.maxDecodedTotalBytes / idx.tbl.get.size < h.get)
  | none => false

/-- The decode of a container over its document share (task 13.66): the container stage itself
when it is known to be over its window share too (`overWin`: the window would decode it only to
drop it), else through the call window (`winDec`). -/
def ObjStmIdx.overDec {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  if idx.overWin c then containerOf file idx.limits c else idx.winDec c

/-- **The decode of a container over its document share is the container stage.** -/
theorem ObjStmIdx.overDec_eq {file : OpenDoc} (idx : ObjStmIdx file) (c : Nat) :
    idx.overDec c = containerOf file idx.limits c := by
  unfold ObjStmIdx.overDec
  split
  · rfl
  · exact idx.winDec_eq c

/-- **Debug accessor** (task 13.43, tests only): the bytes the cache holds once every container
is decoded. Forces every container decode. -/
def ObjStmIdx.heldBytes {file : OpenDoc} (idx : ObjStmIdx file) : Nat :=
  objStmHeld idx.tbl.get

/-- **Debug accessor** (task 13.43, tests only): the numbers of containers kept, over their
share (not kept) and failed, once every container is decoded. Forces every container decode. -/
def ObjStmIdx.slotCounts {file : OpenDoc} (idx : ObjStmIdx file) : Nat × Nat × Nat :=
  idx.tbl.get.foldl (fun (k, o, e) _ t =>
    match t.get with
    | .ok (some _) => (k + 1, o, e)
    | .ok none => (k, o + 1, e)
    | .error _ => (k, o, e + 1)) (0, 0, 0)

/-- **Debug accessor** (task 13.57, tests only): `slotCounts` of the viewer slots (containers
decoded under their share). Forces every container decode. -/
def ObjStmIdx.slotCountsS {file : OpenDoc} (idx : ObjStmIdx file) : Nat × Nat × Nat :=
  idx.tblS.get.foldl (fun (k, o, e) _ t =>
    match t.get with
    | .ok (some _) => (k + 1, o, e)
    | .ok none => (k, o + 1, e)
    | .error _ => (k, o, e + 1)) (0, 0, 0)

/-- An opened document with its page tree flattened. -/
structure Doc where
  /-- The opened file. -/
  file : OpenDoc
  /-- The catalog dictionary (§7.7.2). -/
  catalog : Dict
  /-- The ordered index of the catalog's `/Dests` dictionary (task 13.24). -/
  dests : DestsIdx file catalog
  /-- The decoded object streams (task 13.25), at most `Limits.maxCachedObjStmBytes` of them
  (task 13.43, `Doc.objs_held_le`), and the window of the current call (task 13.53,
  `Doc.withWindow`). -/
  objs : ObjStmIdx file
  /-- The root `/Pages` reference. -/
  pagesRef : Nat × Nat
  /-- The pages, in document order. -/
  pages : Array Page
  /-- The root's `/Count`, if it is an integer (advisory, rule W7). -/
  declaredCount : Option Int
  /-- Dangling `/Kids` references skipped (rule W3). -/
  skippedKids : Nat

/-- The decoder of container `c` for fetches under `limits`: the decode through its slot
(`slotDec`: kept, failed, or over its share and then decoded through the call window
`ObjStmIdx.winDec`, task 13.53) when `limits` are the limits of the index, else the container
stage itself. Since task 13.66 a container whose document slot's decode is also over its share
of the call window (`ObjStmIdx.overWin`, from the slot's cost hint) is decoded by the container
stage directly (`ObjStmIdx.overDec`): the first fetch from it decodes it twice (document slot,
fetch), not three times (document slot, window slot, fetch), and every later call's first fetch
once, not twice. -/
def Doc.containerDec (doc : Doc) (limits : Limits) (c : Nat) (_off : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match doc.objs.tbl.get[c]? with
  | some t =>
    if limits = doc.objs.limits then slotDec t.get fun _ => doc.objs.overDec c
    else containerOf doc.file limits c
  | none => containerOf doc.file limits c

/-- **Cached object fetch** (task 13.25): `OpenDoc.getObject` on the document's file, where a
member of an object stream reuses the container's decode, made once per container
(`Doc.getObjectC_eq`). Everything else is `getObject`. -/
def Doc.getObjectC (doc : Doc) (limits : Limits) (num gen : Nat) :
    Except Error IndirectBody :=
  match doc.file.lookup num with
  | some (.compressed _ _) =>
    if gen = 0 then
      (Xref.ObjStm.fetchCompressedVia doc.file.lookup limits (doc.containerDec limits) num).map
        IndirectBody.obj
    else .ok Core.Open.nullBody
  | _ => doc.file.getObject limits num gen

/-- **The cached fetch is the uncached one**, for every document, limits, object and
generation. -/
theorem Doc.getObjectC_eq (doc : Doc) (limits : Limits) (num gen : Nat) :
    doc.getObjectC limits num gen = doc.file.getObject limits num gen := by
  unfold Doc.getObjectC
  rcases hl : doc.file.lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  by_cases hg : gen = 0
  · simp only [hg, ↓reduceIte]
    unfold OpenDoc.getObject OpenDoc.getObjectTrace
    rw [hl]
    simp only [↓reduceIte]
    refine congrArg (Except.map IndirectBody.obj)
      (Xref.ObjStm.fetchCompressedVia_eq doc.file.pre doc.file.lookup limits doc.file.bytes
        doc.file.objectCount num (doc.containerDec limits) ?_)
    intro c off g hc
    unfold Doc.containerDec
    cases ht : doc.objs.tbl.get[c]? with
    | none => simp only [containerOf, hc]
    | some t =>
      simp only
      split
      · rename_i hlim
        subst hlim
        obtain ⟨s, hs⟩ := doc.objs.h c t ht
        rw [hs, slotDec_admitSlot s (fun _ => doc.objs.overDec c) _ (doc.objs.overDec_eq c)]
        simp only [containerOf, hc]
      · simp only [containerOf, hc]
  · simp only [hg, ↓reduceIte]
    unfold OpenDoc.getObject OpenDoc.getObjectTrace
    rw [hl]
    simp only [hg, ↓reduceIte]

/-- `resolve` on the document's file with the cached fetch `Doc.getObjectC`. -/
def Doc.resolveC (doc : Doc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .ref n g =>
    match doc.getObjectC limits n g with
    | .error e => .error e
    | .ok (.obj o) => .ok o
    | .ok (.stream _) => .ok .null
  | o => .ok o

/-- `resolveC` is `resolve` on the file. -/
theorem Doc.resolveC_eq (doc : Doc) (limits : Limits) (o : PdfObject) :
    doc.resolveC limits o = resolve doc.file limits o := by
  cases o <;> simp only [Doc.resolveC, resolve, Doc.getObjectC_eq]

/-- The decoder of container `c` for the viewer paths (task 13.57), under its share: the decode
through its viewer slot (`slotDec`: kept, failed, or over the document share and then decoded
through the call window's viewer slots `ObjStmIdx.winDecS`) when `limits` are the limits of the
index, else the container decoded under its share. -/
def Doc.containerDecS (doc : Doc) (limits : Limits) (c : Nat) (_off : Nat) :
    Except Error Xref.ObjStm.ObjStmIx :=
  match doc.objs.tblS.get[c]? with
  | some t =>
    if limits = doc.objs.limits then slotDec t.get fun _ => doc.objs.winDecS c
    else containerOf doc.file (shareLimits limits doc.objs.tblS.get.size) c
  | none => containerOf doc.file (shareLimits limits doc.objs.tblS.get.size) c

/-- **Object fetch of the viewer paths** (task 13.57): `getObjectShared` (an object-stream
member is read from its container decoded under its share of a call's decode budget), through
the document's viewer slots and the call window (`Doc.getObjectV_eq`). Navigation, text,
rendering and annotations fetch with it. -/
def Doc.getObjectV (doc : Doc) (limits : Limits) (num gen : Nat) :
    Except Error IndirectBody :=
  match doc.file.lookup num with
  | some (.compressed _ _) =>
    if gen = 0 then
      (Xref.ObjStm.fetchCompressedVia doc.file.lookup (shareLimits limits doc.objs.tblS.get.size)
        (doc.containerDecS limits) num).map IndirectBody.obj
    else .ok Core.Open.nullBody
  | _ => doc.file.getObject limits num gen

/-- **The viewer fetch is its specification** `getObjectShared`, for every document, limits,
object and generation, whatever window the document holds. -/
theorem Doc.getObjectV_eq (doc : Doc) (limits : Limits) (num gen : Nat) :
    doc.getObjectV limits num gen = getObjectShared doc.file limits num gen := by
  unfold Doc.getObjectV getObjectShared
  rw [doc.objs.sizeS]
  rcases hl : doc.file.lookup num with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨c, idx⟩)
  all_goals simp only
  by_cases hg : gen = 0
  · simp only [hg, ↓reduceIte]
    unfold OpenDoc.getObject OpenDoc.getObjectTrace
    rw [hl]
    simp only [↓reduceIte]
    refine congrArg (Except.map IndirectBody.obj)
      (Xref.ObjStm.fetchCompressedVia_eq doc.file.pre doc.file.lookup _ doc.file.bytes
        doc.file.objectCount num (doc.containerDecS limits) ?_)
    intro c off g hc
    unfold Doc.containerDecS
    rw [doc.objs.sizeS]
    cases ht : doc.objs.tblS.get[c]? with
    | none => simp only [containerOf, hc]
    | some t =>
      simp only
      split
      · rename_i hlim
        subst hlim
        obtain ⟨s, hs⟩ := doc.objs.hS c t ht
        rw [hs, slotDec_admitSlot s (fun _ => doc.objs.winDecS c) _ (doc.objs.winDecS_eq c)]
        simp only [containerOf, hc]
      · simp only [containerOf, hc]
  · simp only [hg, ↓reduceIte]
    unfold OpenDoc.getObject OpenDoc.getObjectTrace
    rw [hl]
    simp only [hg, ↓reduceIte]

/-- `resolve` with the viewer fetch `Doc.getObjectV` (task 13.57). -/
def Doc.resolveV (doc : Doc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .ref n g =>
    match doc.getObjectV limits n g with
    | .error e => .error e
    | .ok (.obj o) => .ok o
    | .ok (.stream _) => .ok .null
  | o => .ok o

/-- `resolveV` is `resolveShared` on the file. -/
theorem Doc.resolveV_eq (doc : Doc) (limits : Limits) (o : PdfObject) :
    doc.resolveV limits o = resolveShared doc.file limits o := by
  cases o <;> simp only [Doc.resolveV, resolveShared, Doc.getObjectV_eq]

/-- **The viewer slots of the document are bounded** (task 13.57): at most the
`maxCachedObjStmBytes` of the limits it was opened with, as the plain cache
(`Doc.objs_held_le`). -/
theorem Doc.objsS_held_le (doc : Doc) :
    objStmHeld doc.objs.tblS.get ≤ doc.objs.limits.maxCachedObjStmBytes :=
  doc.objs.heldS_le

/-- **The container cache is bounded** (task 13.43): for every document, the bytes its cache of
decoded object streams holds — counting every container as decoded, decoded data plus
`objStmEntryCost` per header entry — are at most the `maxCachedObjStmBytes` of the limits it
was opened with. -/
theorem Doc.objs_held_le (doc : Doc) :
    objStmHeld doc.objs.tbl.get ≤ doc.objs.limits.maxCachedObjStmBytes :=
  doc.objs.held_le

/-- **The document for one call** (task 13.53): `doc` with a fresh call window
(`ObjStmIdx.withWindow`), so that within the call a container over its document share is
decoded once into the window (if it fits its share of `Limits.maxDecodedTotalBytes`) instead of
once per fetch. Equal to `doc` (`Doc.withWindow_eq`). A call makes it once, uses it for all its
fetches, and drops it at the end, which frees the window. -/
def Doc.withWindow (doc : Doc) : Doc :=
  { doc with objs := doc.objs.withWindow }

/-- **A call window changes nothing** (task 13.53): the windowed document is the document, so
every function of a document gives the same result on it and every theorem carries over. -/
theorem Doc.withWindow_eq (doc : Doc) : doc.withWindow = doc := by
  cases doc
  simp only [Doc.withWindow, ObjStmIdx.withWindow_eq]

/-- **The bytes a call keeps decoded stay within its budget** (task 13.53): during a call on
`doc.withWindow`, the decoded object streams held — the document's cache and the call's window,
each counting every container as decoded (decoded data plus `objStmEntryCost` per header entry)
— are at most `maxCachedObjStmBytes + maxDecodedTotalBytes` of the document's limits, the
window's part at most the call's decode budget `maxDecodedTotalBytes`. -/
theorem Doc.withWindow_held_le (doc : Doc) :
    objStmHeld doc.objs.tbl.get +
        objStmHeld (ObjStmWin.over doc.file doc.objs.limits doc.objs.tbl).tbl.get ≤
      doc.objs.limits.maxCachedObjStmBytes + doc.objs.limits.maxDecodedTotalBytes :=
  Nat.add_le_add doc.objs.held_le (ObjStmWin.over_held_le _ _ _)

/-- **The bytes a call decodes from object streams stay within its decode budget** (task
13.57), for the window a call on `doc.withWindow` opens over the `N` containers of the
document: no viewer slot is over its share, so each container is decoded at most once in the
call; a decode outputs at most the per-stream cap of `shareLimits` for `N` containers; and `N`
times that cap is at most `maxDecodedTotalBytes` (`ObjStmWin.over_decodes`). -/
theorem Doc.withWindow_decodes (doc : Doc) :
    let w := ObjStmWin.over doc.file doc.objs.limits doc.objs.tbl
    (∀ (c : Nat) (t : Thunk ObjStmSlot), w.tblS.get[c]? = some t → t.get ≠ .ok none) ∧
    (∀ c x, containerOf doc.file (shareLimits doc.objs.limits w.kS.get) c = .ok x →
      x.os.data.size ≤ (shareLimits doc.objs.limits w.kS.get).maxDecodedStreamBytes) ∧
    w.kS.get * (shareLimits doc.objs.limits w.kS.get).maxDecodedStreamBytes ≤
      doc.objs.limits.maxDecodedTotalBytes :=
  ObjStmWin.over_decodes doc.file doc.objs.limits doc.objs.tbl

/-- Number of pages. -/
def Doc.pageCount (doc : Doc) : Nat := doc.pages.size

/-- **Total page access** (Plan.md §6 Phase 4). -/
def Doc.getPage (doc : Doc) (i : Fin doc.pages.size) : Page := doc.pages[i]

/-- Whether the root's `/Count` disagrees with the walked page count (rule W7). -/
def Doc.countMismatch (doc : Doc) : Bool :=
  match doc.declaredCount with
  | some c => c != (doc.pageCount : Int)
  | none => false

/-- The root's `/Count` (advisory). -/
def declaredCountOf (d : OpenDoc) (limits : Limits) (n g : Nat) : Option Int :=
  match d.getObject limits n g with
  | .ok (.obj (.dict pd)) =>
    match Dict.get? pd (Name.ofString "Count") with
    | some (.int c) => some c
    | _ => none
  | _ => none

/-- Build the document of an opened file (rules W1–W7). -/
def ofOpen (limits : Limits) (d : OpenDoc) : Except Error Doc :=
  match d.trailer.root? with
  | none => .error (.malformed 0 "trailer has no /Root")
  | some (rn, rg) =>
    match d.getObject limits rn rg with
    | .error e => .error e
    | .ok (.obj (.dict cat)) =>
      match Dict.get? cat (Name.ofString "Pages") with
      | some (.ref pn pg) =>
        match walk d limits pn pg with
        | .error e => .error e
        | .ok st =>
          .ok { file := d, catalog := cat, dests := DestsIdx.of limits d cat,
                objs := ObjStmIdx.of limits d, pagesRef := (pn, pg),
                pages := st.pages.reverse.toArray,
                declaredCount := declaredCountOf d limits pn pg, skippedKids := st.skipped }
      | _ => .error (.malformed (offsetOf d rn) "catalog /Pages is not an indirect reference")
    | .ok _ => .error (.malformed (offsetOf d rn) "/Root is not a dictionary")

/-- **Entry point.** Open a document and flatten its page tree. -/
def openDoc (limits : Limits) (bytes : ByteArray) : Except Error Doc :=
  match Open.openFile limits bytes with
  | .error e => .error e
  | .ok d => ofOpen limits d

/-! ## Decoded streams under the document budget (task 3.10) -/

open SafePdf.Core.Filter (Budget Decoded okSize)

/-- Resolve one `/Filter` or `/DecodeParms` reference (rule D2): a direct object is kept; a
reference to a stream is `malformed`. -/
def resolveParamRef (d : OpenDoc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .ref n g =>
    match d.getObject limits n g with
    | .error e => .error e
    | .ok (.obj o) => .ok o
    | .ok (.stream _) =>
      .error (.malformed (offsetOf d n) "/Filter or /DecodeParms refers to a stream")
  | o => .ok o

/-- Resolve a `/Filter` or `/DecodeParms` value one level (rule D2): the value itself, or
each element of an array. -/
def resolveParam (d : OpenDoc) (limits : Limits) : PdfObject → Except Error PdfObject
  | .array items =>
    match items.mapM (resolveParamRef d limits) with
    | .error e => .error e
    | .ok xs => .ok (.array xs)
  | o => resolveParamRef d limits o

/-- A stream dictionary with `/Filter` and `/DecodeParms` resolved one level (rule D2). -/
def resolveStreamDict (d : OpenDoc) (limits : Limits) (sd : Dict) : Except Error Dict :=
  sd.mapM fun (kv : Name × PdfObject) =>
    if kv.1 = Name.ofString "Filter" ∨ kv.1 = Name.ofString "DecodeParms" then
      match resolveParam d limits kv.2 with
      | .error e => .error e
      | .ok v => .ok (kv.1, v)
    else .ok kv

/-- Decode a fetched body under the budget (rule D1): a stream is decoded by
`Filter.decodeStreamB` after rule D2; anything else is `malformed` (offset `off`). -/
def decodeBodyB (d : OpenDoc) (limits : Limits) (budget : Budget) (off : Nat) :
    IndirectBody → (Except Error Decoded) × Budget
  | .stream s =>
    match resolveStreamDict d limits s.dict with
    | .error e => (.error e, budget)
    | .ok sd => Filter.decodeStreamB limits budget sd s.data
  | .obj _ => (.error (.malformed off "not a stream"), budget)

/-- **Budgeted stream access** (task 3.10). Fetch object `n g` and decode it as a stream,
charging `budget` (rule D1). -/
def Doc.decodeStreamOf (doc : Doc) (limits : Limits) (budget : Budget) (n g : Nat) :
    (Except Error Decoded) × Budget :=
  match doc.file.getObject limits n g with
  | .error e => (.error e, budget)
  | .ok b => decodeBodyB doc.file limits budget (offsetOf doc.file n) b

/-- The bytes of a content stream: an image-codec result is `malformed` (rule D3). -/
def contentData (off : Nat) : Except Error Decoded → Except Error ByteArray
  | .error e => .error e
  | .ok (.data b) => .ok b
  | .ok (.image _ _ _) => .error (.malformed off "content stream with an image filter")

/-- Decode a `/Contents` array (rule D3), threading the budget. A reference to a missing
object (`null`) is skipped; a non-reference element is `malformed`. -/
def Doc.decodeRefsB (doc : Doc) (limits : Limits) :
    Budget → List PdfObject → (Except Error (List ByteArray)) × Budget
  | b, [] => (.ok [], b)
  | b, .ref n g :: os =>
    match doc.file.getObject limits n g with
    | .error e => (.error e, b)
    | .ok (.obj .null) => doc.decodeRefsB limits b os
    | .ok body =>
      match contentData (offsetOf doc.file n)
          (decodeBodyB doc.file limits b (offsetOf doc.file n) body).1 with
      | .error e => (.error e, (decodeBodyB doc.file limits b (offsetOf doc.file n) body).2)
      | .ok bs =>
        match doc.decodeRefsB limits
            (decodeBodyB doc.file limits b (offsetOf doc.file n) body).2 os with
        | (.error e, q) => (.error e, q)
        | (.ok bss, q) => (.ok (bs :: bss), q)
  | b, _ :: _ =>
    (.error (.malformed 0 "/Contents array element is not an indirect reference"), b)

/-- **Budgeted page contents** (rule D3): the decoded content streams of a page, in order,
not concatenated (the content lexer of phase 5 reads across them). -/
def Doc.decodeContentsB (doc : Doc) (limits : Limits) (budget : Budget) (page : Page) :
    (Except Error (List ByteArray)) × Budget :=
  match page.contents with
  | none => (.ok [], budget)
  | some (.array items) => doc.decodeRefsB limits budget items
  | some (.ref n g) =>
    match doc.file.getObject limits n g with
    | .error e => (.error e, budget)
    | .ok (.obj .null) => (.ok [], budget)
    | .ok (.obj (.array items)) => doc.decodeRefsB limits budget items
    | .ok body =>
      match contentData (offsetOf doc.file n)
          (decodeBodyB doc.file limits budget (offsetOf doc.file n) body).1 with
      | .error e => (.error e, (decodeBodyB doc.file limits budget (offsetOf doc.file n) body).2)
      | .ok bs => (.ok [bs], (decodeBodyB doc.file limits budget (offsetOf doc.file n) body).2)
  | some _ =>
    (.error (.malformed (offsetOf doc.file page.num) "/Contents is not a stream or an array"),
      budget)

/-- The budget never grows in `decodeBodyB`. -/
theorem decodeBodyB_le (d : OpenDoc) (limits : Limits) (budget : Budget) (off : Nat)
    (body : IndirectBody) :
    (decodeBodyB d limits budget off body).2.remaining ≤ budget.remaining := by
  unfold decodeBodyB
  split
  · split
    · exact Nat.le_refl _
    · exact Filter.decodeStreamB_le _ _ _ _ _
  · exact Nat.le_refl _

/-- **Charge law** of `decodeBodyB`. -/
theorem decodeBodyB_charge {d : OpenDoc} {limits : Limits} {budget : Budget} {off : Nat}
    {body : IndirectBody} {r : Decoded} (h : (decodeBodyB d limits budget off body).1 = .ok r) :
    r.bytes.size + (decodeBodyB d limits budget off body).2.remaining ≤ budget.remaining := by
  unfold decodeBodyB at h ⊢
  split at h
  · rename_i s
    cases hs : resolveStreamDict d limits s.dict with
    | error e => simp [hs] at h
    | ok sd =>
      simp only [hs] at h ⊢
      exact Filter.decodeStreamB_charge h
  · cases h

/-- **Budget monotone**: `Doc.decodeStreamOf` never increases the budget. -/
theorem Doc.decodeStreamOf_le (doc : Doc) (limits : Limits) (budget : Budget) (n g : Nat) :
    (doc.decodeStreamOf limits budget n g).2.remaining ≤ budget.remaining := by
  unfold Doc.decodeStreamOf
  split
  · exact Nat.le_refl _
  · exact decodeBodyB_le _ _ _ _ _

/-- **Charge law** (S3): a stream decoded by `Doc.decodeStreamOf` was charged its size. -/
theorem Doc.decodeStreamOf_charge {doc : Doc} {limits : Limits} {budget : Budget} {n g : Nat}
    {r : Decoded} (h : (doc.decodeStreamOf limits budget n g).1 = .ok r) :
    r.bytes.size + (doc.decodeStreamOf limits budget n g).2.remaining ≤ budget.remaining := by
  unfold Doc.decodeStreamOf at h ⊢
  split at h
  · cases h
  · rename_i b hb
    exact decodeBodyB_charge h

/-- **Per-stream bound** for `Doc.decodeStreamOf`. -/
theorem Doc.decodeStreamOf_size_le {doc : Doc} {limits : Limits} {budget : Budget}
    {n g : Nat} {r : Decoded} (h : (doc.decodeStreamOf limits budget n g).1 = .ok r) :
    r.bytes.size ≤ limits.maxDecodedStreamBytes := by
  unfold Doc.decodeStreamOf at h
  split at h
  · cases h
  · unfold decodeBodyB at h
    split at h
    · split at h
      · cases h
      · exact Filter.decodeStreamB_size_le h
    · cases h

/-- `contentData` keeps the bytes of a data result. -/
theorem contentData_ok {off : Nat} {r : Except Error Decoded} {bs : ByteArray}
    (h : contentData off r = .ok bs) : ∃ d, r = .ok d ∧ d.bytes = bs := by
  unfold contentData at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨_, rfl, rfl⟩
  · cases h

/-- The budget never grows in `Doc.decodeRefsB`. -/
theorem Doc.decodeRefsB_le (doc : Doc) (limits : Limits) :
    (b : Budget) → (items : List PdfObject) →
    (doc.decodeRefsB limits b items).2.remaining ≤ b.remaining
  | b, [] => by simp [Doc.decodeRefsB]
  | b, .ref n g :: os => by
    have hbody := fun body => decodeBodyB_le doc.file limits b (offsetOf doc.file n) body
    unfold Doc.decodeRefsB
    split
    · exact Nat.le_refl _
    · exact Doc.decodeRefsB_le doc limits b os
    · rename_i body _ _
      have h1 := hbody body
      split
      · exact h1
      · have h2 := Doc.decodeRefsB_le doc limits
          (decodeBodyB doc.file limits b (offsetOf doc.file n) body).2 os
        split <;> rename_i hq <;> rw [hq] at h2 <;> dsimp only at h2 ⊢ <;> omega
  | b, .null :: _ | b, .bool _ :: _ | b, .int _ :: _ | b, .real _ :: _ | b, .string _ :: _
  | b, .name _ :: _ | b, .array _ :: _ | b, .dict _ :: _ => by simp [Doc.decodeRefsB]

/-- **Document-wide bound for content arrays**: the decoded parts plus the budget left are
at most the budget before. -/
theorem Doc.decodeRefsB_total (doc : Doc) (limits : Limits) :
    (b : Budget) → (items : List PdfObject) → (parts : List ByteArray) →
    (doc.decodeRefsB limits b items).1 = .ok parts →
    (parts.map ByteArray.size).sum + (doc.decodeRefsB limits b items).2.remaining ≤ b.remaining
  | b, [], parts, h => by
    simp only [Doc.decodeRefsB, Except.ok.injEq] at h ⊢; subst h; simp
  | b, .ref n g :: os, parts, h => by
    unfold Doc.decodeRefsB at h ⊢
    split at h
    · cases h
    · rename_i hg
      exact Doc.decodeRefsB_total doc limits b os parts h
    · rename_i body hnull hg
      split at h
      · cases h
      · rename_i bs hc
        split at h
        · cases h
        · rename_i bss q hq
          simp only [Except.ok.injEq] at h; subst h
          obtain ⟨dd, hdd, hbs⟩ := contentData_ok hc
          have h1 := decodeBodyB_charge hdd
          have h2 := Doc.decodeRefsB_total doc limits _ os bss (by rw [hq])
          rw [hq] at h2
          rw [hbs] at h1
          simp only [List.map_cons, List.sum_cons]
          dsimp only at h2 ⊢
          omega
  | b, .null :: _, _, h | b, .bool _ :: _, _, h | b, .int _ :: _, _, h
  | b, .real _ :: _, _, h | b, .string _ :: _, _, h | b, .name _ :: _, _, h
  | b, .array _ :: _, _, h | b, .dict _ :: _, _, h => by simp [Doc.decodeRefsB] at h

/-- The budget never grows in `Doc.decodeContentsB`. -/
theorem Doc.decodeContentsB_le (doc : Doc) (limits : Limits) (budget : Budget) (page : Page) :
    (doc.decodeContentsB limits budget page).2.remaining ≤ budget.remaining := by
  unfold Doc.decodeContentsB
  split
  · exact Nat.le_refl _
  · exact Doc.decodeRefsB_le _ _ _ _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Doc.decodeRefsB_le _ _ _ _
    · rename_i n _ _ _ body _ _ _
      have := decodeBodyB_le doc.file limits budget (offsetOf doc.file n) body
      split <;> exact this
  · exact Nat.le_refl _

/-- **Document-wide bound for a page's contents** (S3): the decoded content streams plus the
budget left are at most the budget before. Threading the budget through every page access
of a document from `Budget.init limits` therefore decodes at most
`limits.maxDecodedTotalBytes` bytes of content in total. -/
theorem Doc.decodeContentsB_total {doc : Doc} {limits : Limits} {budget : Budget} {page : Page}
    {parts : List ByteArray} (h : (doc.decodeContentsB limits budget page).1 = .ok parts) :
    (parts.map ByteArray.size).sum + (doc.decodeContentsB limits budget page).2.remaining ≤
      budget.remaining := by
  unfold Doc.decodeContentsB at h ⊢
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp
  · exact Doc.decodeRefsB_total doc limits budget _ parts h
  · rename_i n g hc
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h
      rename_i hg
      simp
    · rename_i items hg
      exact Doc.decodeRefsB_total doc limits budget items parts h
    · rename_i body hn ha hg
      split at h
      · cases h
      · rename_i bs hcd
        simp only [Except.ok.injEq] at h; subst h
        obtain ⟨dd, hdd, hbs⟩ := contentData_ok hcd
        have := decodeBodyB_charge hdd
        rw [hbs] at this
        simpa using this
  · cases h

/-! ## Theorems -/

/-- **CropBox inside MediaBox** (§14.11.2). -/
theorem cropBox_sub_media (p : Page) : p.cropBox.sub p.mediaBox = true := p.cropBox_sub

/-- A page's MediaBox is the merged one, else Letter. -/
theorem mkPage_mediaBox (num gen : Nat) (a : Attrs) (c : Option PdfObject) :
    (mkPage num gen a c).mediaBox = a.mediaBox.getD letter := rfl

/-- **Inheritance law** (§7.7.3.4) for `/MediaBox`: folding `merge` along a root-first path
gives the value of the nearest node that has one, else the initial value. -/
theorem foldl_merge_mediaBox (path : List Attrs) (init : Attrs) :
    (path.foldl Attrs.merge init).mediaBox =
      (path.reverse.findSome? (·.mediaBox)).or init.mediaBox := by
  induction path generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl, ih, List.reverse_cons, List.findSome?_append, Attrs.merge]
    cases h1 : as.reverse.findSome? (·.mediaBox) <;> cases h2 : a.mediaBox <;> simp [h2]

/-- **Inheritance law** for `/Rotate`. -/
theorem foldl_merge_rotate (path : List Attrs) (init : Attrs) :
    (path.foldl Attrs.merge init).rotate =
      (path.reverse.findSome? (·.rotate)).or init.rotate := by
  induction path generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl, ih, List.reverse_cons, List.findSome?_append, Attrs.merge]
    cases h1 : as.reverse.findSome? (·.rotate) <;> cases h2 : a.rotate <;> simp [h2]

/-- A live entry popped by `popLive` is not visited. -/
theorem popLive_fresh {d : OpenDoc} {limits : Limits} {visited : List Nat} {seen : VSet visited} :
    ∀ {s : List Entry} {k k' : Nat} {e : Entry} {b : IndirectBody} {rest : List Entry},
      popLive d limits visited seen s k = .ok (some (e, b, rest), k') → e.num ∉ visited
  | [], _, _, _, _, _, h => by simp [popLive] at h
  | e0 :: s, k, k', e, b, rest, h => by
    unfold popLive at h
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · exact popLive_fresh h
      · cases h; exact fun hm => hn ((seen.has_iff _).2 hm)

/-- **Cycle ⇒ error.** Popping an entry that is already visited is `Error.cycle`. -/
theorem popLive_cycle {d : OpenDoc} {limits : Limits} {visited : List Nat} {seen : VSet visited} {e : Entry}
    {rest : List Entry} {k : Nat} (h : e.num ∈ visited) :
    popLive d limits visited seen (e :: rest) k =
      .error (.cycle (offsetOf d e.num) "page tree /Kids cycle") := by
  have h' : seen.has e.num = true := (seen.has_iff _).2 h
  simp [popLive, h']

/-- **Cycle ⇒ error** for the walk: if the next entry is already visited, the walk fails
with `Error.cycle`, whatever the fuel. -/
theorem loop_cycle {d : OpenDoc} {limits : Limits} {f : Nat} {st : WalkState} {e : Entry}
    {rest : List Entry} (hs : st.stack = e :: rest) (h : e.num ∈ st.visited) :
    (loop d limits f st).isOk = false ∧
      loop d limits f st = .error (.cycle (offsetOf d e.num) "page tree /Kids cycle") := by
  have hp := popLive_cycle (d := d) (limits := limits) (seen := st.seen) (rest := rest) (k := st.skipped) h
  cases f <;> simp [loop, hs, hp, Except.isOk, Except.toBool]

/-- What a node visit does to the visited set and the pages: the node becomes visited, and
at most one page, for this node, is added. -/
theorem visitNode_ok {d : OpenDoc} {limits : Limits} {e : Entry} {b : IndirectBody}
    {st st' : WalkState} (h : visitNode d limits e b st = .ok st') :
    st'.visited = e.num :: st.visited ∧
      (st'.pages = st.pages ∨ ∃ p : Page, p.num = e.num ∧ st'.pages = p :: st.pages) := by
  unfold visitNode at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; exact ⟨rfl, Or.inl rfl⟩
        · cases h; exact ⟨rfl, Or.inr ⟨_, rfl, rfl⟩⟩
        · cases h
    · cases h

/-- **A node is visited before its kids are pushed**: after visiting an intermediate node,
its number is in the visited set, so a `/Kids` entry pointing back to it or to any earlier
visited ancestor is rejected by `loop_cycle` when popped. -/
theorem visitNode_visited {d : OpenDoc} {limits : Limits} {e : Entry} {b : IndirectBody}
    {st st' : WalkState} (h : visitNode d limits e b st = .ok st') :
    e.num ∈ st'.visited ∧ ∀ x ∈ st.visited, x ∈ st'.visited := by
  rw [(visitNode_ok h).1]
  exact ⟨List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩

/-- **Work bound** of the loop: at most `fuel` new nodes are visited. -/
theorem loop_visits_le {d : OpenDoc} {limits : Limits} :
    ∀ {f : Nat} {st st' : WalkState}, loop d limits f st = .ok st' →
      st'.visited.length ≤ st.visited.length + f
  | 0, st, st', h => by
    unfold loop at h
    split at h
    · cases h
    · cases h; simp
    · cases h
  | f + 1, st, st', h => by
    unfold loop at h
    split at h
    · cases h
    · cases h; simp
    · split at h
      · cases h
      · rename_i st1 hv
        have h1 := loop_visits_le h
        have h2 := (visitNode_ok hv).1
        simp only [h2, List.length_cons] at h1
        omega

/-- The walk invariant: the visited set and the page numbers are duplicate-free, and every
page was visited. -/
def Inv (st : WalkState) : Prop :=
  st.visited.Nodup ∧ (st.pages.map Page.num).Nodup ∧ ∀ p ∈ st.pages, p.num ∈ st.visited

/-- A node visit of a fresh node preserves the invariant. -/
theorem visitNode_inv {d : OpenDoc} {limits : Limits} {e : Entry} {b : IndirectBody}
    {st st' : WalkState} (hi : Inv st) (hf : e.num ∉ st.visited)
    (h : visitNode d limits e b st = .ok st') : Inv st' := by
  obtain ⟨hv, hp⟩ := visitNode_ok h
  obtain ⟨hnd, hpn, hsub⟩ := hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]; exact List.nodup_cons.2 ⟨hf, hnd⟩
  · rcases hp with hp | ⟨p, hpe, hp⟩
    · rw [hp]; exact hpn
    · rw [hp, List.map_cons]
      refine List.nodup_cons.2 ⟨?_, hpn⟩
      intro hm
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
      exact hf (hpe ▸ hqe ▸ hsub q hq)
  · intro q hq
    rw [hv]
    rcases hp with hp | ⟨p, hpe, hp⟩
    · rw [hp] at hq; exact List.mem_cons_of_mem _ (hsub q hq)
    · rw [hp] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [hpe]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub q hq)

/-- The loop preserves the invariant. -/
theorem loop_inv {d : OpenDoc} {limits : Limits} :
    ∀ {f : Nat} {st st' : WalkState}, Inv st → loop d limits f st = .ok st' → Inv st'
  | 0, st, st', hi, h => by
    unfold loop at h
    split at h
    · cases h
    · cases h; exact hi
    · cases h
  | f + 1, st, st', hi, h => by
    unfold loop at h
    split at h
    · cases h
    · cases h; exact hi
    · rename_i e b rest k hpop
      split at h
      · cases h
      · rename_i st1 hv
        exact loop_inv (visitNode_inv (st := { st with stack := rest, skipped := k }) hi (popLive_fresh hpop) hv) h

/-- **Visit bound** (Plan.md §5.2): the walk visits at most `objectCount` nodes. -/
theorem walk_visits_le {d : OpenDoc} {limits : Limits} {n g : Nat} {st : WalkState}
    (h : walk d limits n g = .ok st) : st.visited.length ≤ d.objectCount := by
  have := loop_visits_le h
  simpa [initState] using this

/-- **No repeats**: no node is visited twice, the pages are distinct objects, and every page
was visited. -/
theorem walk_no_repeat {d : OpenDoc} {limits : Limits} {n g : Nat} {st : WalkState}
    (h : walk d limits n g = .ok st) : Inv st :=
  loop_inv (st := initState n g) ⟨List.nodup_nil, List.nodup_nil, by simp [initState]⟩ h

/-- The pages of a successful walk number at most `objectCount`. -/
theorem walk_pages_le {d : OpenDoc} {limits : Limits} {n g : Nat} {st : WalkState}
    (h : walk d limits n g = .ok st) : st.pages.length ≤ d.objectCount := by
  obtain ⟨-, hpn, hsub⟩ := walk_no_repeat h
  have hs : st.pages.map Page.num ⊆ st.visited := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hsub p hp
  have := hpn.length_le_of_subset hs
  simp only [List.length_map] at this
  have := walk_visits_le h
  omega

/-- `ofOpen` on success: the pages are those of a successful walk. -/
theorem ofOpen_ok {limits : Limits} {d : OpenDoc} {doc : Doc} (h : ofOpen limits d = .ok doc) :
    ∃ n g st, walk d limits n g = .ok st ∧ doc.pages = st.pages.reverse.toArray ∧
      doc.file = d := by
  unfold ofOpen at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i hw
          cases h
          exact ⟨_, _, _, hw, rfl, rfl⟩
      · cases h
    · cases h

/-- **Page bound**: a document has at most `objectCount` pages. -/
theorem ofOpen_pages_le {limits : Limits} {d : OpenDoc} {doc : Doc}
    (h : ofOpen limits d = .ok doc) : doc.pageCount ≤ d.objectCount := by
  obtain ⟨n, g, st, hw, hp, -⟩ := ofOpen_ok h
  simp only [Doc.pageCount, hp, List.size_toArray, List.length_reverse]
  exact walk_pages_le hw

/-- **Distinct pages**: no page object occurs twice in a document. -/
theorem ofOpen_pages_nodup {limits : Limits} {d : OpenDoc} {doc : Doc}
    (h : ofOpen limits d = .ok doc) : (doc.pages.toList.map Page.num).Nodup := by
  obtain ⟨n, g, st, hw, hp, -⟩ := ofOpen_ok h
  obtain ⟨-, hpn, -⟩ := walk_no_repeat hw
  rw [hp, List.toList_toArray, List.map_reverse]
  exact hpn.perm (List.reverse_perm _).symm

/-! ## Sessions: one budget for open, walk and decodes (task 4.5)

The functions above fetch with the unbudgeted `OpenDoc.getObject` and stay as they are (the
theorems of this module and of `Spec.Doc` are stated over them). Their **budgeted twins**
below fetch with `OpenDoc.getObjectB`, threading a state `BC` (what is left of the document
budget, and the decoded object streams) exactly like an `Open.Session`:

* S1. `ofOpenB limits d bc` is `ofOpen` with every fetch (root, page-tree nodes, `/Kids`, the
  four attributes, the root `/Count`) made by `getObjectB` from the state `bc`: object-stream
  decodes are charged once per container (cached), and `/Length` decodes (rule L6) are charged
  on every resolution. `ofSession s limits` runs it on a session and returns the session left;
  `openDocS limits bytes` is `Open.Session.open` followed by `ofSession`, so **one budget and
  one cache cover opening, the page-tree walk and every later decode**.
* S2. `decodeStreamS`, `decodeContentsS` are `Doc.decodeStreamOf`, `Doc.decodeContentsB` (rules
  D1–D3) on a session: the fetches (including those of `/Filter` and `/DecodeParms`, rule D2)
  and the stream decodes are charged to the session's budget.

Theorems:

* `Sim` packs the two facts proved of every budgeted function: the budget never grows, and
  **if at least one `OpenDoc.allowance` is left at the end** (a-posteriori) and the cache was
  exact, the result is the unbudgeted function's and the cache stays exact
  (`fetchB_sim` from `Open.getObjectB_eq_post`; `resolveB_sim`, `keyB_sim`, `attrsOfB_sim`,
  `popLiveB_sim`, `visitNodeB_sim`, `loopB_sim`, `declaredCountOfB_sim`, `ofOpenB_sim`).
* `ofSession_eq`: an exact session whose walk ends with an allowance left returns exactly
  `ofOpen limits s.doc`; `openDocS_eq`: if the full budget covers `maxRevisions ·
  decodeAllowance` (the xref chain, as in `Open.Session.open_eq`), a document that `openDocS`
  opens with an allowance left is exactly the document `openDoc` opens, so every theorem of
  `Spec.Doc` about `openDoc` applies to it. (Only this direction is stated: when the budget
  runs out, `openDocS` may fail where `openDoc` succeeds, which is the point of the budget.)
* `ofSession_le`, `decodeStreamS_le`, `decodeContentsS_le`: the budget never grows;
  `decodeStreamS_charge`, `decodeContentsS_total`: decoded bytes plus the budget left are at
  most the budget before.
-/

open SafePdf.Core.Open (Session)
open SafePdf.Core.Xref.ObjStm (Cache CacheExact)

/-- The budgeted state threaded through a walk: what is left of the document budget, and the
decoded object streams (an `Open.Session` without its document). -/
abbrev BC := Budget × Cache

/-- A state is exact for `d` when its cache holds exact decodes (`ObjStm.CacheExact`). -/
def Exact (d : OpenDoc) (limits : Limits) (bc : BC) : Prop :=
  CacheExact d.pre d.lookup limits d.bytes d.objectCount bc.2

/-- **Simulation** of an unbudgeted value `u` by a budgeted computation `x` run from state
`bc`: the budget never grows, and if `bc` is exact and at least `d.allowance limits` is left
at the end, the value is `u` and the final state is exact. -/
def Sim (d : OpenDoc) (limits : Limits) (bc : BC) {α : Type} (x : α × BC) (u : α) : Prop :=
  x.2.1.remaining ≤ bc.1.remaining ∧
  (Exact d limits bc → d.allowance limits ≤ x.2.1.remaining → x.1 = u ∧ Exact d limits x.2)

/-- A value computed without fetching simulates itself. -/
theorem sim_pure {d : OpenDoc} {limits : Limits} {bc : BC} {α : Type} (a : α) :
    Sim d limits bc (a, bc) a :=
  ⟨Nat.le_refl _, fun hx _ => ⟨rfl, hx⟩⟩

/-- A budgeted fetch: `OpenDoc.getObjectB` with the state's budget and cache. -/
def fetchB (d : OpenDoc) (limits : Limits) (bc : BC) (n g : Nat) :
    (Except Error IndirectBody) × BC :=
  d.getObjectB limits bc.1 bc.2 n g

/-- `fetchB` simulates `getObject` (`Open.getObjectB_le`, `Open.getObjectB_eq_post`). -/
theorem fetchB_sim (d : OpenDoc) (limits : Limits) (bc : BC) (n g : Nat) :
    Sim d limits bc (fetchB d limits bc n g) (d.getObject limits n g) :=
  ⟨Open.getObjectB_le _ _ _ _ _ _, fun hx h => Open.getObjectB_eq_post hx h⟩

/-- `resolve` with a budgeted fetch (rule A1). -/
def resolveB (d : OpenDoc) (limits : Limits) (bc : BC) : PdfObject → (Except Error PdfObject) × BC
  | .ref n g =>
    let r := fetchB d limits bc n g
    (match r.1 with
     | .error e => .error e
     | .ok (.obj o) => .ok o
     | .ok (.stream _) => .ok .null, r.2)
  | o => (.ok o, bc)

/-- `resolveB` simulates `resolve`. -/
theorem resolveB_sim (d : OpenDoc) (limits : Limits) (bc : BC) (o : PdfObject) :
    Sim d limits bc (resolveB d limits bc o) (resolve d limits o) := by
  cases o
  case ref n g =>
    obtain ⟨fle, feq⟩ := fetchB_sim d limits bc n g
    refine ⟨fle, fun hx hA => ?_⟩
    obtain ⟨h1, h2⟩ := feq hx hA
    refine ⟨?_, h2⟩
    simp only [resolveB, resolve]
    rw [h1]
    all_goals (rcases d.getObject limits n g with e | (o | s) <;> rfl)
  all_goals exact sim_pure _

/-- `key` with a budgeted fetch. -/
def keyB (d : OpenDoc) (limits : Limits) (bc : BC) (nd : Dict) (k : String) :
    (Except Error PdfObject) × BC :=
  match Dict.get? nd (Name.ofString k) with
  | none => (.ok .null, bc)
  | some o => resolveB d limits bc o

/-- `keyB` simulates `key`. -/
theorem keyB_sim (d : OpenDoc) (limits : Limits) (bc : BC) (nd : Dict) (k : String) :
    Sim d limits bc (keyB d limits bc nd k) (key d limits nd k) := by
  unfold keyB key
  split
  · exact sim_pure _
  · exact resolveB_sim _ _ _ _

/-- Sequencing of budgeted computations that may fail: run `x`, stop on an error, else run
`f` on its value from the state it left. -/
def bindB {α β : Type} (x : (Except Error α) × BC) (f : α → BC → (Except Error β) × BC) :
    (Except Error β) × BC :=
  match x with
  | (.error e, b) => (.error e, b)
  | (.ok a, b) => f a b

/-- `bindB` simulates `Except.bind`. -/
theorem bindB_sim {d : OpenDoc} {limits : Limits} {bc : BC} {α β : Type}
    {x : (Except Error α) × BC} {u : Except Error α} {f : α → BC → (Except Error β) × BC}
    {f' : α → Except Error β} (hx : Sim d limits bc x u)
    (hf : ∀ a b, Sim d limits b (f a b) (f' a)) :
    Sim d limits bc (bindB x f) (u.bind f') := by
  obtain ⟨hle, heq⟩ := hx
  unfold bindB
  rcases x with ⟨_ | a, b⟩
  · refine ⟨hle, fun hx hA => ?_⟩
    obtain ⟨h1, h2⟩ := heq hx hA
    subst h1
    exact ⟨by first | rfl | trivial, h2⟩
  · obtain ⟨hle2, heq2⟩ := hf a b
    refine ⟨Nat.le_trans hle2 hle, fun hx hA => ?_⟩
    obtain ⟨h1, h2⟩ := heq hx (Nat.le_trans hA hle2)
    subst h1
    exact heq2 h2 hA

/-- `attrsOf` with budgeted fetches (rules A1, A2). -/
def attrsOfB (d : OpenDoc) (limits : Limits) (bc : BC) (nd : Dict) :
    (Except Error Attrs) × BC :=
  bindB (keyB d limits bc nd "Resources") fun r b1 =>
  bindB (keyB d limits b1 nd "MediaBox") fun m b2 =>
  bindB (keyB d limits b2 nd "CropBox") fun c b3 =>
  bindB (keyB d limits b3 nd "Rotate") fun t b4 =>
    (.ok { resources := (match r with | .dict x => some x | _ => none),
           mediaBox := rectOf m, cropBox := rectOf c, rotate := rotateOf t }, b4)

/-- `attrsOfB` simulates `attrsOf`. -/
theorem attrsOfB_sim (d : OpenDoc) (limits : Limits) (bc : BC) (nd : Dict) :
    Sim d limits bc (attrsOfB d limits bc nd) (attrsOf d limits nd) := by
  unfold attrsOfB attrsOf
  refine bindB_sim (keyB_sim _ _ _ _ _) fun r b1 => ?_
  refine bindB_sim (keyB_sim _ _ _ _ _) fun m b2 => ?_
  refine bindB_sim (keyB_sim _ _ _ _ _) fun c b3 => ?_
  refine bindB_sim (keyB_sim _ _ _ _ _) fun t b4 => ?_
  exact sim_pure _

/-- `popLive` with budgeted fetches (rules W2, W3). -/
def popLiveB (d : OpenDoc) (limits : Limits) (visited : List Nat) (seen : VSet visited) :
    List Entry → Nat → BC → (Except Error (Option (Entry × IndirectBody × List Entry) × Nat)) × BC
  | [], k, bc => (.ok (none, k), bc)
  | e :: rest, k, bc =>
    if seen.has e.num then (.error (.cycle (offsetOf d e.num) "page tree /Kids cycle"), bc)
    else
      let r := fetchB d limits bc e.num e.gen
      match r.1 with
      | .error x => (.error x, r.2)
      | .ok (.obj .null) => popLiveB d limits visited seen rest (k + 1) r.2
      | .ok b => (.ok (some (e, b, rest), k), r.2)

/-- `popLiveB` simulates `popLive`. -/
theorem popLiveB_sim (d : OpenDoc) (limits : Limits) (visited : List Nat) (seen : VSet visited) :
    (stack : List Entry) → (k : Nat) → (bc : BC) →
    Sim d limits bc (popLiveB d limits visited seen stack k bc) (popLive d limits visited seen stack k)
  | [], k, bc => sim_pure _
  | e :: rest, k, bc => by
    unfold popLiveB popLive
    by_cases hv : seen.has e.num = true
    · simp only [hv, ↓reduceIte]
      exact sim_pure _
    · simp only [hv]
      obtain ⟨fle, feq⟩ := fetchB_sim d limits bc e.num e.gen
      generalize fetchB d limits bc e.num e.gen = R at fle feq ⊢
      rcases R with ⟨r1, b1⟩
      have leaf : ∀ (b : IndirectBody), r1 = .ok b → b ≠ .obj .null →
          Sim d limits bc ((Except.ok (some (e, b, rest), k)), b1)
            (match d.getObject limits e.num e.gen with
             | .error x => .error x
             | .ok (.obj .null) => popLive d limits visited seen rest (k + 1)
             | .ok b => .ok (some (e, b, rest), k)) := by
        intro b hb hn
        refine ⟨fle, fun hx hA => ?_⟩
        obtain ⟨h1, h2⟩ := feq hx hA
        simp only at h1
        rw [← h1, hb]
        refine ⟨?_, h2⟩
        rcases b with o | s
        · cases o <;> first | rfl | exact absurd rfl hn
        · rfl
      rcases r1 with x | (o | s)
      · refine ⟨fle, fun hx hA => ?_⟩
        obtain ⟨h1, h2⟩ := feq hx hA
        simp only at h1
        rw [← h1]
        exact ⟨by first | rfl | trivial, h2⟩
      · cases o
        case null =>
          obtain ⟨ple, peq⟩ := popLiveB_sim d limits visited seen rest (k + 1) b1
          refine ⟨Nat.le_trans ple fle, fun hx hA => ?_⟩
          obtain ⟨h1, h2⟩ := feq hx (Nat.le_trans hA ple)
          simp only at h1
          rw [← h1]
          exact peq h2 hA
        all_goals exact leaf _ rfl (by simp)
      · exact leaf _ rfl (by simp)

/-- `visitNode` with budgeted fetches (rules W4–W6). -/
def visitNodeB (d : OpenDoc) (limits : Limits) (e : Entry) (b : IndirectBody)
    (st : WalkState) (bc : BC) : (Except Error WalkState) × BC :=
  if limits.maxObjectDepth < e.depth then (.error (.limitExceeded .objectDepth), bc)
  else
    match b with
    | .obj (.dict nd) =>
      bindB (attrsOfB d limits bc nd) fun own b1 =>
        match kindOf nd with
        | .inner =>
          bindB (keyB d limits b1 nd "Kids") fun ko b2 =>
            match kidsOf ko with
            | none => (.error (.malformed (offsetOf d e.num)
                s!"page tree node {e.num}: /Kids is not an array of references"), b2)
            | some ks =>
              (.ok { st with
                     stack := ks.map (fun r => ⟨r.1, r.2, e.depth + 1, e.inh.merge own⟩) ++
                       st.stack
                     visited := e.num :: st.visited, seen := st.seen.insert e.num }, b2)
        | .leaf =>
          (.ok { st with
                 visited := e.num :: st.visited
                 seen := st.seen.insert e.num
                 pages := mkPage e.num e.gen (e.inh.merge own)
                   (Dict.get? nd (Name.ofString "Contents")) :: st.pages }, b1)
        | .bad => (.error (.malformed (offsetOf d e.num)
            s!"page tree node {e.num} has an unexpected /Type"), b1)
    | _ => (.error (.malformed (offsetOf d e.num)
        s!"page tree node {e.num} is not a dictionary"), bc)

/-- **Sequencing simulations**: if `x` simulates `u` and the continuation `y` (run from the
state `x` left) costs nothing more than what is left after `x`, it suffices to prove the
continuation's result knowing that `x`'s value is `u` and `x`'s state is exact. -/
theorem sim_of_eq {d : OpenDoc} {limits : Limits} {bc : BC} {α β : Type} {x : α × BC} {u : α}
    {y : β × BC} {w : β} (hx : Sim d limits bc x u) (hle : y.2.1.remaining ≤ x.2.1.remaining)
    (hcont : x.1 = u → Exact d limits x.2 → d.allowance limits ≤ y.2.1.remaining →
      y.1 = w ∧ Exact d limits y.2) : Sim d limits bc y w :=
  ⟨Nat.le_trans hle hx.1, fun hxe hA =>
    let ⟨h1, h2⟩ := hx.2 hxe (Nat.le_trans hA hle)
    hcont h1 h2 hA⟩

/-- `visitNodeB` simulates `visitNode`. -/
theorem visitNodeB_sim (d : OpenDoc) (limits : Limits) (e : Entry) (b : IndirectBody)
    (st : WalkState) (bc : BC) :
    Sim d limits bc (visitNodeB d limits e b st bc) (visitNode d limits e b st) := by
  unfold visitNodeB visitNode
  by_cases hdep : limits.maxObjectDepth < e.depth
  · simp only [hdep, ↓reduceIte]
    exact sim_pure _
  · simp only [hdep, ↓reduceIte]
    rcases b with o | s
    · cases o
      case dict nd =>
        simp only
        have ha := attrsOfB_sim d limits bc nd
        unfold bindB
        generalize attrsOfB d limits bc nd = X at ha ⊢
        rcases X with ⟨_ | own, b1⟩
        · refine sim_of_eq ha (Nat.le_refl _) fun h1 h2 _ => ?_
          simp only at h1
          rw [← h1]
          exact ⟨by first | rfl | trivial, h2⟩
        · simp only
          cases hk : kindOf nd
          · simp only
            have hkey := keyB_sim d limits b1 nd "Kids"
            generalize keyB d limits b1 nd "Kids" = Y at hkey ⊢
            rcases Y with ⟨_ | ko, b2⟩
            · refine sim_of_eq ha hkey.1 fun h1 h2 hA => ?_
              simp only at h1
              rw [← h1]
              simp only
              obtain ⟨h3, h4⟩ := hkey.2 h2 hA
              simp only at h3
              rw [← h3]
              exact ⟨by first | rfl | trivial, h4⟩
            · simp only
              cases hkid : kidsOf ko
              all_goals
                refine sim_of_eq ha hkey.1 fun h1 h2 hA => ?_
                simp only at h1
                rw [← h1]
                simp only
                obtain ⟨h3, h4⟩ := hkey.2 h2 hA
                simp only at h3
                rw [← h3]
                simp only [hkid]
                exact ⟨by first | rfl | trivial, h4⟩
          · refine sim_of_eq ha (Nat.le_refl _) fun h1 h2 _ => ?_
            simp only at h1
            rw [← h1]
            exact ⟨by first | rfl | trivial, h2⟩
          · refine sim_of_eq ha (Nat.le_refl _) fun h1 h2 _ => ?_
            simp only at h1
            rw [← h1]
            exact ⟨by first | rfl | trivial, h2⟩
      all_goals exact sim_pure _
    · exact sim_pure _

/-- `loop` with budgeted fetches (rule W6). -/
def loopB (d : OpenDoc) (limits : Limits) : Nat → WalkState → BC → (Except Error WalkState) × BC
  | 0, st, bc =>
    let r := popLiveB d limits st.visited st.seen st.stack st.skipped bc
    (match r.1 with
     | .error x => .error x
     | .ok (none, k) => .ok { st with stack := [], skipped := k }
     | .ok (some _, _) => .error (.limitExceeded .objects), r.2)
  | f + 1, st, bc =>
    let r := popLiveB d limits st.visited st.seen st.stack st.skipped bc
    match r.1 with
    | .error x => (.error x, r.2)
    | .ok (none, k) => (.ok { st with stack := [], skipped := k }, r.2)
    | .ok (some (e, b, rest), k) =>
      bindB (visitNodeB d limits e b { st with stack := rest, skipped := k } r.2) fun st' b1 =>
        loopB d limits f st' b1

/-- `loopB` simulates `loop`. -/
theorem loopB_sim (d : OpenDoc) (limits : Limits) :
    (fuel : Nat) → (st : WalkState) → (bc : BC) →
    Sim d limits bc (loopB d limits fuel st bc) (loop d limits fuel st)
  | 0, st, bc => by
    unfold loopB loop
    have hp := popLiveB_sim d limits st.visited st.seen st.stack st.skipped bc
    generalize popLiveB d limits st.visited st.seen st.stack st.skipped bc = R at hp ⊢
    refine sim_of_eq hp (Nat.le_refl _) fun h1 h2 _ => ?_
    refine ⟨?_, h2⟩
    rw [← h1]
    all_goals (rcases R.1 with x | ⟨_ | _, k⟩ <;> rfl)
  | f + 1, st, bc => by
    unfold loopB loop
    have hp := popLiveB_sim d limits st.visited st.seen st.stack st.skipped bc
    generalize popLiveB d limits st.visited st.seen st.stack st.skipped bc = R at hp ⊢
    rcases R with ⟨r1, b1⟩
    rcases r1 with x | ⟨_ | ⟨e, b, rest⟩, k⟩
    · refine sim_of_eq hp (Nat.le_refl _) fun h1 h2 _ => ?_
      simp only at h1
      rw [← h1]
      exact ⟨by first | rfl | trivial, h2⟩
    · refine sim_of_eq hp (Nat.le_refl _) fun h1 h2 _ => ?_
      simp only at h1
      rw [← h1]
      exact ⟨by first | rfl | trivial, h2⟩
    · simp only
      unfold bindB
      have hv := visitNodeB_sim d limits e b { st with stack := rest, skipped := k } b1
      generalize visitNodeB d limits e b { st with stack := rest, skipped := k } b1 = V at hv ⊢
      rcases V with ⟨_ | st', b2⟩
      · refine sim_of_eq hp hv.1 fun h1 h2 hA => ?_
        simp only at h1
        rw [← h1]
        simp only
        obtain ⟨h3, h4⟩ := hv.2 h2 hA
        simp only at h3
        rw [← h3]
        exact ⟨by first | rfl | trivial, h4⟩
      · simp only
        have hl := loopB_sim d limits f st' b2
        refine sim_of_eq hp (Nat.le_trans hl.1 hv.1) fun h1 h2 hA => ?_
        simp only at h1
        rw [← h1]
        simp only
        obtain ⟨h3, h4⟩ := hv.2 h2 (Nat.le_trans hA hl.1)
        simp only at h3
        rw [← h3]
        exact hl.2 h4 hA

/-- `walk` with budgeted fetches. -/
def walkB (d : OpenDoc) (limits : Limits) (n g : Nat) (bc : BC) : (Except Error WalkState) × BC :=
  loopB d limits d.objectCount (initState n g) bc

/-- `walkB` simulates `walk`. -/
theorem walkB_sim (d : OpenDoc) (limits : Limits) (n g : Nat) (bc : BC) :
    Sim d limits bc (walkB d limits n g bc) (walk d limits n g) :=
  loopB_sim d limits _ _ _

/-- `declaredCountOf` with a budgeted fetch. -/
def declaredCountOfB (d : OpenDoc) (limits : Limits) (n g : Nat) (bc : BC) : Option Int × BC :=
  let r := fetchB d limits bc n g
  (match r.1 with
   | .ok (.obj (.dict pd)) =>
     match Dict.get? pd (Name.ofString "Count") with
     | some (.int c) => some c
     | _ => none
   | _ => none, r.2)

/-- `declaredCountOfB` simulates `declaredCountOf`. -/
theorem declaredCountOfB_sim (d : OpenDoc) (limits : Limits) (n g : Nat) (bc : BC) :
    Sim d limits bc (declaredCountOfB d limits n g bc) (declaredCountOf d limits n g) := by
  obtain ⟨fle, feq⟩ := fetchB_sim d limits bc n g
  refine ⟨fle, fun hx hA => ?_⟩
  obtain ⟨h1, h2⟩ := feq hx hA
  refine ⟨?_, h2⟩
  unfold declaredCountOfB declaredCountOf
  simp only
  rw [h1]
  all_goals
    rcases d.getObject limits n g with x | (o | s)
    · rfl
    · cases o <;> try rfl
      simp only
      split <;> rfl
    · rfl

/-- `ofOpen` with budgeted fetches (rules W1–W7, S1). -/
def ofOpenB (limits : Limits) (d : OpenDoc) (bc : BC) : (Except Error Doc) × BC :=
  match d.trailer.root? with
  | none => (.error (.malformed 0 "trailer has no /Root"), bc)
  | some (rn, rg) =>
    let r := fetchB d limits bc rn rg
    match r.1 with
    | .error e => (.error e, r.2)
    | .ok (.obj (.dict cat)) =>
      match Dict.get? cat (Name.ofString "Pages") with
      | some (.ref pn pg) =>
        bindB (walkB d limits pn pg r.2) fun st b1 =>
          let c := declaredCountOfB d limits pn pg b1
          (.ok { file := d, catalog := cat, dests := DestsIdx.of limits d cat,
                 objs := ObjStmIdx.of limits d, pagesRef := (pn, pg),
                 pages := st.pages.reverse.toArray,
                 declaredCount := c.1, skippedKids := st.skipped }, c.2)
      | _ => (.error (.malformed (offsetOf d rn) "catalog /Pages is not an indirect reference"),
          r.2)
    | .ok _ => (.error (.malformed (offsetOf d rn) "/Root is not a dictionary"), r.2)

/-- `ofOpenB` simulates `ofOpen`. -/
theorem ofOpenB_sim (limits : Limits) (d : OpenDoc) (bc : BC) :
    Sim d limits bc (ofOpenB limits d bc) (ofOpen limits d) := by
  unfold ofOpenB ofOpen
  split
  · exact sim_pure _
  · rename_i rn rg _
    have hf := fetchB_sim d limits bc rn rg
    simp only
    generalize fetchB d limits bc rn rg = R at hf ⊢
    rcases R with ⟨r1, b1⟩
    rcases r1 with x | (o | s)
    · refine sim_of_eq hf (Nat.le_refl _) fun h1 h2 _ => ?_
      simp only at h1
      rw [← h1]
      exact ⟨by first | rfl | trivial, h2⟩
    · cases o
      case dict cat =>
        simp only
        cases hpg : Dict.get? cat (Name.ofString "Pages")
        · refine sim_of_eq hf (Nat.le_refl _) fun h1 h2 _ => ?_
          simp only at h1
          rw [← h1]
          simp only [hpg]
          exact ⟨by first | rfl | trivial, h2⟩
        · rename_i po
          cases po
          case ref pn pg =>
            simp only
            unfold bindB
            have hw := walkB_sim d limits pn pg b1
            generalize walkB d limits pn pg b1 = W at hw ⊢
            rcases W with ⟨_ | st, b2⟩
            · refine sim_of_eq hf hw.1 fun h1 h2 hA => ?_
              simp only at h1
              rw [← h1]
              simp only [hpg]
              obtain ⟨h3, h4⟩ := hw.2 h2 hA
              simp only at h3
              rw [← h3]
              exact ⟨by first | rfl | trivial, h4⟩
            · simp only
              have hc := declaredCountOfB_sim d limits pn pg b2
              refine sim_of_eq hf (Nat.le_trans hc.1 hw.1) fun h1 h2 hA => ?_
              simp only at h1
              rw [← h1]
              simp only [hpg]
              obtain ⟨h3, h4⟩ := hw.2 h2 (Nat.le_trans hA hc.1)
              simp only at h3
              rw [← h3]
              obtain ⟨h5, h6⟩ := hc.2 h4 hA
              refine ⟨?_, h6⟩
              simp only
              rw [h5]
          all_goals
            refine sim_of_eq hf (Nat.le_refl _) fun h1 h2 _ => ?_
            simp only at h1
            rw [← h1]
            simp only [hpg]
            exact ⟨by first | rfl | trivial, h2⟩
      all_goals
        refine sim_of_eq hf (Nat.le_refl _) fun h1 h2 _ => ?_
        simp only at h1
        rw [← h1]
        exact ⟨by first | rfl | trivial, h2⟩
    · refine sim_of_eq hf (Nat.le_refl _) fun h1 h2 _ => ?_
      simp only at h1
      rw [← h1]
      exact ⟨by first | rfl | trivial, h2⟩

/-- **Walk the page tree in a session** (S1): `ofOpenB` from the session's budget and cache;
returns the document and the session left. -/
def ofSession (s : Session) (limits : Limits) : (Except Error Doc) × Session :=
  let r := ofOpenB limits s.doc (s.budget, s.cache)
  (r.1, ⟨s.doc, r.2.1, r.2.2⟩)

/-- `ofSession` never increases the budget and keeps the document. -/
theorem ofSession_le (s : Session) (limits : Limits) :
    (ofSession s limits).2.budget.remaining ≤ s.budget.remaining ∧
    (ofSession s limits).2.doc = s.doc :=
  ⟨(ofOpenB_sim limits s.doc (s.budget, s.cache)).1, rfl⟩

/-- **A session walk is `ofOpen`** (a-posteriori): an exact session whose walk ends with at
least `s.doc.allowance limits` left returns exactly `ofOpen limits s.doc`, and stays exact. -/
theorem ofSession_eq {s : Session} {limits : Limits} (hx : s.Exact limits)
    (h : s.doc.allowance limits ≤ (ofSession s limits).2.budget.remaining) :
    (ofSession s limits).1 = ofOpen limits s.doc ∧ (ofSession s limits).2.Exact limits :=
  (ofOpenB_sim limits s.doc (s.budget, s.cache)).2 hx h

/-- **Budgeted entry point** (S1, task 4.5): open a session (`Open.Session.open`, the full
`maxDecodedTotalBytes` budget) and walk its page tree in it. Returns the document and the
session, whose budget and cache the later decodes (`decodeStreamS`, `decodeContentsS`) use. -/
def openDocS (limits : Limits) (bytes : ByteArray) : Except Error (Doc × Session) :=
  match Session.open limits bytes with
  | .error e => .error e
  | .ok s =>
    match ofSession s limits with
    | (.ok doc, s') => .ok (doc, s')
    | (.error e, _) => .error e

/-- **`openDocS` is `openDoc`** with enough budget (task 4.5): if the full budget covers the
xref chain (`maxRevisions · decodeAllowance`, as in `Open.Session.open_eq`) and the session
`openDocS` returns has at least one `decodeAllowance` left, the document is exactly the one
`openDoc` opens (so the theorems of `Spec.Doc` about `openDoc` apply to it), its `file` is the
session's document, and the session is exact. -/
theorem openDocS_eq {limits : Limits} {bytes : ByteArray}
    (h : limits.maxRevisions * Core.Xref.Chain.decodeAllowance limits bytes ≤
      limits.maxDecodedTotalBytes)
    {doc : Doc} {s : Session} (hs : openDocS limits bytes = .ok (doc, s))
    (hb : Core.Xref.Chain.decodeAllowance limits bytes ≤ s.budget.remaining) :
    openDoc limits bytes = .ok doc ∧ s.Exact limits := by
  unfold openDocS at hs
  rcases ho : Session.open limits bytes with e | s0
  · rw [ho] at hs; cases hs
  · rw [ho] at hs
    simp only at hs
    have hle := ofSession_le s0 limits
    have hbytes : s0.doc.bytes = bytes := Open.Session.open_bytes ho
    rcases hw : ofSession s0 limits with ⟨r, s1⟩
    rw [hw] at hs hle
    rcases r with e | doc'
    · cases hs
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hb' : s0.doc.allowance limits ≤ (ofSession s0 limits).2.budget.remaining := by
        rw [hw]; unfold OpenDoc.allowance; rw [hbytes]; exact hb
      have hb0 : Core.Xref.Chain.decodeAllowance limits bytes ≤ s0.budget.remaining :=
        Nat.le_trans hb hle.1
      obtain ⟨ho1, hx0⟩ := (Open.Session.open_eq h).1 s0 ho hb0
      obtain ⟨he, hx1⟩ := ofSession_eq hx0 hb'
      rw [hw] at he hx1
      refine ⟨?_, hx1⟩
      unfold openDoc
      rw [ho1]
      exact he.symm

/-! ### Decoded streams in a session (S2) -/

/-- `resolveParamRef` with a budgeted fetch (rule D2). -/
def resolveParamRefB (d : OpenDoc) (limits : Limits) (bc : BC) :
    PdfObject → (Except Error PdfObject) × BC
  | .ref n g =>
    let r := fetchB d limits bc n g
    (match r.1 with
     | .error e => .error e
     | .ok (.obj o) => .ok o
     | .ok (.stream _) =>
       .error (.malformed (offsetOf d n) "/Filter or /DecodeParms refers to a stream"), r.2)
  | o => (.ok o, bc)

/-- `resolveParamRefB` never increases the budget. -/
theorem resolveParamRefB_le (d : OpenDoc) (limits : Limits) (bc : BC) (o : PdfObject) :
    (resolveParamRefB d limits bc o).2.1.remaining ≤ bc.1.remaining := by
  cases o
  case ref n g => exact (fetchB_sim d limits bc n g).1
  all_goals exact Nat.le_refl _

/-- The elements of a `/Filter` or `/DecodeParms` array, each resolved by
`resolveParamRefB`, threading the state. -/
def resolveParamsB (d : OpenDoc) (limits : Limits) :
    BC → List PdfObject → (Except Error (List PdfObject)) × BC
  | bc, [] => (.ok [], bc)
  | bc, o :: os =>
    bindB (resolveParamRefB d limits bc o) fun v b1 =>
    bindB (resolveParamsB d limits b1 os) fun vs b2 => (.ok (v :: vs), b2)

/-- `resolveParamsB` never increases the budget. -/
theorem resolveParamsB_le (d : OpenDoc) (limits : Limits) :
    (bc : BC) → (os : List PdfObject) →
    (resolveParamsB d limits bc os).2.1.remaining ≤ bc.1.remaining
  | bc, [] => Nat.le_refl _
  | bc, o :: os => by
    unfold resolveParamsB bindB
    have h1 := resolveParamRefB_le d limits bc o
    rcases hr : resolveParamRefB d limits bc o with ⟨_ | v, b1⟩
    · rw [hr] at h1; exact h1
    · rw [hr] at h1
      simp only
      have h2 := resolveParamsB_le d limits b1 os
      rcases hr2 : resolveParamsB d limits b1 os with ⟨_ | vs, b2⟩
      · rw [hr2] at h2; exact Nat.le_trans h2 h1
      · rw [hr2] at h2; exact Nat.le_trans h2 h1

/-- `resolveParam` with budgeted fetches. -/
def resolveParamB (d : OpenDoc) (limits : Limits) (bc : BC) :
    PdfObject → (Except Error PdfObject) × BC
  | .array items =>
    bindB (resolveParamsB d limits bc items) fun xs b1 => (.ok (.array xs), b1)
  | o => resolveParamRefB d limits bc o

/-- `resolveParamB` never increases the budget. -/
theorem resolveParamB_le (d : OpenDoc) (limits : Limits) (bc : BC) (o : PdfObject) :
    (resolveParamB d limits bc o).2.1.remaining ≤ bc.1.remaining := by
  cases o
  case array items =>
    have h := resolveParamsB_le d limits bc items
    simp only [resolveParamB, bindB]
    rcases hr : resolveParamsB d limits bc items with ⟨_ | xs, b1⟩ <;> (rw [hr] at h; exact h)
  all_goals exact resolveParamRefB_le _ _ _ _

/-- `resolveStreamDict` with budgeted fetches (rule D2). -/
def resolveStreamDictB (d : OpenDoc) (limits : Limits) : BC → Dict → (Except Error Dict) × BC
  | bc, [] => (.ok [], bc)
  | bc, kv :: rest =>
    bindB (if kv.1 = Name.ofString "Filter" ∨ kv.1 = Name.ofString "DecodeParms" then
             bindB (resolveParamB d limits bc kv.2) fun v b => (.ok (kv.1, v), b)
           else (.ok kv, bc)) fun kv' b1 =>
    bindB (resolveStreamDictB d limits b1 rest) fun rest' b2 => (.ok (kv' :: rest'), b2)

/-- `resolveStreamDictB` never increases the budget. -/
theorem resolveStreamDictB_le (d : OpenDoc) (limits : Limits) :
    (bc : BC) → (sd : Dict) → (resolveStreamDictB d limits bc sd).2.1.remaining ≤ bc.1.remaining
  | bc, [] => Nat.le_refl _
  | bc, kv :: rest => by
    unfold resolveStreamDictB
    have h1 : (if kv.1 = Name.ofString "Filter" ∨ kv.1 = Name.ofString "DecodeParms" then
             bindB (resolveParamB d limits bc kv.2) fun v b => (.ok (kv.1, v), b)
           else ((.ok kv : Except Error (Name × PdfObject)), bc)).2.1.remaining ≤
           bc.1.remaining := by
      split
      · unfold bindB
        have := resolveParamB_le d limits bc kv.2
        rcases hr : resolveParamB d limits bc kv.2 with ⟨_ | v, b⟩ <;> (rw [hr] at this; exact this)
      · exact Nat.le_refl _
    generalize (if kv.1 = Name.ofString "Filter" ∨ kv.1 = Name.ofString "DecodeParms" then
             bindB (resolveParamB d limits bc kv.2) fun v b => (.ok (kv.1, v), b)
           else ((.ok kv : Except Error (Name × PdfObject)), bc)) = X at h1 ⊢
    unfold bindB
    rcases X with ⟨_ | kv', b1⟩
    · exact h1
    · simp only
      have h2 := resolveStreamDictB_le d limits b1 rest
      rcases hr : resolveStreamDictB d limits b1 rest with ⟨_ | rest', b2⟩ <;>
        (rw [hr] at h2; exact Nat.le_trans h2 h1)

/-- Decode a fetched body in a session state (rule D1): a stream is decoded by
`Filter.decodeStreamB` from the state's budget after rule D2; anything else is `malformed`. -/
def decodeBodyS (d : OpenDoc) (limits : Limits) (bc : BC) (off : Nat) :
    IndirectBody → (Except Error Decoded) × BC
  | .stream s =>
    match resolveStreamDictB d limits bc s.dict with
    | (.error e, b1) => (.error e, b1)
    | (.ok sd, b1) =>
      let r := Filter.decodeStreamB limits b1.1 sd s.data
      (r.1, (r.2, b1.2))
  | .obj _ => (.error (.malformed off "not a stream"), bc)

/-- `decodeBodyS` never increases the budget. -/
theorem decodeBodyS_le (d : OpenDoc) (limits : Limits) (bc : BC) (off : Nat)
    (body : IndirectBody) : (decodeBodyS d limits bc off body).2.1.remaining ≤ bc.1.remaining := by
  unfold decodeBodyS
  split
  · rename_i s
    have h1 := resolveStreamDictB_le d limits bc s.dict
    rcases hr : resolveStreamDictB d limits bc s.dict with ⟨_ | sd, b1⟩
    · rw [hr] at h1; exact h1
    · rw [hr] at h1
      exact Nat.le_trans (Filter.decodeStreamB_le _ _ _ _ _) h1
  · exact Nat.le_refl _

/-- **Charge law** of `decodeBodyS`: a decoded stream's bytes plus the budget left are at most
the budget before. -/
theorem decodeBodyS_charge {d : OpenDoc} {limits : Limits} {bc : BC} {off : Nat}
    {body : IndirectBody} {r : Decoded} (h : (decodeBodyS d limits bc off body).1 = .ok r) :
    r.bytes.size + (decodeBodyS d limits bc off body).2.1.remaining ≤ bc.1.remaining := by
  unfold decodeBodyS at h ⊢
  split at h
  · rename_i s
    have h1 := resolveStreamDictB_le d limits bc s.dict
    rcases hr : resolveStreamDictB d limits bc s.dict with ⟨_ | sd, b1⟩
    · rw [hr] at h; cases h
    · rw [hr] at h h1
      simp only at h ⊢
      have := Filter.decodeStreamB_charge h
      dsimp only at h1 this ⊢
      omega
  · cases h

/-- **Budgeted stream access in a session** (S2, rule D1): fetch object `n g` with the
session's budget and cache and decode it as a stream from the same budget. Returns the
decoded stream and the session left. -/
def decodeStreamS (s : Session) (limits : Limits) (n g : Nat) :
    (Except Error Decoded) × Session :=
  let f := fetchB s.doc limits (s.budget, s.cache) n g
  let r : (Except Error Decoded) × BC := match f.1 with
    | .error e => (.error e, f.2)
    | .ok b => decodeBodyS s.doc limits f.2 (offsetOf s.doc n) b
  (r.1, ⟨s.doc, r.2.1, r.2.2⟩)

/-- `decodeStreamS` never increases the budget and keeps the document. -/
theorem decodeStreamS_le (s : Session) (limits : Limits) (n g : Nat) :
    (decodeStreamS s limits n g).2.budget.remaining ≤ s.budget.remaining ∧
    (decodeStreamS s limits n g).2.doc = s.doc := by
  refine ⟨?_, rfl⟩
  unfold decodeStreamS
  have h1 := (fetchB_sim s.doc limits (s.budget, s.cache) n g).1
  rcases hf : fetchB s.doc limits (s.budget, s.cache) n g with ⟨_ | b, bc⟩
  · rw [hf] at h1; exact h1
  · rw [hf] at h1
    exact Nat.le_trans (decodeBodyS_le _ _ _ _ _) h1

/-- **Charge law** (S3) of `decodeStreamS`: the decoded bytes plus the budget left are at
most the session's budget before. -/
theorem decodeStreamS_charge {s : Session} {limits : Limits} {n g : Nat} {r : Decoded}
    (h : (decodeStreamS s limits n g).1 = .ok r) :
    r.bytes.size + (decodeStreamS s limits n g).2.budget.remaining ≤ s.budget.remaining := by
  unfold decodeStreamS at h ⊢
  have h1 := (fetchB_sim s.doc limits (s.budget, s.cache) n g).1
  rcases hf : fetchB s.doc limits (s.budget, s.cache) n g with ⟨_ | b, bc⟩
  · rw [hf] at h; cases h
  · rw [hf] at h h1
    dsimp only at h h1 ⊢
    have := decodeBodyS_charge h
    omega

/-- Decode a `/Contents` array in a session state (rule D3). -/
def decodeRefsS (d : OpenDoc) (limits : Limits) :
    BC → List PdfObject → (Except Error (List ByteArray)) × BC
  | bc, [] => (.ok [], bc)
  | bc, .ref n g :: os =>
    let f := fetchB d limits bc n g
    match f.1 with
    | .error e => (.error e, f.2)
    | .ok (.obj .null) => decodeRefsS d limits f.2 os
    | .ok body =>
      let r := decodeBodyS d limits f.2 (offsetOf d n) body
      match contentData (offsetOf d n) r.1 with
      | .error e => (.error e, r.2)
      | .ok bs =>
        match decodeRefsS d limits r.2 os with
        | (.error e, q) => (.error e, q)
        | (.ok bss, q) => (.ok (bs :: bss), q)
  | bc, _ :: _ =>
    (.error (.malformed 0 "/Contents array element is not an indirect reference"), bc)

/-- **Document-wide bound for content arrays in a session**: the budget never grows, and on
success the decoded parts plus the budget left are at most the budget before. -/
theorem decodeRefsS_total (d : OpenDoc) (limits : Limits) :
    (bc : BC) → (items : List PdfObject) →
    (decodeRefsS d limits bc items).2.1.remaining ≤ bc.1.remaining ∧
    ∀ parts, (decodeRefsS d limits bc items).1 = .ok parts →
      (parts.map ByteArray.size).sum + (decodeRefsS d limits bc items).2.1.remaining ≤
        bc.1.remaining
  | bc, [] => ⟨Nat.le_refl _, fun parts h => by
      simp only [decodeRefsS, Except.ok.injEq] at h ⊢; subst h; simp⟩
  | bc, .ref n g :: os => by
    have h0 := (fetchB_sim d limits bc n g).1
    unfold decodeRefsS
    generalize fetchB d limits bc n g = F at h0 ⊢
    rcases F with ⟨f1, fb⟩
    simp only at h0 ⊢
    rcases f1 with e | body
    · exact ⟨h0, fun parts h => by cases h⟩
    · have hnull : body = .obj .null ∨ body ≠ .obj .null := by
        by_cases hb : body = .obj .null
        · exact .inl hb
        · exact .inr hb
      rcases hnull with hb | hb
      · subst hb
        obtain ⟨r1, r2⟩ := decodeRefsS_total d limits fb os
        exact ⟨Nat.le_trans r1 h0, fun parts h => Nat.le_trans (r2 parts h) h0⟩
      · have hdec := fun (bd : IndirectBody) =>
          decodeBodyS_le d limits fb (offsetOf d n) bd
        have key : ∀ (bd : IndirectBody), bd = body →
            (match contentData (offsetOf d n) (decodeBodyS d limits fb (offsetOf d n) bd).1 with
             | .error e => ((Except.error e : Except Error (List ByteArray)),
                 (decodeBodyS d limits fb (offsetOf d n) bd).2)
             | .ok bs =>
               match decodeRefsS d limits (decodeBodyS d limits fb (offsetOf d n) bd).2 os with
               | (.error e, q) => (.error e, q)
               | (.ok bss, q) => (.ok (bs :: bss), q)).2.1.remaining ≤ bc.1.remaining ∧
            ∀ parts, (match contentData (offsetOf d n)
                (decodeBodyS d limits fb (offsetOf d n) bd).1 with
             | .error e => ((Except.error e : Except Error (List ByteArray)),
                 (decodeBodyS d limits fb (offsetOf d n) bd).2)
             | .ok bs =>
               match decodeRefsS d limits (decodeBodyS d limits fb (offsetOf d n) bd).2 os with
               | (.error e, q) => (.error e, q)
               | (.ok bss, q) => (.ok (bs :: bss), q)).1 = .ok parts →
              (parts.map ByteArray.size).sum + (match contentData (offsetOf d n)
                (decodeBodyS d limits fb (offsetOf d n) bd).1 with
             | .error e => ((Except.error e : Except Error (List ByteArray)),
                 (decodeBodyS d limits fb (offsetOf d n) bd).2)
             | .ok bs =>
               match decodeRefsS d limits (decodeBodyS d limits fb (offsetOf d n) bd).2 os with
               | (.error e, q) => (.error e, q)
               | (.ok bss, q) => (.ok (bs :: bss), q)).2.1.remaining ≤ bc.1.remaining := by
          intro bd _
          have h1 := hdec bd
          generalize hD : decodeBodyS d limits fb (offsetOf d n) bd = D at h1 ⊢
          rcases hc : contentData (offsetOf d n) D.1 with e | bs
          · exact ⟨Nat.le_trans h1 h0, fun parts h => by cases h⟩
          · simp only
            obtain ⟨dd, hdd, hbs⟩ := contentData_ok hc
            have hch := decodeBodyS_charge (d := d) (limits := limits) (bc := fb)
              (off := offsetOf d n) (body := bd) (r := dd) (by rw [hD]; exact hdd)
            rw [hD] at hch
            obtain ⟨r1, r2⟩ := decodeRefsS_total d limits D.2 os
            rcases hq : decodeRefsS d limits D.2 os with ⟨_ | bss, q⟩
            · rw [hq] at r1
              exact ⟨Nat.le_trans r1 (Nat.le_trans h1 h0), fun parts h => by cases h⟩
            · rw [hq] at r1 r2
              refine ⟨Nat.le_trans r1 (Nat.le_trans h1 h0), fun parts h => ?_⟩
              simp only [Except.ok.injEq] at h
              subst h
              have := r2 bss rfl
              simp only [List.map_cons, List.sum_cons]
              rw [← hbs]
              dsimp only at this hch h1 h0 ⊢
              omega
        rcases body with o | st
        · cases o
          case null => exact absurd rfl hb
          all_goals exact key _ rfl
        · exact key _ rfl
  | bc, .null :: _ | bc, .bool _ :: _ | bc, .int _ :: _ | bc, .real _ :: _
  | bc, .string _ :: _ | bc, .name _ :: _ | bc, .array _ :: _ | bc, .dict _ :: _ =>
    ⟨Nat.le_refl _, fun parts h => by simp [decodeRefsS] at h⟩

/-- One content stream `n` with fetched body `body`, decoded in a session state (rule D3). -/
def contentPart (d : OpenDoc) (limits : Limits) (bc : BC) (n : Nat) (body : IndirectBody) :
    (Except Error (List ByteArray)) × BC :=
  let b := decodeBodyS d limits bc (offsetOf d n) body
  match contentData (offsetOf d n) b.1 with
  | .error e => (.error e, b.2)
  | .ok bs => (.ok [bs], b.2)

/-- `contentPart`: the budget never grows; a decoded part plus the budget left are at most
the budget before. -/
theorem contentPart_total (d : OpenDoc) (limits : Limits) (bc : BC) (n : Nat)
    (body : IndirectBody) :
    (contentPart d limits bc n body).2.1.remaining ≤ bc.1.remaining ∧
    ∀ parts, (contentPart d limits bc n body).1 = .ok parts →
      (parts.map ByteArray.size).sum + (contentPart d limits bc n body).2.1.remaining ≤
        bc.1.remaining := by
  unfold contentPart
  have h1 := decodeBodyS_le d limits bc (offsetOf d n) body
  have hch0 := fun (dd : Decoded) (hdd : (decodeBodyS d limits bc (offsetOf d n) body).1 = .ok dd) =>
    decodeBodyS_charge hdd
  generalize decodeBodyS d limits bc (offsetOf d n) body = D at h1 hch0 ⊢
  simp only
  rcases hc : contentData (offsetOf d n) D.1 with e | bs
  · exact ⟨h1, fun parts h => by cases h⟩
  · refine ⟨h1, fun parts h => ?_⟩
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨dd, hdd, hbs⟩ := contentData_ok hc
    have hch := hch0 dd hdd
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← hbs]
    omega

/-- A page's `/Contents` decoded in a session state (rule D3). -/
def decodeContentsBC (d : OpenDoc) (limits : Limits) (bc : BC) (page : Page) :
    (Except Error (List ByteArray)) × BC :=
  match page.contents with
  | none => (.ok [], bc)
  | some (.array items) => decodeRefsS d limits bc items
  | some (.ref n g) =>
    let f := fetchB d limits bc n g
    match f.1 with
    | .error e => (.error e, f.2)
    | .ok (.obj .null) => (.ok [], f.2)
    | .ok (.obj (.array items)) => decodeRefsS d limits f.2 items
    | .ok body => contentPart d limits f.2 n body
  | some _ =>
    (.error (.malformed (offsetOf d page.num) "/Contents is not a stream or an array"), bc)

/-- `decodeContentsBC`: the budget never grows; the decoded parts plus the budget left are at
most the budget before. -/
theorem decodeContentsBC_total (d : OpenDoc) (limits : Limits) (bc : BC) (page : Page) :
    (decodeContentsBC d limits bc page).2.1.remaining ≤ bc.1.remaining ∧
    ∀ parts, (decodeContentsBC d limits bc page).1 = .ok parts →
      (parts.map ByteArray.size).sum + (decodeContentsBC d limits bc page).2.1.remaining ≤
        bc.1.remaining := by
  unfold decodeContentsBC
  rcases page.contents with _ | o
  · exact ⟨Nat.le_refl _, fun parts h => by
      simp only [Except.ok.injEq] at h; subst h; simp⟩
  · cases o
    case array items => exact decodeRefsS_total d limits bc items
    case ref n g =>
      simp only
      have h0 := (fetchB_sim d limits bc n g).1
      generalize fetchB d limits bc n g = F at h0 ⊢
      rcases F with ⟨f1, fb⟩
      simp only at h0 ⊢
      have key : ∀ body : IndirectBody,
          (contentPart d limits fb n body).2.1.remaining ≤ bc.1.remaining ∧
          ∀ parts, (contentPart d limits fb n body).1 = .ok parts →
            (parts.map ByteArray.size).sum + (contentPart d limits fb n body).2.1.remaining ≤
              bc.1.remaining := fun body =>
        let ⟨c1, c2⟩ := contentPart_total d limits fb n body
        ⟨Nat.le_trans c1 h0, fun parts h => Nat.le_trans (c2 parts h) h0⟩
      rcases f1 with e | (o | st)
      · exact ⟨h0, fun parts h => by cases h⟩
      · cases o
        case null =>
          exact ⟨h0, fun parts h => by simp only [Except.ok.injEq] at h; subst h; simpa using h0⟩
        case array items =>
          obtain ⟨r1, r2⟩ := decodeRefsS_total d limits fb items
          exact ⟨Nat.le_trans r1 h0, fun parts h => Nat.le_trans (r2 parts h) h0⟩
        all_goals exact key _
      · exact key _
    all_goals exact ⟨Nat.le_refl _, fun parts h => by cases h⟩

/-- **Budgeted page contents in a session** (S2, rule D3): the decoded content streams of a
page, in order, every fetch and decode charged to the session's budget. -/
def decodeContentsS (s : Session) (limits : Limits) (page : Page) :
    (Except Error (List ByteArray)) × Session :=
  let r := decodeContentsBC s.doc limits (s.budget, s.cache) page
  (r.1, ⟨s.doc, r.2.1, r.2.2⟩)

/-- **Document-wide bound for a page's contents in a session** (S3): the budget never grows,
the document is kept, and on success the decoded content streams plus the budget left are at
most the session's budget before. -/
theorem decodeContentsS_total (s : Session) (limits : Limits) (page : Page) :
    (decodeContentsS s limits page).2.budget.remaining ≤ s.budget.remaining ∧
    (decodeContentsS s limits page).2.doc = s.doc ∧
    ∀ parts, (decodeContentsS s limits page).1 = .ok parts →
      (parts.map ByteArray.size).sum + (decodeContentsS s limits page).2.budget.remaining ≤
        s.budget.remaining :=
  let ⟨h1, h2⟩ := decodeContentsBC_total s.doc limits (s.budget, s.cache) page
  ⟨h1, rfl, h2⟩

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

/-- Test helper: a decimal from an integer. -/
private def D (i : Int) : Decimal := ⟨i, 0⟩

/-- Test helper: a rectangle as a tuple. -/
private def rt (r : Rect) : Decimal × Decimal × Decimal × Decimal := (r.llx, r.lly, r.urx, r.ury)

/-- Test helper: the open result, summarized. -/
private def summary (b : ByteArray) : String :=
  match openDoc Limits.default b with
  | .ok doc => s!"ok n={doc.pageCount} nums={doc.pages.toList.map Page.num}"
  | .error (.cycle _ m) => s!"cycle {m}"
  | .error (.malformed _ m) => s!"err {m}"
  | .error _ => "err"

/-- Test helper: run a check on the opened document. -/
private def withDoc (b : ByteArray) (p : Doc → Bool) : Bool :=
  match openDoc Limits.default b with
  | .ok doc => p doc
  | .error _ => false

private def onePage : ByteArray := mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R] /Count 1 /MediaBox [0 0 612 792] >>",
  "<< /Type /Page /Parent 2 0 R /Contents 4 0 R >>"]

#guard summary onePage == "ok n=1 nums=[3]"
#guard withDoc onePage fun doc =>
  doc.pages.toList.map (fun p => rt p.mediaBox) == [(D 0, D 0, D 612, D 792)] &&
  !doc.countMismatch &&
  (match doc.pages.toList with
   | [p] => !p.mediaBoxDefaulted && p.rotate == .r0 &&
     (match p.contents with | some (.ref 4 0) => true | _ => false)
   | _ => false)

/-- Three pages in two levels; MediaBox and Rotate inherited, CropBox clipped. -/
private def threePages : ByteArray := mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R 4 0 R] /Count 3 /MediaBox [0 0 595 842] /Rotate 90 >>",
  "<< /Type /Pages /Parent 2 0 R /Kids [5 0 R 6 0 R] /Count 2 /MediaBox [100 200 0 0] >>",
  "<< /Type /Page /Parent 2 0 R >>",
  "<< /Type /Page /Parent 3 0 R /Rotate -180.0 >>",
  "<< /Type /Page /Parent 3 0 R /CropBox [10 10 50 300.5] /Rotate 45 >>"]

#guard summary threePages == "ok n=3 nums=[5, 6, 4]"
#guard withDoc threePages fun doc =>
  doc.pages.toList.map (fun p => rt p.mediaBox) ==
    [(D 0, D 0, D 100, D 200), (D 0, D 0, D 100, D 200), (D 0, D 0, D 595, D 842)] &&
  doc.pages.toList.map (fun p => rt p.cropBox) ==
    [(D 0, D 0, D 100, D 200), (D 10, D 10, D 50, D 200), (D 0, D 0, D 595, D 842)] &&
  doc.pages.toList.map Page.rotate == [.r180, .r0, .r90] &&
  !doc.countMismatch

-- `getPage` is total over `Fin pageCount`.
#guard withDoc threePages fun doc =>
  if h : 2 < doc.pages.size then (doc.getPage ⟨2, h⟩).num == 4 else false

-- A `/Kids` self-cycle and a two-node cycle are `Error.cycle`.
#guard summary (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [2 0 R] /Count 1 >>"]) == "cycle page tree /Kids cycle"
#guard summary (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
  "<< /Type /Pages /Kids [2 0 R] /Count 1 >>"]) == "cycle page tree /Kids cycle"
-- A page shared by two parents is rejected too (rule W2).
#guard summary (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R 3 0 R] /Count 2 >>",
  "<< /Type /Page >>"]) == "cycle page tree /Kids cycle"

-- Missing MediaBox: Letter, flagged (rule A4); missing /Type: leaf by structure (W4).
#guard withDoc (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Kids [3 0 R] /Count 1 >>",
  "<< /Parent 2 0 R >>"]) fun doc =>
  doc.pages.toList.map (fun p => (rt p.mediaBox, p.mediaBoxDefaulted)) ==
    [((D 0, D 0, D 612, D 792), true)]

-- Wrong /Count is data, not an error (rule W7); a dangling kid is skipped (W3).
#guard withDoc (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R 9 0 R] /Count 5 >>",
  "<< /Type /Page >>"]) fun doc =>
  doc.pageCount == 1 && doc.countMismatch && doc.declaredCount == some 5 && doc.skippedKids == 1

-- Indirect /Kids and /MediaBox are resolved one level; a non-reference kid is malformed.
#guard withDoc (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids 3 0 R /Count 1 /MediaBox 5 0 R >>",
  "[4 0 R]",
  "<< /Type /Page /Resources << /Font << >> >> >>",
  "[0 0 0.5 1]"]) fun doc =>
  doc.pages.toList.map (fun p => (rt p.mediaBox, p.resources.isSome)) ==
    [((D 0, D 0, ⟨5, 1⟩, D 1), true)]
#guard summary (mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3] /Count 1 >>"]) ==
  "err page tree node 2: /Kids is not an array of references"
-- /Pages pointing at the catalog: an unexpected /Type.
#guard summary (mkPdf ["<< /Type /Catalog /Pages 1 0 R >>"]) ==
  "err page tree node 1 has an unexpected /Type"


/-- Two pages with content streams: page 1 has `[4 0 R 5 0 R 6 0 R]` (`ABC` in hex, `DEF` in
hex with an indirect `/Filter`, raw `xyz`); page 2 has `/Contents 8 0 R`, an array holding a
dangling reference and `4 0 R`. Object 7 is the name `/ASCIIHexDecode`. -/
private def contentPdf : ByteArray := mkPdf [
  "<< /Type /Catalog /Pages 2 0 R >>",
  "<< /Type /Pages /Kids [3 0 R 9 0 R] /Count 2 /MediaBox [0 0 612 792] >>",
  "<< /Type /Page /Parent 2 0 R /Contents [4 0 R 5 0 R 6 0 R] >>",
  "<< /Length 7 /Filter /AHx >>\nstream\n414243>\nendstream",
  "<< /Length 7 /Filter 7 0 R >>\nstream\n444546>\nendstream",
  "<< /Length 3 >>\nstream\nxyz\nendstream",
  "/ASCIIHexDecode",
  "[20 0 R 4 0 R]",
  "<< /Type /Page /Parent 2 0 R /Contents 8 0 R >>"]

/-- Test helper: bytes as (Latin-1) text. -/
private def asText (b : ByteArray) : String :=
  String.ofList (b.data.toList.map fun (u : UInt8) => Char.ofNat u.toNat)

/-- Test helper: decode page `i`'s contents under budget `rem`; parts as strings, or the
error kind, and the budget left. -/
private def pc (i rem : Nat) : String :=
  match openDoc Limits.default contentPdf with
  | .error _ => "open failed"
  | .ok doc =>
    match doc.pages.toList[i]? with
    | none => "no page"
    | some p =>
      let r := doc.decodeContentsB Limits.default ⟨rem⟩ p
      let s := match r.1 with
        | .ok parts =>
          s!"ok {parts.map asText}"
        | .error (.limitExceeded k) => s!"limit {reprStr k}"
        | .error (.malformed _ m) => s!"err {m}"
        | .error _ => "err"
      s!"{s} rem={r.2.remaining}"

-- Budget exactly hit by the three parts (3 + 3 + 3).
#guard pc 0 9 == "ok [ABC, DEF, xyz] rem=0"
-- The raw third part does not fit what is left (2 of 8).
#guard pc 0 8 == "limit SafePdf.LimitKind.decodedTotalBytes rem=2"
-- The second part's decoder hits the remaining budget (1) and is charged it.
#guard pc 0 4 == "limit SafePdf.LimitKind.decodedTotalBytes rem=0"
-- Indirect /Contents array with a dangling reference (skipped).
#guard pc 1 100 == "ok [ABC] rem=97"
-- `decodeStreamOf` on a non-stream object.
#guard (match openDoc Limits.default contentPdf with
  | .ok doc => match (doc.decodeStreamOf Limits.default ⟨10⟩ 7 0).1 with
    | .error (.malformed _ "not a stream") => true
    | _ => false
  | .error _ => false)

/-! ### Sessions (task 4.5) -/

/-- Test helper: open `contentPdf` in a session (`openDocS`) under total budget `rem` and decode
page `i`'s contents in it (`decodeContentsS`): parts or error kind, and the budget left. -/
private def pcS (i rem : Nat) : String :=
  let lim : Limits := { Limits.default with maxDecodedTotalBytes := rem }
  match openDocS lim contentPdf with
  | .error _ => "open failed"
  | .ok (doc, s) =>
    match doc.pages.toList[i]? with
    | none => "no page"
    | some p =>
      let r := decodeContentsS s lim p
      let t := match r.1 with
        | .ok parts => s!"ok {parts.map asText}"
        | .error (.limitExceeded k) => s!"limit {reprStr k}"
        | .error (.malformed _ m) => s!"err {m}"
        | .error _ => "err"
      s!"{t} rem={r.2.budget.remaining}"

-- Classic xref tables: opening and walking decode nothing, so the session budget is the whole
-- budget, and the contents are charged exactly as by `decodeContentsB`.
#guard pcS 0 9 == "ok [ABC, DEF, xyz] rem=0"
#guard pcS 0 8 == "limit SafePdf.LimitKind.decodedTotalBytes rem=2"
#guard pcS 1 100 == "ok [ABC] rem=97"
-- `openDocS` walks the same page tree as `openDoc`.
#guard (match openDocS Limits.default threePages, openDoc Limits.default threePages with
  | .ok (d1, s), .ok d2 =>
    d1.pages.toList.map Page.num == d2.pages.toList.map Page.num &&
      s.budget.remaining == Limits.default.maxDecodedTotalBytes
  | _, _ => false)
-- `decodeStreamS` on a non-stream object.
#guard (match openDocS Limits.default contentPdf with
  | .ok (_, s) => match (decodeStreamS s Limits.default 7 0).1 with
    | .error (.malformed _ "not a stream") => true
    | _ => false
  | .error _ => false)


end Tests

end SafePdf.Core.Doc
