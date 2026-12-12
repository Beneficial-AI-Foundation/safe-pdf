import SafePdf.Shell.FfiMarks

/-!
# The C API's notes (task 16.5)

Plan.md §6 Phase 16 ("Notes UX"; exit criterion M16 (1), (3), (4)). The exports of
`SafePdf.Shell.FfiMarks` the macOS app's note icon and note editor call, driven as the C side
(`macos/safepdf_marks.c`) drives them, on the write fixture (`Tests/fixtures-write/annots/
text.pdf`, two 300 × 200 pages: not US Letter, so the page boxes matter):

* `moveNote`: a drag sealed on the press and merged is one undo step; a point note moves its
  point, a quad note only its icon (`Mark.iconMoved`, the listed leader line); a highlight is
  not moved as a note; undo puts the icon back;
* the moved notes survive `saveBuild` and a new store of the saved bytes (the C7 read-back);
  since the Phase 13 merge the handles are the macOS app's: a document opened through the
  worker (`Ffi.V2.openBytes`, the store from its facts, `createDoc`) and Save through the
  workers (`saveBuild` then `strictCheck`); the suite is skipped without a built worker;
* XFDF export and `xfdfImport` round-trip a moved note, and an unmoved quad note near the
  page's right edge imports unmoved — the import places icons in the document's page boxes
  (without them, US Letter, it would come back moved);
* `noteEvent`: the editor's mode kept in the handle, `Note.step`'s effects in their codes, the
  mode kept across an edit and undo, an unknown event refused;
* `noteGlyph`: the paths have one segment per `Core.Write.Annots.noteGlyph` segment.
-/

namespace SafePdf.Tests.FfiMarksNotes

open SafePdf SafePdf.Core
open SafePdf.Shell.FfiMarks

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) (detail : String := "") : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL ffi-marks-notes: {what} {detail}"
  return 1

/-- The fixture (two 300 × 200 pages). -/
def fixture : System.FilePath := "Tests" / "fixtures-write" / "annots" / "text.pdf"

/-- A fixed save / export date. -/
def date : String := "D:20261204120000Z"

/-- The mark `id` of a handle's store. -/
def markOf (h : Handle) (id : USize) : Option Shell.App.Marks.Mark := h.store.find? id.toNat

/-- The icon box of mark `id` (`Mark.iconBox` in its page's box). -/
def iconOf (h : Handle) (id : USize) : Option Raster.Geom.Box :=
  (markOf h id).bind fun m => m.iconBox (boxOf h m.page)

/-- The notes of a store, oldest first. -/
def notesOf (h : Handle) : List Shell.App.Marks.Mark :=
  h.store.marks.toList.filter (·.isNote)

/-- The undo depth. -/
def depth (h : Handle) : Nat := h.hist.past.length

/-- One note-editor step: the mode numbers and the effects (code, id, text). -/
def step (h : Handle) (code : UInt8) (id : USize := 0) (text : String := "") :
    Except String (Handle × List Nat × List (Nat × Nat × String)) := do
  let (h', nums, texts) ← noteEvent h code id text
  let ns := nums.toList.map (·.toNat)
  let rec pairs : List Nat → List (Nat × Nat)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []
  let ps := pairs (ns.drop 2)
  return (h', ns.take 2, (ps.zip texts.toList).map fun ((c, i), t) => (c, i, t))

/-- The worker executable (absolute: the worker runs with `/` as working directory). -/
def workerExe : IO (Option System.FilePath) := do
  let p : System.FilePath := ".lake/build/bin/worker"
  if ← p.pathExists then return some (← IO.FS.realPath p) else return none

/-- A store handle of `bytes` as the macOS app makes it: the document opened through the worker
`exe` (`Ffi.V2.openBytes`), the store from its facts (`createDoc`). -/
def create (exe : System.FilePath) (bytes : ByteArray) : IO (Except String Handle) := do
  try
    let d ← Shell.Ffi.V2.openBytes bytes exe.toString 0 0 0 "" 0
    return .ok (createDoc d)
  catch e => return .error (toString e)

/-- The suite (see the module doc). -/
def run : IO Nat := do
  let some exe ← workerExe
    | IO.println "  skip ffi-marks-notes: no worker (lake build worker)"; return 0
  let bytes ← IO.FS.readBinFile fixture
  let .ok h0 ← create exe bytes | check "create" false
  let mut f := 0
  let some pb0 := pageBoxOf h0 0 | check "page box" false
  f := f + (← check "the fixture's page is not US Letter" (pb0 == ⟨0, 0, 300, 200⟩))
  -- a point note, a highlight with its comment, and a note on quads near the right edge
  let pt : FloatArray := ⟨#[50, 150]⟩
  let .ok (h, pn) := addNote h0 0 0 "point" 0 pt | check "add point note" false
  let .ok (h, hl) := addHighlight h 0 2 ⟨#[38, 114, 210, 136]⟩ | check "add highlight" false
  let .ok (h, cm) := addComment h hl "comment" | check "add comment" false
  let .ok (h, en) := addNote h 0 0 "edge" 1 ⟨#[200, 180, 290, 196]⟩ | check "add edge note" false
  f := f + (← check "the edge note's icon is clamped into the page"
    (iconOf h en == some ⟨286, 182, 300, 196⟩) (reprStr (iconOf h en)))
  -- one drag: seal on the press, merged steps
  let d0 := depth h
  let h := sealStep h
  let .ok (h, _) := moveNote h pn 5 (-5) 1 | check "drag step 1" false
  let .ok (h, _) := moveNote h pn 5 (-5) 1 | check "drag step 2" false
  let .ok (h, _) := moveNote h pn 5 (-5) 1 | check "drag step 3" false
  f := f + (← check "one drag is one undo step" (depth h == d0 + 1) s!"{d0} -> {depth h}")
  f := f + (← check "the point note moved by the drag"
    ((markOf h pn).map (·.kind.same (.note "point" (.point ⟨65, 135⟩))) == some true))
  let h := sealStep h
  let .ok (h, _) := moveNote h cm 40 30 1 | check "move the comment" false
  f := f + (← check "a sealed press starts a step of its own" (depth h == d0 + 2))
  f := f + (← check "the comment's icon moved, its quads and its tie kept"
    ((markOf h cm).any (·.iconMoved) && iconOf h cm == some ⟨250, 152, 264, 166⟩ &&
      (markOf h cm).map (·.quads) == some [⟨38, 114, 210, 136⟩] &&
      (((markOf h hl).bind h.store.commentOf).map (·.id)) == some cm.toNat)
    (reprStr (iconOf h cm)))
  f := f + (← check "the moved comment's leader line"
    ((markOf h cm).bind (leaderOf pb0) == some (⟨210, 136⟩, ⟨250, 152⟩)))
  f := f + (← check "a highlight is not moved as a note"
    (match moveNote h hl 1 1 0 with | .error _ => true | .ok _ => false))
  f := f + (← check "a NaN offset is refused"
    (match moveNote h pn (0 / 0) 1 0 with | .error _ => true | .ok _ => false))
  -- the listing carries the moved flag and the leader line (the last 6 numbers of a mark)
  let (ids, _, _) := list h 0 0
  f := f + (← check "listed" (ids.size == 4))
  match markOf h cm with
  | none => f := f + (← check "the comment is listed" false)
  | some c =>
    let mf := h.store.markFacts (Shell.App.Xfdf.CommentIndex.ofStore h.store).commentOf
    let changed : Std.TreeSet Nat compare := h.store.changedSaved.foldl (fun t m => t.insert m.id) ∅
    let cmNums := (markNums h mf changed c).toList
    f := f + (← check "the comment's listed numbers end with moved and its leader"
      (cmNums.drop (cmNums.length - 6) == [1, 1, 210, 136, 250, 152])
      (reprStr (cmNums.drop (cmNums.length - 6))))
  -- undo puts the icon back; redo moves it again; the editor's mode is kept
  let .ok (hu, _) := undoRedo h 1 | check "undo" false
  f := f + (← check "undo: the comment's icon is back" (!(markOf hu cm).any (·.iconMoved)))
  let .ok (h, _) := undoRedo hu 0 | check "redo" false
  f := f + (← check "redo: moved again" ((markOf h cm).any (·.iconMoved)))
  -- save and a new store of the saved bytes: the moved places survive
  match ← saveBuild h ByteArray.empty date 0 with
  | .error (_, e) => f := f + (← check "save" false e)
  | .ok (out, _, _) =>
    match ← create exe out with
    | .error e => f := f + (← check "reopen" false e)
    | .ok h2 =>
      let ns := notesOf h2
      let pnote := ns.find? (·.text == "point")
      let cnote := ns.find? (·.text == "comment")
      let enote := ns.find? (·.text == "edge")
      f := f + (← check "reopen: the point note at its new place"
        (pnote.any (·.kind.same (.note "point" (.point ⟨65, 135⟩)))))
      f := f + (← check "reopen: the comment's icon at its new place, still the comment"
        (cnote.any (·.iconMoved) && cnote.bind (·.iconBox pb0) == some ⟨250, 152, 264, 166⟩ &&
          cnote.any (h2.store.isComment ·)))
      f := f + (← check "reopen: the edge note unmoved" (enote.any (!·.iconMoved)))
      Shell.Ffi.V2.shutdown h2.doc
  -- XFDF: export, import into a fresh store of the same document
  match ← xfdfExport h "text.pdf" date 0 with
  | .error e => f := f + (← check "export" false e)
  | .ok xml =>
    match xfdfImport h0 xml with
    | .error e => f := f + (← check "import" false e)
    | .ok (hi, counts, _) =>
      f := f + (← check "import: the four marks" (counts.toList.take 1 == [4]))
      let ns := notesOf hi
      let cnote := ns.find? (·.text == "comment")
      let enote := ns.find? (·.text == "edge")
      f := f + (← check "import: the moved comment's icon at its place"
        (cnote.bind (·.iconBox pb0) == some ⟨250, 152, 264, 166⟩ && cnote.any (·.iconMoved)))
      f := f + (← check "import: the edge note is unmoved (the page boxes place its icon)"
        (enote.any (!·.iconMoved) && enote.bind (·.iconBox pb0) == some ⟨286, 182, 300, 196⟩)
        (reprStr (enote.map (·.kind))))
      -- the same file read with US Letter boxes would place the edge note's icon explicitly
      let letter := Shell.App.Xfdf.readXfdf {} xml (pages := some 2)
      f := f + (← check "without the page boxes the edge note would come back moved"
        (match letter with
         | .ok r => r.items.any fun it =>
           let m : Shell.App.Marks.Mark := ⟨0, it.page, it.color, it.kind⟩
           m.text == "edge" && m.iconMoved
         | .error _ => false))
  -- the editor's modes
  match step h 0 pn with
  | .error e => f := f + (← check "open" false e)
  | .ok (h, m, fx) =>
    f := f + (← check "open: read-only first" (m == [1, pn.toNat] &&
      fx == [(5, pn.toNat, "point"), (7, 0, "")]) (reprStr (m, fx)))
    match step h 1 with
    | .error e => f := f + (← check "double click" false e)
    | .ok (h, m, fx) =>
      f := f + (← check "double click: edit" (m == [2, pn.toNat] && fx == [(8, 0, "")]))
      -- an edit elsewhere and its undo keep the mode
      let kept := (recolor h hl 1 >>= fun (h1, _) => undoRedo h1 1).map fun (h2, _) =>
        noteModeOf h2
      f := f + (← check "the mode survives an edit and its undo"
        (match kept with | .ok a => a == #[2, pn] | .error _ => false))
      match step h 5 with
      | .error e => f := f + (← check "newline" false e)
      | .ok (h, m, fx) =>
        f := f + (← check "⌘Return: a newline" (m == [2, pn.toNat] && fx == [(3, 0, "")]))
        match step h 3 0 "point\nmore" with
        | .error e => f := f + (← check "enter" false e)
        | .ok (h, m, fx) =>
          f := f + (← check "Return saves, back to view" (m == [1, pn.toNat] &&
            fx == [(0, pn.toNat, "point\nmore"), (7, 0, "")]) (reprStr fx))
          match step h 8 0 "point\nmore" with
          | .error e => f := f + (← check "click-away" false e)
          | .ok (h, m, fx) =>
            f := f + (← check "click-away in view closes" (m == [0, 0] && fx == [(4, 0, "")])
              (reprStr fx))
            f := f + (← check "an unknown event is refused"
              (match noteEvent h 12 0 "" with | .error _ => true | .ok _ => false))
  -- the glyph's paths: one segment per glyph segment
  let (_, paths) := noteGlyph 0
  let segs (s : String) : Nat := ((s.splitOn " ").filter fun w => w ∈ ["M", "L", "C", "Z"]).length
  let g := Core.Write.Annots.noteGlyph
  f := f + (← check "the glyph's path texts have the glyph's segments"
    (paths.toList.map segs == [g.body.length, g.fold.length, 2 * g.lines.length]))
  Shell.Ffi.V2.shutdown h0.doc
  return f

end SafePdf.Tests.FfiMarksNotes
