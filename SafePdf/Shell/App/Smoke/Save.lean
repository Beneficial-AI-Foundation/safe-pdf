import SafePdf.Shell.App.Smoke.Basic

/-!
# Viewer smoke drivers: the save, reopen, edit, encrypted-save and XFDF steps (task 17.4a)

Plan.md §6 "Phase 17 — Capability theorems" (ledger Decisions 17.1 §8): the scripted smoke
steps of `scripts/viewer-smoke.sh`, moved out of `SafePdf.Shell.App.Viewer` so that the shipped
`viewer` contains no test driver. Only the test executable `viewer-test`
(`apps/SafePdfViewerTest.lean`, `SafePdf.Shell.App.Smoke.Main`) imports these modules; the
dispatcher of the steps is `SafePdf.Shell.App.Viewer.Smoke.smoke`.
-/

namespace SafePdf.Shell.App.Viewer.Smoke

open SafePdf.Shell
open SafePdf.Core.Doc (Doc)
open SafePdf.Core.Raster (Clip.Image)
open SafePdf.Core.Raster.Geom (Pt Box rotAdd toPage toScreen)

/-- Shared helpers of the save smoke steps (task 9.5c). -/
structure SaveKit where
  /-- `R G B` of the shown page image at a page point. -/
  px : Pt → IO String
  /-- Press and release button 1 at a window position. -/
  clickAt : String × String → IO Unit
  /-- The `-state` of a menubar command's entry. -/
  menuState : Menu.Cmd → IO String
  /-- The window title starts with `* ` (unsaved marks). -/
  star : IO Bool
  /-- Size of a file (0 when missing). -/
  size : String → IO Nat
  /-- The last question asked (`::safepdf::lastAsk`). -/
  lastAsk : IO String
  /-- The status line. -/
  status : IO String

/-- The helpers of `SaveKit`. -/
def saveKit (st : IO.Ref State) : SaveKit where
  px p := do
    let s ← st.get
    let some bx := shownBox s | return "<no page>"
    let q := toScreen s.shownZoom s.shownRot bx p
    try run [photoOf s.page, "get", toString q.x.floor, toString q.y.floor]
    catch _ => pure "<outside>"
  clickAt pos := do
    sendEvent ".c" "<ButtonPress-1>" ["-x", pos.1, "-y", pos.2]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2]
  menuState c := do
    let some (m, i) := Menu.locate c | return "?"
    run [m, "entrycget", toString i, "-state"]
  star := return (← run ["wm", "title", "."]).startsWith "* "
  size p := do
    try return (← (p : System.FilePath).metadata).byteSize.toNat catch _ => return 0
  lastAsk := run ["set", "::safepdf::lastAsk"]
  status := run [".status", "cget", "-text"]

/-- Adds a note at page point `(x, y)` of the shown page through the context menu, with
`text` (typed in edit mode, Save, then Escape closes the editor). -/
def smokeNoteAt (st : IO.Ref State) (x y : Rat) (text : String) : IO Unit := do
  let some npos ← boxWindowPos st ⟨x, y, x, y⟩ | return
  sendEvent ".c" "<ButtonPress-3>" ["-x", npos.1, "-y", npos.2]
  discard <| run [Menu.popPath, "invoke", Menu.Cmd.addNote.label]
  discard <| run ["update", "idletasks"]
  discard <| run [".note.t", "insert", "end", text]
  discard <| run [".note.b.save", "invoke"]
  -- Task 16.4: Save shows the note in view mode; Escape there closes the editor.
  discard <| run ["::safepdf::noteEv", "escape"]

/-- The note text of the save smoke steps (Tcl metacharacters and non-ASCII). -/
def smokeNoteText : String := "Saved note [exit 7] $HOME {x\" ü ✓"

/-- Our marks in the PDF file `path`, read back through the strict parser: (count, distinct
ids), or the error. -/
def fileMarks (path : String) : IO String := do
  try
    let bytes ← IO.FS.readBinFile path
    match SafePdf.Api.openBytes bytes { allowRepair := false } with
    | .ok d =>
      let ms := Save.readMarks d.doc limits
      return s!"{ms.length} {(ms.map (·.id)).eraseDups.length}"
    | .error e => return s!"error {e.message}"
  catch e => return s!"error {e}"

/-! ### The smoke test's in-process comparisons (task 13.16)

Only the test executable `viewer-test` contains these (the shipped `viewer` reaches no parser,
interpreter or renderer: the reach guard, `scripts/envscan.lean --reach`): they compare the
worker's answers with a parse of this process and read a saved file back. -/

namespace SmokeLocal

/-- **A parse of the open document in this process, for the smoke test's comparisons only**
(task 13.14b): the in-process fallback's parse, else the open document's bytes parsed here
(`SafePdf.Api.openBytes`, the worker's own call). -/
def doc (st : IO.Ref State) : IO (Option Doc) := do
  let s ← st.get
  if let some d := s.parsed then return some d
  let some o := s.doc | return none
  match ← IO.lazyPure fun _ => SafePdf.Api.openBytes o.bytes { limits } with
  | .ok d => return some d.doc
  | .error _ => return none

/-- Page `p` of `d` rendered in this process (`Fallback.InProcess.render`, the worker's call),
its image. -/
def render (d : Doc) (p : Nat) (zoom : Rat) (rot : SafePdf.Core.Doc.Rotation)
    (subst : SafePdf.Core.Raster.Subst.SubstFonts)
    (oc : Option SafePdf.Core.Doc.OptionalContent.State) : IO (Except SafePdf.Error Clip.Image) :=
  IO.lazyPure fun _ => (Fallback.InProcess.render limits d p zoom rot subst oc).map (·.image)

/-- Page `p`'s full text and number of links read in this process (`none`/0 when it fails). -/
def textAndLinks (d : Doc) (p : Nat) (oc : Option SafePdf.Core.Doc.OptionalContent.State) :
    Option String × Nat :=
  let text := match Fallback.InProcess.pageText limits d p oc with
    | .ok ix => some (Select.fullText ix.cells)
    | .error _ => none
  (text, (Links.pageLinks d limits p).size)

end SmokeLocal

/-- Smoke steps of the save flow (`SAFEPDF_VIEWER_SMOKE_MODE=save`, tasks 9.5c, 9.r2) on a copy
of the text PDF of `smokeText` (substitute fonts off): nothing unsaved at first; a highlight on
`world` and a note at (300, 400) make the title start with `* ` and enable Save; Quit, Ctrl+W
and the window's close button (its `WM_DELETE_WINDOW` script) answered Cancel keep everything
(the unsaved-changes prompt asked each time); Ctrl+S asks before the first overwrite —
answered Cancel nothing is written, answered Overwrite the marks are written **into the opened
file** (its original bytes a prefix of the result), which is reopened (2 saved marks, title
without `*`, Save disabled), the highlight now drawn by the renderer from its appearance
stream (pixels yellow, no canvas note icon) and the note text restored (a copy of the file
goes to `first.pdf`); a second Ctrl+S has nothing to save (size unchanged); the saved
highlight can be selected; a new highlight on `safe` + Ctrl+S appends to the same file
without a question (3 marks, distinct ids, read back strictly); File → Save As… (`autoPath`)
writes `saveas.pdf` and opens it; with a new note, Ctrl+S on a read-only `saveas.pdf` is
refused (status, file unchanged), and on a `saveas.pdf` changed on disk (bytes appended
behind the viewer's back) refused with the changed-on-disk question (answered Cancel: file
unchanged, the note still unsaved); then Ctrl+W answered Don't Save closes without saving
and leaves `saveas.pdf` byte for byte as it was. Results in `save.txt`. -/
def smokeSave (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let boxOf (q : String) : Option Box := do
    let (a, b) ← (ix.hits (Select.normQuery q))[0]?
    (Select.rangeBoxes ix.cells a b).head?
  let (some world, some safe) := (boxOf "world", boxOf "safe") |
    throw (IO.userError "words not found")
  let worldC : Pt := ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩
  out := out.push s!"world-box: {num world.llx} {num world.lly} {num world.urx} {num world.ury}"
  let orig := (← st.get).path.getD ""
  let origBytes ← IO.FS.readBinFile orig
  out := out.push s!"dirty0: {(← st.get).marks.dirty} {← k.star} {← k.menuState .save} {← run ["::safepdf::btnState", ".bar.save"]}"
  -- 1. A highlight and a note.
  let some wpos ← boxWindowPos st world | throw (IO.userError "world not shown")
  for _ in [0:2] do k.clickAt wpos
  sendEvent ".bar.highlight" "<ButtonPress-1>" ["-x", "16", "-y", "16"]
  sendEvent ".bar.highlight" "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  smokeNoteAt st 300 400 smokeNoteText
  out := out.push s!"dirty1: {(← st.get).marks.dirty} {← k.star} {← k.menuState .save} {← run ["::safepdf::btnState", ".bar.save"]} {(← st.get).marks.marks.size}"
  -- 2. Quit, Close and the window's close button answered Cancel.
  discard <| run ["set", "::safepdf::autoAnswer", "cancel"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.quit.label]
  discard <| run ["update"]
  out := out.push s!"quit-cancel: {← run ["winfo", "exists", "."]} {(← st.get).marks.dirty} {(← k.lastAsk).startsWith "2 mark(s) on text.pdf are not saved"}"
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-w>"
  out := out.push s!"close-cancel: {(← st.get).doc.isSome} {(← k.lastAsk).startsWith "2 mark(s)"}"
  let wmDelete ← run ["wm", "protocol", ".", "WM_DELETE_WINDOW"]
  out := out.push s!"wm-delete: {wmDelete}"
  discard <| run ["set", "::safepdf::lastAsk", ""]
  discard <| Run.Tk.eval wmDelete
  discard <| run ["update"]
  out := out.push s!"wm-close-cancel: {← run ["winfo", "exists", "."]} {(← st.get).doc.isSome} {(← st.get).marks.dirty} {(← k.lastAsk).startsWith "2 mark(s) on text.pdf are not saved. Save them before quitting?"}"
  -- 3. Ctrl+S: the first overwrite asks; Cancel writes nothing, Overwrite writes into the
  -- opened file and reopens it.
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"overwrite-cancel: {(← IO.FS.readBinFile orig).data == origBytes.data} {(← st.get).marks.dirty} {(← k.lastAsk).startsWith "Save 2 new or changed mark(s) into text.pdf?"} {((← k.lastAsk).splitOn "first revision").length == 2}"
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  let s1 ← st.get
  let bytes1 ← IO.FS.readBinFile orig
  out := out.push s!"saved-path: {s1.path == some orig} {decide (bytes1.size > origBytes.size)} {Save.isPrefix origBytes bytes1}"
  out := out.push s!"after-save: {s1.marks.marks.size} {s1.marks.saved.length} {s1.marks.dirty} {← k.star} {← k.menuState .save}"
  out := out.push s!"world-after-save: {← k.px worldC}"
  out := out.push s!"note-after-save: {(s1.marks.marks.toList.find? (·.isNote)).map (·.text) == some smokeNoteText} {← tagCount "note"}"
  out := out.push s!"status-after-save: {← k.status}"
  IO.FS.writeBinFile (file "first.pdf") bytes1
  -- 4. Nothing new: nothing written.
  let size1 ← k.size orig
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"save-nothing: {(← k.status).startsWith "no unsaved marks"} {size1 == (← k.size orig)}"
  -- 5. The saved highlight can be selected (its edits are `smokeEdit`'s, task 9.5g).
  k.clickAt wpos
  out := out.push s!"saved-selected: {(← st.get).markSel.isSome}"
  sendKey "Escape"
  -- 6. A new highlight, saved into the same file (no question, no duplicates). Any question
  -- would get the answer `unexpected` (= Cancel) and show in lastAsk.
  let some spos ← boxWindowPos st safe | throw (IO.userError "safe not shown")
  for _ in [0:2] do k.clickAt spos
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  out := out.push s!"dirty2: {(← st.get).marks.dirty} {← k.star}"
  discard <| run ["set", "::safepdf::autoAnswer", "unexpected"]
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-s>"
  let s2 ← st.get
  out := out.push s!"second-save: {s2.path == some orig} {s2.marks.marks.size} {s2.marks.dirty} {(← k.lastAsk).isEmpty}"
  out := out.push s!"file-marks: {← fileMarks orig}"
  -- 7. Save As (no new marks: a copy).
  discard <| run ["set", "::safepdf::autoPath", file "saveas.pdf"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.saveAs.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  out := out.push s!"save-as: {(← st.get).path == some (file "saveas.pdf")} {(← k.size (file "saveas.pdf")) == (← k.size orig)} {(← st.get).marks.marks.size} {(← st.get).marks.dirty}"
  -- 8. A new note; Ctrl+S on a read-only file is refused.
  let sa := file "saveas.pdf"
  let saBytes ← IO.FS.readBinFile sa
  smokeNoteAt st 400 200 "discard me"
  out := out.push s!"dirty3: {(← st.get).marks.dirty} {← k.star}"
  let mode ← Run.Tk.cmd ["file", "attributes", sa, "-permissions"]
  discard <| Run.Tk.cmd ["file", "attributes", sa, "-permissions", "0444"]
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"read-only: {(← k.status).startsWith "cannot save: saveas.pdf is read-only"} {(← IO.FS.readBinFile sa).data == saBytes.data} {(← st.get).marks.dirty} {(← k.lastAsk).isEmpty}"
  discard <| Run.Tk.cmd ["file", "attributes", sa, "-permissions", mode]
  -- 9. Changed on disk behind the viewer's back: refused, Save As… offered (Cancel).
  let tampered := saBytes ++ "% changed by another program\n".toUTF8
  IO.FS.writeBinFile sa tampered
  discard <| run ["set", "::safepdf::autoAnswer", "cancel"]
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"changed-on-disk: {(← k.lastAsk).startsWith "saveas.pdf was changed on disk"} {(← IO.FS.readBinFile sa).data == tampered.data} {(← st.get).marks.dirty} {(← k.status).startsWith "not saved: saveas.pdf changed on disk"}"
  IO.FS.writeBinFile sa saBytes
  -- 10. Close answered Don't Save: closed, the file untouched.
  discard <| run ["set", "::safepdf::autoAnswer", "dontsave"]
  sendEvent ".c" "<Control-Key-w>"
  out := out.push s!"close-discard: {(← st.get).doc.isNone} {(← k.lastAsk).startsWith "1 mark(s) on saveas.pdf"} {← fileMarks sa} {(← IO.FS.readBinFile sa).data == saBytes.data}"
  IO.FS.writeFile (file "save.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of reopening a saved file (`SAFEPDF_VIEWER_SMOKE_MODE=reopen`, task 9.5c) on
the `text.pdf` that `smokeSave` overwrote: its 3 marks are restored (saved, title without
`*`), the highlight pixels are yellow (renderer), the note has no canvas icon but a click on
its place opens its popup with the saved text; after a new highlight (select all) Save As onto
the opened file answered No writes nothing, Yes appends; a further note, Quit answered Cancel
keeps the window (the unsaved-changes prompt asked, `quit-ask`), and Quit answered Save saves
into the same file (no further question: this session wrote it) and quits (task 9.r2: the
save on quit is the prompt's answer, never silent). Results in `reopen.txt` (written before
the quit). -/
def smokeReopen (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let some world := ((ix.hits (Select.normQuery "world"))[0]?).bind fun (a, b) =>
      (Select.rangeBoxes ix.cells a b).head? | throw (IO.userError "world not found")
  let worldC : Pt := ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩
  let s0 ← st.get
  out := out.push s!"restored: {s0.marks.marks.size} {s0.marks.saved.length} {s0.marks.dirty} {← k.star} {(← k.status).endsWith "3 saved marks restored from the file"}"
  out := out.push s!"world-px: {← k.px worldC}"
  let note := s0.marks.marks.toList.find? (·.isNote)
  out := out.push s!"note-text: {(note.map (·.text)) == some smokeNoteText} {← tagCount "note"}"
  -- A click on the note's place (drawn by the renderer) opens its popup.
  if let some m := note then
    if let some bx := shownBox s0 then
      if let some ib := m.iconBox bx then
        if let some pos ← boxWindowPos st ib then k.clickAt pos
  discard <| run ["update", "idletasks"]
  let shown ← try run [".note.t", "get", "1.0", "end - 1 chars"] catch _ => pure "<none>"
  out := out.push s!"note-popup: {← run ["winfo", "exists", ".note"]} {shown == smokeNoteText}"
  discard <| run ["destroy", ".note"]
  -- A new highlight; Save As onto the opened file: No, then Yes.
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.selectAll.label]
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  let path := (← st.get).path.getD ""
  let size0 ← k.size path
  out := out.push s!"dirty1: {(← st.get).marks.dirty} {← k.star}"
  discard <| run ["set", "::safepdf::autoPath", path]
  discard <| run ["set", "::safepdf::autoAnswer", "no"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.saveAs.label]
  out := out.push s!"overwrite-no: {size0 == (← k.size path)} {(← k.lastAsk).startsWith "Overwrite the opened file text.pdf?"} {(← st.get).marks.dirty}"
  discard <| run ["set", "::safepdf::autoAnswer", "yes"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.saveAs.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  out := out.push s!"overwrite-yes: {decide ((← k.size path) > size0)} {(← st.get).marks.dirty} {(← st.get).marks.marks.size} {← fileMarks path}"
  -- One more note; Quit answered Cancel keeps the window, Save saves (no further question:
  -- this session wrote the file) and quits.
  smokeNoteAt st 100 100 "before quit"
  out := out.push s!"dirty2: {(← st.get).marks.dirty} {← k.star}"
  discard <| run ["set", "::safepdf::autoAnswer", "cancel"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.quit.label]
  discard <| run ["update"]
  out := out.push s!"quit-ask: {← run ["winfo", "exists", "."]} {(← st.get).marks.dirty} {(← k.lastAsk).startsWith "1 mark(s) on text.pdf are not saved. Save them before quitting?"}"
  IO.FS.writeFile (file "reopen.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["set", "::safepdf::autoAnswer", "save"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.quit.label]

/-- Smoke steps of editing saved marks (`SAFEPDF_VIEWER_SMOKE_MODE=edit`, task 9.5g) on the
`text-annotated.pdf` left by `smokeReopen` (5 saved marks: highlights on `world`, `safe` and
the whole page, two notes). A click on `world` selects the whole-page highlight (the newest),
Delete removes it; a click on `world` then selects its highlight, which is recoloured green
(the pages are rendered from the preview at once: the pixels turn green) and gets a comment
(the edit bubble's Comment); the `safe` highlight is deleted (white again); the first note's
text is edited. Ctrl+S (the opened file: answered Overwrite) writes one update and reopens: 4 marks,
nothing unsaved, the comment restored with its id and the highlight's colour, the note text
and the colours as edited, each id once in the file. Then a second round on top: the world
highlight back to blue and its comment deleted, Ctrl+S, reopened: 3 marks. Results in
`edit.txt` (world/safe boxes for the external `mutool` check). -/
def smokeEdit (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let boxOf (q : String) : Option Box := do
    let (a, b) ← (ix.hits (Select.normQuery q))[0]?
    (Select.rangeBoxes ix.cells a b).head?
  let (some world, some safe) := (boxOf "world", boxOf "safe") |
    throw (IO.userError "words not found")
  let ctr (b : Box) : Pt := ⟨(b.llx + b.urx) / 2, (b.lly + b.ury) / 2⟩
  -- Tinted (coloured) pixels among 7 × 3 points inside a box: 0 without a highlight.
  let tinted (b : Box) : IO Nat := do
    let mut n := 0
    for i in [1:8] do
      for j in [1:4] do
        let q : Pt := ⟨b.llx + (b.urx - b.llx) * i / 8, b.lly + (b.ury - b.lly) * j / 4⟩
        let cs := ((← k.px q).splitOn " ").filterMap String.toNat?
        if cs.length == 3 && (cs.foldl max 0) - (cs.foldl min 255) > 40 then n := n + 1
    return n
  out := out.push s!"world-box: {num world.llx} {num world.lly} {num world.urx} {num world.ury}"
  out := out.push s!"safe-box: {num safe.llx} {num safe.lly} {num safe.urx} {num safe.ury}"
  let path := (← st.get).path.getD ""
  let s0 ← st.get
  out := out.push s!"restored: {s0.marks.marks.size} {s0.marks.dirty} {← k.star}"
  let some wpos ← boxWindowPos st world | throw (IO.userError "world not shown")
  let some spos ← boxWindowPos st safe | throw (IO.userError "safe not shown")
  -- 1. The whole-page highlight (newest, on top) is deleted.
  k.clickAt wpos
  let selAll := (← st.get).markSel
  sendKey "Delete"
  out := out.push s!"del-all: {(← st.get).marks.marks.size} {(← st.get).marks.dirty} {← k.star} {(← st.get).previewing} {(selAll.bind (← st.get).marks.find?).isNone}"
  -- 2. The world highlight: recoloured green, then a comment.
  discard <| run ["after", "600"]
  k.clickAt wpos
  let wid := (← st.get).markSel.getD 0
  discard <| run [".menubar.edit.hl", "invoke", Marks.Color.green.label]
  out := out.push s!"recolour: {((← st.get).marks.find? wid).map (·.color.name)} {← k.px (ctr world)}"
  addNote st none
  discard <| run ["update", "idletasks"]
  discard <| run [".note.t", "insert", "end", "Comment ✓ [x]"]
  discard <| run [".note.b.save", "invoke"]
  discard <| run ["destroy", ".note"]
  let cid := ((← st.get).marks.find? wid).bind (← st.get).marks.commentOf |>.map (·.id)
  out := out.push s!"comment: {cid.isSome} {← tagCount "note"}"
  -- 3. The safe highlight is deleted.
  discard <| run ["after", "600"]
  k.clickAt spos
  let sid := (← st.get).markSel
  sendKey "Delete"
  out := out.push s!"del-safe: {sid.isSome} {decide ((← tinted safe) = 0)}"
  -- 4. The first note's text is edited.
  let sN ← st.get
  let note := sN.marks.marks.toList.find? fun m => m.isNote && !sN.marks.isComment m
  if let some n := note then noteSave st (toString n.id) "Edited note"
  let s1 ← st.get
  out := out.push s!"pending: {s1.marks.pending} {s1.marks.dirty} {← k.star}"
  -- 5. Save into the opened file (Overwrite), reopened.
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  let s2 ← st.get
  let m2 := s2.marks.marks.toList
  out := out.push s!"saved: {s2.path == some path} {m2.length} {s2.marks.dirty} {← k.star} {!s2.previewing}"
  out := out.push s!"after-world: {((s2.marks.find? wid).map (·.color.name))} {← k.px (ctr world)}"
  out := out.push s!"after-safe: {(sid.bind s2.marks.find?).isNone} {decide ((← tinted safe) = 0)}"
  out := out.push s!"after-comment: {(cid.bind s2.marks.find?).map (·.text) == some "Comment ✓ [x]"} {((s2.marks.find? wid).bind s2.marks.commentOf).map (·.id) == cid} {decide ((← tagCount "note") > 0)}"
  out := out.push s!"after-note: {(note.bind fun n => s2.marks.find? n.id).map (·.text) == some "Edited note"}"
  out := out.push s!"file-marks1: {← fileMarks path}"
  IO.FS.writeBinFile (file "edit1.pdf") (← IO.FS.readBinFile path)
  -- 6. A third revision: back to blue, the comment deleted.
  discard <| run ["after", "600"]
  k.clickAt wpos
  discard <| run [".menubar.edit.hl", "invoke", Marks.Color.blue.label]
  if let some c := cid then deleteMark st c
  sendEvent ".c" "<Control-Key-s>"
  let s3 ← st.get
  out := out.push s!"third: {s3.marks.marks.size} {s3.marks.dirty} {((s3.marks.find? wid).map (·.color.name))} {(cid.bind s3.marks.find?).isNone} {← k.px (ctr world)}"
  out := out.push s!"file-marks2: {← fileMarks path}"
  IO.FS.writeFile (file "edit.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke step of saving an encrypted document (`SAFEPDF_VIEWER_SMOKE_MODE=encrypted`, task
9.5c): a note at (100, 100), then Ctrl+S (answered Overwrite, should it ask). Until task 9.5f
the writer refuses encrypted files before any question (task 9.r2): the status line shows its
error, nothing is written and the mark stays unsaved; afterwards the opened file is written and
the mark saved. Either way the viewer keeps running. Results in `encrypted.txt`. -/
def smokeEncrypted (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  discard <| run ["update"]
  let orig := (← st.get).path.getD ""
  let target := orig
  let size0 ← k.size orig
  smokeNoteAt st 100 100 "encrypted"
  let before := (← st.get).marks.dirty
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-s>"
  let s ← st.get
  let written := (← k.size orig) != size0
  let status ← k.status
  let outcome :=
    if !written && s.marks.dirty && status.startsWith "cannot save to" then "refused"
    else if written && !s.marks.dirty && s.path == some target then "saved"
    else "inconsistent"
  IO.FS.writeFile (file "encrypted.txt")
    s!"dirty-before: {before}\noutcome: {outcome}\nalive: {← run ["winfo", "exists", "."]}\nasked: {!(← k.lastAsk).isEmpty}\nstatus: {status}\n"
  discard <| run ["destroy", "."]

/-- Smoke steps of XFDF import/export (`SAFEPDF_VIEWER_SMOKE_MODE=xfdf`, task 9.11) on a copy
of the text PDF of `smokeText` (substitute fonts off, page 1 white): a yellow highlight on
`world` with a comment (the edit bubble's Comment) and a note at (300, 400) with
`smokeNoteText`; File → Export annotations… (`autoPath`) writes `marks.xfdf` (the comment as
`<contents>` inside the `<highlight>`); every mark is deleted (the `world` pixels white
again); `importXfdf` of `marks.xfdf` brings the three marks back (pixels yellow, the comment
still the highlight's, the note text equal, all unsaved) and the status line counts them;
importing it again adds nothing; the hostile samples copied into `DIR` (`billion-laughs.xfdf`,
`xxe.xfdf`, `undeclared-entity.xfdf`), a missing file and a non-XFDF file each show an error
and change nothing; Acrobat's sample imports 3 marks and skips 2. Results in `xfdf.txt`. -/
def smokeXfdf (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let some world := ((ix.hits (Select.normQuery "world"))[0]?).bind fun (a, b) =>
      (Select.rangeBoxes ix.cells a b).head? | throw (IO.userError "world not found")
  let worldC : Pt := ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩
  let some wpos ← boxWindowPos st world | throw (IO.userError "world not shown")
  -- A summary of the store: marks, notes, the world highlight's comment text, the plain
  -- note's text equal to `smokeNoteText`, unsaved.
  let summary : IO String := do
    let s ← st.get
    let ms := s.marks.marks.toList
    let hl := ms.find? (!·.isNote)
    let comment := (hl.bind s.marks.commentOf).map (·.text)
    let note := ms.find? fun m => m.isNote && !s.marks.isComment m
    let okC := comment == some "Comment ✓ <&>"
    let okN := (note.map (·.text)) == some smokeNoteText
    return s!"{ms.length} {(ms.filter (·.isNote)).length} {okC} {okN} {s.marks.dirty}"
  -- 1. Highlight, comment, note.
  for _ in [0:2] do k.clickAt wpos
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  sendKey "Escape"
  discard <| run ["after", "600"]
  k.clickAt wpos
  addNote st none
  discard <| run ["update", "idletasks"]
  discard <| run [".note.t", "insert", "end", "Comment ✓ <&>"]
  discard <| run [".note.b.save", "invoke"]
  discard <| run ["destroy", ".note"]
  sendKey "Escape"
  smokeNoteAt st 300 400 smokeNoteText
  discard <| run ["destroy", ".note"]
  out := out.push s!"marks: {← summary}"
  out := out.push s!"world-px: {← k.px worldC}"
  -- 2. Export through the File menu (the dialog answered by `autoPath`).
  out := out.push s!"menu-states: {← k.menuState .importXfdf} {← k.menuState .exportXfdf}"
  discard <| run ["set", "::safepdf::autoPath", file "marks.xfdf"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.exportXfdf.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  out := out.push s!"export-status: {← k.status}"
  out := out.push s!"export-default: {baseName (xfdfTarget ((← st.get).path.getD ""))}"
  -- 3. Every mark removed.
  for m in (← st.get).marks.marks.toList do deleteMark st m.id
  out := out.push s!"removed: {(← st.get).marks.marks.size} {← k.px worldC}"
  -- 4. Import: the marks are back.
  importPath st (file "marks.xfdf")
  out := out.push s!"import-status: {← k.status}"
  out := out.push s!"imported: {← summary}"
  out := out.push s!"imported-px: {← k.px worldC} {← k.star}"
  -- 5. Again: nothing new.
  importPath st (file "marks.xfdf")
  out := out.push s!"reimport-status: {← k.status}"
  out := out.push s!"reimported: {← summary}"
  -- 6. Hostile and broken files: an error, nothing changed.
  for name in ["billion-laughs.xfdf", "xxe.xfdf", "undeclared-entity.xfdf", "missing.xfdf",
      "not-xfdf.xfdf"] do
    let before ← summary
    importPath st (file name)
    let refused := (← k.status).startsWith s!"cannot import {name}: "
    let same := before == (← summary)
    out := out.push s!"hostile {name}: {refused} {same} {← run ["winfo", "exists", "."]}"
    out := out.push s!"hostile-status {name}: {← k.status}"
  -- 7. Another tool's export (Acrobat style): 3 marks, 2 skipped.
  importPath st (file "acrobat.xfdf")
  out := out.push s!"acrobat-status: {← k.status}"
  out := out.push s!"acrobat: {(← st.get).marks.marks.size}"
  IO.FS.writeFile (file "xfdf.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The name of the copy the files-touched smoke saves: Tcl metacharacters and words the
monitor refuses as Tcl commands, so the panel shows such a path without a refusal. -/
def smokeFilesCopy : String := "open file [exec] $x.pdf"

/-- Smoke steps of the files-touched panel (`SAFEPDF_VIEWER_SMOKE_MODE=files`, task 17.8) on a
PDF named on the command line, substitute fonts on: Help → Files touched… opens `.files`, whose
summary and rows are written (`sum1`, `row1`); Close hides it; File → Save As… (`autoPath`)
writes the copy `smokeFilesCopy`, which the viewer then opens; reopening the panel shows the
log as it is then (`sum2`, `row2`). The rows shown equal `Menu.panelRows` of the monitor's log
(`Op.filesTouched`), and reading the log does not change it. Results in `files.txt`. -/
def smokeFiles (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  discard <| run ["update"]
  let rows : IO (List String) := do
    let n := (← run [".files.l", "size"]).toNat?.getD 0
    (List.range n).mapM fun i => run [".files.l", "get", toString i]
  let open_ : IO Unit := do
    discard <| run [".menubar.help", "invoke", Menu.filesEntry.1]
    discard <| run ["update", "idletasks"]
  out := out.push s!"opened: {(← st.get).path.getD ""}"
  -- 1. The panel after the start: the startup fonts and the opened file.
  open_
  out := out.push s!"state1: {← run ["wm", "state", ".files"]}"
  out := out.push s!"sum1: {← run [".files.sum", "cget", "-text"]}"
  for r in ← rows do out := out.push s!"row1: {r}"
  -- 2. Close hides it; Save As writes the copy (and opens it).
  discard <| run [".files.b.close", "invoke"]
  out := out.push s!"closed: {← run ["wm", "state", ".files"]}"
  let copy := file smokeFilesCopy
  withAutoPath copy do
    discard <| run [".menubar.file", "invoke", Menu.Cmd.saveAs.label]
  out := out.push s!"copy: {copy}"
  out := out.push s!"save-as: {(← st.get).path == some copy} {← (copy : System.FilePath).pathExists}"
  -- 3. Reopened: the log as it is now.
  open_
  out := out.push s!"state2: {← run ["wm", "state", ".files"]}"
  out := out.push s!"sum2: {← run [".files.sum", "cget", "-text"]}"
  let shown ← rows
  for r in shown do out := out.push s!"row2: {r}"
  -- 4. The rows are the monitor's log, and reading it changed nothing.
  let log ← inViewer (Effect.App.perform .filesTouched)
  out := out.push s!"rows-eq-log: {shown == Menu.panelRows log} {shown.length} {log.length}"
  out := out.push s!"log-unchanged: {(← inViewer (Effect.App.perform .filesTouched)) == log}"
  out := out.push s!"refusals: {← refusals}"
  IO.FS.writeFile (file "files.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

end SafePdf.Shell.App.Viewer.Smoke
