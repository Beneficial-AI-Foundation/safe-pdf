import SafePdf.Shell.App.Viewer
import SafePdf.Shell.Run.Tk

/-!
# Viewer smoke drivers: the event helpers and the text, toolbar, navigation, menubar, marks and bubble steps (task 17.4a)

Plan.md §6 "Phase 17 — Capability theorems" (ledger Decisions 17.1 §8): the scripted smoke
steps of `scripts/viewer-smoke.sh`, moved out of `SafePdf.Shell.App.Viewer` so that the shipped
`viewer` contains no test driver. Only the test executable `viewer-test`
(`apps/SafePdfViewerTest.lean`, `SafePdf.Shell.App.Smoke.Main`) imports these modules; the
dispatcher of the steps is `SafePdf.Shell.App.Viewer.Smoke.smoke`.

Since task 17.4b the viewer is an `App` program run by the interpreter (`SafePdf.Shell.Run`).
The smoke steps stay raw `IO` (test-only code, not scanned) and run the viewer's `App`
functions **in the same interpreter context** as the running viewer (`liveCtx`, set by
`viewer-test`'s `main`; the `MonadLift App IO` instance below), so every operation they cause
goes through the same reference monitor, whose refusal count the run reports at its end.
Files are opened, imported and saved through the viewer's dialogs answered by
`::safepdf::autoPath` (`withAutoPath`), so the grants are minted as for a user.
-/

namespace SafePdf.Shell.App.Viewer.Smoke

open SafePdf.Shell
open SafePdf.Shell.Effect (App Grant)

/-- The running viewer's interpreter context (`viewer-test`'s `main` sets it before the
program starts). -/
initialize liveCtx : IO.Ref (Option Run.Ctx) ← IO.mkRef none

/-- Runs a viewer `App` function from a smoke step, in the running viewer's interpreter context
(its monitor, its workers). -/
def inViewer {α : Type} (p : App α) : IO α := do
  match ← liveCtx.get with
  | some c => c.run p
  | none => throw (IO.userError "viewer-test: no interpreter context")

instance : MonadLift App IO := ⟨inViewer⟩

/-- The monitor's refusal count of the running viewer so far. -/
def refusals : IO Nat := do
  match ← liveCtx.get with
  | some c => return (← c.state.get).mon.refusals
  | none => return 0

/-- Runs `act` with the viewer's dialogs answered by `path` (`::safepdf::autoPath`), restoring
the previous answer afterwards. -/
def withAutoPath {α : Type} (path : String) (act : IO α) : IO α := do
  let old ← inViewer (run ["set", "::safepdf::autoPath"])
  discard <| inViewer (run ["set", "::safepdf::autoPath", path])
  try act finally discard <| inViewer (run ["set", "::safepdf::autoPath", old])

/-- Opens the file `path` as a user would (the open dialog, answered by `withAutoPath`; no
unsaved-marks question), `keepView` as `openFile`. -/
def openPath (st : IO.Ref State) (path : String) (keepView : Bool := false) : IO Unit :=
  withAutoPath path do discard <| inViewer (openChosen st keepView)

/-- XFDF import of `path` through the import dialog (`importXfdf`, answered by
`withAutoPath`). -/
def importPath (st : IO.Ref State) (path : String) : IO Unit :=
  withAutoPath path (inViewer (importXfdf st))
open SafePdf.Core.Doc (Doc)
open SafePdf.Core.Raster (Clip.Image)
open SafePdf.Core.Raster.Geom (Pt Box rotAdd toPage toScreen)

/-- Sends the key `k` to the canvas through Tk (as a user would type it). -/
def sendKey (k : String) : IO Unit := do
  try
    discard <| run ["focus", "-force", ".c"]
    discard <| run ["event", "generate", ".c", s!"<Key-{k}>"]
  catch _ => pure ()

/-- Generates the Tk event `pat` (with options `opts`) on window `w`, as a user would. -/
def sendEvent (w pat : String) (opts : List String := []) : IO Unit := do
  try
    discard <| run ["focus", "-force", w]
    discard <| run (["event", "generate", w, pat] ++ opts)
  catch _ => pure ()

/-- Window position of the centre of cell `i` of the shown page. -/
def cellWindowPos (st : IO.Ref State) (ix : Select.PageIndex) (i : Nat) :
    IO (Option (String × String)) := do
  let s ← st.get
  let some bx := shownBox s | return none
  let some c := ix.cells[i]? | return none
  let (x0, y0, x1, y1) := canvasRect s bx c.box
  let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
    View.parseDecimal (← run [".c", "canvasy", "0"])) | return none
  return some (toString ((x0 + x1) / 2 - vx).floor, toString ((y0 + y1) / 2 - vy).floor)

/-- The clipboard's text (`<empty>` when it holds none). -/
def clipGet : IO String := do
  try run ["clipboard", "get"] catch _ => pure "<empty>"

/-- Number of canvas items with tag `tag`. -/
def tagCount (tag : String) : IO Nat := do
  return ((← run [".c", "find", "withtag", tag]).splitOn " ").filter (!·.isEmpty) |>.length

/-- Smoke steps of the selection/copy/search test (`SAFEPDF_VIEWER_SMOKE_MODE=text`, task
8.2c), on a document whose page 1 contains the words `safe` and `world` and page 2 the
phrase `zebra crossing`:
* step 0: Ctrl+A, Ctrl+C → `clip-all.txt` (clipboard text); a double click on the first glyph
  of `safe`, Ctrl+C → `word.txt`; a drag (press, motion with button 1, release) from the first
  glyph of the page to the last glyph of `world`, Ctrl+C → `drag.txt`; `sel.txt` (highlight
  rectangles after Ctrl+A, status);
* step 1: Ctrl+F, query `ZEBRA  crossing`, Return → `find.txt` (page, status, highlight
  count); F3 (wraps to the same hit), Shift+F3, an absent query, Escape (closes the search). -/
def smokeText (st : IO.Ref State) (dir : String) : IO Unit := do
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let status : IO String := run [".status", "cget", "-text"]
  let copy : IO String := do
    sendEvent ".c" "<Control-Key-c>"
    clipGet
  let click (pos : String × String) (pat : String) (state : List String := []) : IO Unit :=
    sendEvent ".c" pat (["-x", pos.1, "-y", pos.2] ++ state)
  match s.smokeStep with
  | 0 =>
    sendEvent ".c" "<Control-Key-a>"
    let selItems ← tagCount "sel"
    let selStatus ← status
    IO.FS.writeFile (file "clip-all.txt") (← copy)
    let mut word := "<no index>"
    let mut drag := "<no index>"
    if let .ok ix ← pageIndex st 0 then
      if let some (a, _) := (ix.hits (Select.normQuery "safe"))[0]? then
        if let some pos ← cellWindowPos st ix a then
          for _ in [0:2] do
            click pos "<ButtonPress-1>"
            click pos "<ButtonRelease-1>"
          word ← copy
          -- The word's highlight in image pixels, and the page image, for an ink check.
          let s' ← st.get
          IO.FS.writeFile (file "word-rect.txt")
            s!"{← run [".c", "bbox", "sel"]}\n{s'.imgX} {s'.imgY}\n"
          try discard <| run [photoOf 0, "write", file "text-page-1.ppm", "-format", "ppm"]
          catch _ => pure ()
      if let some (_, b) := (ix.hits (Select.normQuery "world"))[0]? then
        if let (some p0, some p1) := (← cellWindowPos st ix 0, ← cellWindowPos st ix b) then
          click p0 "<ButtonPress-1>"
          click p1 "<Motion>" ["-state", "256"]
          click p1 "<ButtonRelease-1>" ["-state", "256"]
          drag ← copy
    IO.FS.writeFile (file "word.txt") word
    IO.FS.writeFile (file "drag.txt") drag
    IO.FS.writeFile (file "sel.txt") s!"sel-items: {selItems}\nstatus: {selStatus}\n"
    discard <| run ["after", "300", "::safepdf::emit smoke"]
  | 1 =>
    sendEvent ".c" "<Control-Key-f>"
    discard <| run ["update", "idletasks"]
    discard <| run ["set", "::safepdf::query", "ZEBRA  crossing"]
    sendEvent ".find.e" "<Key-Return>"
    let page1 := (← st.get).page + 1
    let status1 ← status
    let hits1 ← tagCount "hit"
    sendEvent ".find.e" "<Key-F3>"
    let status2 ← status
    sendEvent ".find.e" "<Shift-Key-F3>"
    let status3 ← status
    discard <| run ["set", "::safepdf::query", "no such words"]
    sendEvent ".find.e" "<Key-Return>"
    let status4 ← status
    sendEvent ".find.e" "<Key-Escape>"
    let hits5 ← tagCount "hit"
    IO.FS.writeFile (file "find.txt")
      s!"page: {page1}\nstatus: {status1}\nhit-items: {hits1}\nstatus-f3: {status2}\n\
        status-shift-f3: {status3}\nstatus-absent: {status4}\nhit-items-closed: {hits5}\n"
    discard <| run ["destroy", "."]
  | _ => discard <| run ["destroy", "."]

/-- Window position of the centre of a page-space box on the shown page. -/
def boxWindowPos (st : IO.Ref State) (b : Box) : IO (Option (String × String)) := do
  let s ← st.get
  let some bx := shownBox s | return none
  let (x0, y0, x1, y1) := canvasRect s bx b
  let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
    View.parseDecimal (← run [".c", "canvasy", "0"])) | return none
  return some (toString ((x0 + x1) / 2 - vx).floor, toString ((y0 + y1) / 2 - vy).floor)

/-- Window position (in `.ol.t`) of the first character of outline row `id` (`oK`); `none`
when the row is hidden (elided under a closed parent) or scrolled away. -/
def olItemPos (id : String) : IO (Option (String × String)) := do
  let r ← run [".ol.t", "tag", "ranges", id]
  let some i := (r.splitOn " ").head? | return none
  if i.isEmpty then return none
  match ((← run [".ol.t", "bbox", i]).splitOn " ").filterMap String.toNat? with
  | [x, y, w, h] => return some (toString (x + w / 2), toString (y + h / 2))
  | _ => return none

/-- Smoke steps of the toolbar test (`SAFEPDF_VIEWER_SMOKE_MODE=toolbar`, task 9.7), on any
document of at least two pages: the toolbar layout, the sidebar (open on load only
when the document has an outline, its toggle always (task 9.r9); collapsing/expanding a row with children through its
disclosure triangle; the toggle button), the arrows (generated clicks), the page field
(Enter on a valid page, on an out-of-range number and on text: reverts), paging keys
updating the field, the zoom drop-down (choices, labels, custom percentages after − / +), the
overflow menu and the disabled tool buttons. Results go into `toolbar.txt` as `key: value`
lines. -/
def smokeToolbar (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let page : IO Nat := return (← st.get).page + 1
  let field : IO String := run ["set", "::safepdf::pageText"]
  let ofl : IO String := run [".bar.of", "cget", "-text"]
  let zlabel : IO String := run [".bar.zoom", "itemcget", "label", "-text"]
  let zsel : IO String := run ["set", "::safepdf::zoomSel"]
  let mut out : Array String := #[]
  discard <| run ["update"]
  let s ← st.get
  let n := s.pageCount
  out := out.push s!"pages: {n}"
  out := out.push s!"has-outline: {!s.outline.isEmpty}"
  out := out.push s!"sidebar-shown: {s.outlineShown}"
  out := out.push s!"panes: {← run [".pw", "panes"]}"
  out := out.push s!"toggle-mapped: {← run ["winfo", "ismapped", ".bar.sidebar"]}"
  let mut packed : Array String := #[]
  for g in [".bar.l", ".bar.m", ".bar.r"] do
    packed := packed.push s!"{g}={",".intercalate ((← run ["pack", "slaves", g]).splitOn " ")}"
  out := out.push s!"layout: {" ".intercalate packed.toList}"
  out := out.push s!"field0: {← field}"
  out := out.push s!"of0: {← ofl}"
  out := out.push s!"zoom-label0: {← zlabel}"
  out := out.push s!"zoom-sel0: {← zsel}"
  let mut zl : Array String := #[]
  let zn := (← run [".zoommenu", "index", "end"]).toNat?.getD 0
  for i in [0:zn + 1] do zl := zl.push (← run [".zoommenu", "entrycget", toString i, "-label"])
  out := out.push s!"zoom-menu: {"|".intercalate zl.toList}"
  let mut ml : Array String := #[]
  let mn := (← run [Toolbar.morePath, "index", "end"]).toNat?.getD 0
  for i in [0:mn + 1] do
    if (← run [Toolbar.morePath, "type", toString i]) != "separator" then
      ml := ml.push (← run [Toolbar.morePath, "entrycget", toString i, "-label"])
  out := out.push s!"more-menu: {"|".intercalate ml.toList}"
  let btnStates (ws : List String) : IO String := do
    let mut v : Array String := #[]
    for w in ws do v := v.push s!"{w}={← run ["::safepdf::btnState", w]}"
    return ",".intercalate v.toList
  out := out.push s!"states0: {← btnStates [".bar.prev", ".bar.next", ".bar.zout", ".bar.zin", ".bar.more"]}"
  out := out.push s!"tools: {← btnStates [".bar.highlight", ".bar.comment", ".bar.text", ".bar.draw", ".bar.image", ".bar.save"]}"
  -- A disabled tool ignores clicks.
  let click (w : String) : IO Unit := do
    sendEvent w "<ButtonPress-1>" ["-x", "16", "-y", "16"]
    sendEvent w "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  let st0 ← run [".status", "cget", "-text"]
  click ".bar.image"
  out := out.push s!"status-unchanged-after-tool: {st0 == (← run [".status", "cget", "-text"])}"
  -- Arrows (generated clicks on the canvas buttons).
  click ".bar.next"
  out := out.push s!"after-next: {← page} {← field} {← ofl}"
  click ".bar.next"
  click ".bar.prev"
  out := out.push s!"after-next-prev: {← page} {← field}"
  click ".bar.prev"
  click ".bar.prev"
  out := out.push s!"after-prev-at-start: {← page} {← field}"
  -- The page field: a valid number, an out-of-range number, text (both revert).
  let enter (txt : String) : IO Unit := do
    sendEvent ".bar.pg.e" "<FocusIn>"
    discard <| run ["set", "::safepdf::pageText", txt]
    sendEvent ".bar.pg.e" "<Key-Return>"
  enter (toString n)
  out := out.push s!"entry-last: {← page} {← field}"
  enter "999"
  out := out.push s!"entry-999: {← page} {← field}"
  enter "abc"
  out := out.push s!"entry-abc: {← page} {← field}"
  enter (Toolbar.entryText s.labels 0)
  out := out.push s!"entry-first: {← page} {← field}"
  out := out.push s!"history-after-entry: {(← st.get).history.back.length}"
  -- Typing and leaving the field without Enter reverts it.
  discard <| run ["set", "::safepdf::pageText", "2"]
  discard <| run ["::safepdf::emit", "pageRevert"]
  out := out.push s!"entry-revert: {← page} {← field}"
  -- Paging keys update the field.
  sendKey "End"
  out := out.push s!"key-end: {← page} {← field}"
  sendKey "Home"
  out := out.push s!"key-home: {← page} {← field}"
  -- Zoom drop-down and buttons.
  let choose (lbl : String) : IO Unit := do
    discard <| run [".zoommenu", "invoke", lbl]
    discard <| run ["update", "idletasks"]
  let zoomNow : IO String := do
    let s ← st.get
    return s!"{← zlabel}|{← zsel}|{View.zoomPct s.shownZoom s.scaling}"
  choose "Page Width"
  out := out.push s!"zoom-page-width: {← zoomNow}"
  choose "Page Fit"
  out := out.push s!"zoom-page-fit: {← zoomNow}"
  choose "Actual Size"
  out := out.push s!"zoom-actual: {← zoomNow}"
  choose "150%"
  out := out.push s!"zoom-150: {← zoomNow}"
  click ".bar.zin"
  out := out.push s!"zoom-in-200: {← zoomNow}"
  click ".bar.zout"
  click ".bar.zout"
  out := out.push s!"zoom-out-125: {← zoomNow}"
  choose "50%"
  click ".bar.zout"
  out := out.push s!"zoom-custom-33: {← zoomNow}"
  choose "Automatic Zoom"
  out := out.push s!"zoom-auto: {← zoomNow}"
  -- Overflow menu.
  discard <| run [Toolbar.morePath, "invoke", "Last page"]
  out := out.push s!"more-last: {← page} {← field}"
  discard <| run [Toolbar.morePath, "invoke", "First page"]
  out := out.push s!"more-first: {← page} {← field}"
  -- Sidebar: disclosure triangles and the toggle button.
  let s ← st.get
  if let some r := s.olRows.find? (·.hasKids) then
    if let some k := s.olRows.find? (·.parent == some r.index) then
      discard <| run ["update"]
      out := out.push s!"child-visible: {(← olItemPos s!"o{k.index}").isSome}"
      if let some pos ← olItemPos s!"t{r.index}" then
        sendEvent ".ol.t" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2]
        discard <| run ["update"]
        out := out.push s!"child-visible-after-collapse: {(← olItemPos s!"o{k.index}").isSome}"
        sendEvent ".ol.t" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2]
        discard <| run ["update"]
        out := out.push s!"child-visible-after-expand: {(← olItemPos s!"o{k.index}").isSome}"
  if (← run ["winfo", "ismapped", ".bar.sidebar"]) == "1" then
    out := out.push s!"toggle-pressed0: {← run ["set", "::safepdf::btn(tog,.bar.sidebar)"]}"
    click ".bar.sidebar"
    out := out.push s!"after-toggle: {(← st.get).outlineShown} {← run [".pw", "panes"]} {← run ["set", "::safepdf::btn(tog,.bar.sidebar)"]}"
    click ".bar.sidebar"
    out := out.push s!"after-toggle2: {(← st.get).outlineShown} {← run [".pw", "panes"]}"
  IO.FS.writeFile (file "toolbar.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the navigation test (`SAFEPDF_VIEWER_SMOKE_MODE=nav`, task 8.2d), on a
three-page document labelled `i`, `ii`, `1` whose page 1 has an internal link (to page 3) and
a URI link, and whose outline is `Intro` (page 1), `Chapter` (page 3, `/XYZ 0 400`) with child
`Section` (page 2, through a named destination). Everything is driven by Tk events (pointer
motion and clicks on the links and outline items, Alt+Left/Right, Ctrl+G, F9) and the results
go into `nav.txt` as `key: value` lines; the URI dialog confirms itself in smoke mode after
recording the address it shows (`::safepdf::shownUri`). -/
def smokeNav (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let status : IO String := run [".status", "cget", "-text"]
  let page : IO Nat := return (← st.get).page + 1
  let mut out : Array String := #[]
  discard <| run ["update"]
  let s ← st.get
  out := out.push s!"title0: {← run ["wm", "title", "."]}"
  out := out.push s!"outline-shown: {s.outlineShown}"
  out := out.push s!"outline-titles: {"|".intercalate (s.outline.toList.map (·.title))}"
  out := out.push s!"outline-depths: {s.outline.toList.map (·.depth)}"
  let at' (pos : String × String) (w pat : String) (opts : List String := []) : IO Unit :=
    sendEvent w pat (["-x", pos.1, "-y", pos.2] ++ opts)
  let clickAt (pos : String × String) : IO Unit := do
    at' pos ".c" "<ButtonPress-1>"
    at' pos ".c" "<ButtonRelease-1>"
  let ls ← linksOf st 0
  out := out.push s!"links-page1: {ls.size}"
  -- Internal link: hover, click, history.
  if let some l := ls[0]? then
    if let some pos ← boxWindowPos st l.box then
      at' pos ".c" "<Motion>"
      out := out.push s!"cursor-internal: {← run [".c", "cget", "-cursor"]}"
      out := out.push s!"status-hover-internal: {← status}"
      clickAt pos
      out := out.push s!"page-after-link: {← page}"
      out := out.push s!"title-after-link: {← run ["wm", "title", "."]}"
  sendEvent ".c" "<Alt-Key-Left>"
  out := out.push s!"page-after-back: {← page}"
  sendEvent ".c" "<Alt-Key-Right>"
  out := out.push s!"page-after-forward: {← page}"
  sendEvent ".c" "<Alt-Key-Left>"
  out := out.push s!"page-after-back2: {← page}"
  -- URI link: hover shows the address; a click shows the dialog (auto-confirmed).
  if let some l := ls[1]? then
    if let some pos ← boxWindowPos st l.box then
      at' pos ".c" "<Motion>"
      out := out.push s!"cursor-uri: {← run [".c", "cget", "-cursor"]}"
      out := out.push s!"status-hover-uri: {← status}"
      discard <| run ["set", "::safepdf::shownUri", "<no dialog>"]
      clickAt pos
      out := out.push s!"page-after-uri: {← page}"
      out := out.push s!"status-after-uri: {← status}"
      IO.FS.writeFile (file "uri-shown.txt") (← run ["set", "::safepdf::shownUri"])
      IO.FS.writeFile (file "uri-clip.txt") (← clipGet)
  -- Outline: click `Section` (o2), then `Chapter` (o1) at 200 %.
  discard <| run ["update"]
  let itemPos (id : String) : IO (Option (String × String)) := olItemPos id
  if let some pos ← itemPos "o2" then
    at' pos ".ol.t" "<ButtonRelease-1>"
  out := out.push s!"page-after-outline-section: {← page}"
  out := out.push s!"title-after-outline-section: {← run ["wm", "title", "."]}"
  sendKey "0"
  for _ in [0:3] do sendKey "plus"
  out := out.push s!"zoom: {View.zoomPct (← st.get).shownZoom (← st.get).scaling}"
  if let some pos ← itemPos "o1" then
    at' pos ".ol.t" "<ButtonRelease-1>"
  out := out.push s!"page-after-outline-chapter: {← page}"
  out := out.push s!"yview-after-outline-chapter: {← run [".c", "yview"]}"
  sendKey "f"
  -- Ctrl+G: "ii" is page 2; the label "1" is page 3 (labels win over page numbers).
  let gotoWith (txt : String) : IO Unit := do
    sendEvent ".c" "<Control-Key-g>"
    discard <| run ["update", "idletasks"]
    discard <| run ["set", "::safepdf::gotoText", txt]
    sendEvent ".goto.e" "<Key-Return>"
  gotoWith "ii"
  out := out.push s!"page-after-goto-ii: {← page}"
  gotoWith "1"
  out := out.push s!"page-after-goto-1: {← page}"
  out := out.push s!"title-after-goto-1: {← run ["wm", "title", "."]}"
  gotoWith "nope"
  out := out.push s!"page-after-goto-nope: {← page}"
  out := out.push s!"status-goto-nope: {← status}"
  discard <| run ["::safepdf::hideGoto"]
  sendEvent ".c" "<Key-F9>"
  out := out.push s!"outline-shown-after-f9: {(← st.get).outlineShown}"
  out := out.push s!"panes-after-f9: {← run [".pw", "panes"]}"
  IO.FS.writeFile (file "nav.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the menubar test (`SAFEPDF_VIEWER_SMOKE_MODE=menu`, task 9.1), on the
three-page navigation document of `smokeNav`. Every action goes through the menubar: entries
are invoked by their `.menubar` path and label (`.menubar.go invoke {Next page}`), as a click
would; enabled states are read with `entrycget -state`. Results go into `menu.txt` as
`key: value` lines; the run ends with File → Quit. -/
def smokeMenu (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let status : IO String := run [".status", "cget", "-text"]
  let page : IO Nat := return (← st.get).page + 1
  let mut out : Array String := #[]
  discard <| run ["update"]
  let menuOf (c : Menu.Cmd) : String := ((Menu.locate c).map (·.1)).getD ".menubar"
  let invoke (c : Menu.Cmd) : IO Unit := do
    discard <| run [menuOf c, "invoke", c.label]
    discard <| run ["update", "idletasks"]
  let state (c : Menu.Cmd) : IO String := run [menuOf c, "entrycget", c.label, "-state"]
  out := out.push s!"menubar: {← run [".", "cget", "-menu"]}"
  let mut cascades : Array String := #[]
  for i in [0:Menu.menubar.length] do
    cascades := cascades.push (← run [Menu.barPath, "entrycget", toString i, "-label"])
  out := out.push s!"cascades: {"|".intercalate cascades.toList}"
  for m in Menu.menubar do
    let mut labels : Array String := #[]
    let n := (← run [m.path, "index", "end"]).toNat?.getD 0
    for i in [0:n + 1] do
      if (← run [m.path, "type", toString i]) != "separator" then
        labels := labels.push (← run [m.path, "entrycget", toString i, "-label"])
    out := out.push s!"entries{m.path}: {"|".intercalate labels.toList}"
  let statesOf (cs : List Menu.Cmd) : IO String := do
    let mut v : Array String := #[]
    for c in cs do v := v.push s!"{c.label}={← state c}"
    return ",".intercalate v.toList
  let goCmds : List Menu.Cmd := [.prevPage, .nextPage, .firstPage, .lastPage, .back, .forward]
  out := out.push s!"states-page1: {← statesOf (goCmds ++ [.copy, .outline])}"
  out := out.push s!"toolbar-prev-page1: {← run ["::safepdf::btnState", ".bar.prev"]}"
  invoke .nextPage
  out := out.push s!"page-after-next: {← page}"
  invoke .lastPage
  out := out.push s!"page-after-last: {← page}"
  out := out.push s!"states-page3: {← statesOf goCmds}"
  invoke .nextPage
  out := out.push s!"page-after-next-at-end: {← page}"
  invoke .firstPage
  out := out.push s!"page-after-first: {← page}"
  invoke .prevPage
  out := out.push s!"page-after-prev-at-start: {← page}"
  -- Go → Go to page… opens the go-to bar; a jump records history for Go → Back / Forward.
  invoke .gotoPage
  out := out.push s!"goto-bar-mapped: {← run ["winfo", "ismapped", ".goto"]}"
  discard <| run ["set", "::safepdf::gotoText", "ii"]
  sendEvent ".goto.e" "<Key-Return>"
  out := out.push s!"page-after-goto: {← page}"
  out := out.push s!"states-after-goto: {← statesOf [.back, .forward]}"
  invoke .back
  out := out.push s!"page-after-back: {← page}"
  invoke .forward
  out := out.push s!"page-after-forward: {← page}"
  -- View → Outline (a check entry) hides and shows the panel; the check follows.
  invoke .outline
  out := out.push s!"outline-after-view-outline: {(← st.get).outlineShown} {← run ["set", Menu.outlineVar]}"
  invoke .outline
  out := out.push s!"outline-after-view-outline2: {(← st.get).outlineShown} {← run ["set", Menu.outlineVar]}"
  -- View → zoom and rotation.
  invoke .actualSize
  -- The mode's percentage (the shown zoom is quantised to 1/64 and may print as 99 %).
  let pct : IO String := do
    match (← st.get).zoomSel.mode with
    | some (.scale p) => return toString p
    | _ => return modeName (← st.get).zoomSel
  out := out.push s!"zoom-actual: {← pct}"
  invoke .zoomIn
  out := out.push s!"zoom-in: {← pct}"
  invoke .zoomOut
  out := out.push s!"zoom-out: {← pct}"
  invoke .fitWidth
  out := out.push s!"mode-fit-width: {modeName (← st.get).zoomSel}"
  invoke .fitPage
  out := out.push s!"mode-fit-page: {modeName (← st.get).zoomSel}"
  invoke .rotateCw
  out := out.push s!"rot-after-right: {View.rotDeg (← st.get).rot}"
  invoke .rotateCcw
  out := out.push s!"rot-after-left: {View.rotDeg (← st.get).rot}"
  -- Edit → Find… opens the find bar; Edit → Select all on a page without text says so.
  invoke .find
  out := out.push s!"find-bar-mapped: {← run ["winfo", "ismapped", ".find"]}"
  discard <| run ["::safepdf::hideFind"]
  invoke .selectAll
  out := out.push s!"status-select-all: {← status}"
  -- Wheel across pages (task 9.2), with generated Tk 9 `<MouseWheel>` events (%D in 1/120
  -- notches), X11 Button-4/5 and Shift+wheel.
  let wheelEv (pat : String) (d : Int) : IO Unit :=
    sendEvent ".c" pat ["-delta", toString d, "-x", "200", "-y", "200"]
  let yv : IO String := run [".c", "yview"]
  let xv : IO String := run [".c", "xview"]
  let first (v : String) : String := ((viewFracs v).map (fun (a, _) => fmtFrac a)).getD "?"
  invoke .firstPage
  invoke .fitPage
  wheelEv "<MouseWheel>" (-120)
  out := out.push s!"page-after-wheel-fit-down: {← page}"
  wheelEv "<MouseWheel>" 120
  out := out.push s!"page-after-wheel-fit-up: {← page}"
  invoke .actualSize
  for _ in [0:3] do invoke .zoomIn
  out := out.push s!"wheel-zoom: {← pct}"
  discard <| run [".c", "yview", "moveto", "0"]
  out := out.push s!"y-start: {← yv}"
  -- Notches down until the page turns: the view must reach the bottom first, and only the
  -- one notch after that turns the page.
  let mut n := 0
  let mut atEnd := 0
  let mut yLast := ""
  while (← st.get).page == 0 && n < 200 do
    yLast ← yv
    if let some (_, b) := viewFracs yLast then
      if b ≥ 1 then atEnd := atEnd + 1
    wheelEv "<MouseWheel>" (-120)
    n := n + 1
  out := out.push s!"wheel-down-events: {n}"
  out := out.push s!"wheel-down-events-at-end: {atEnd}"
  out := out.push s!"y-before-turn: {yLast}"
  out := out.push s!"page-after-wheel-down: {← page}"
  out := out.push s!"y-after-wheel-down: {← yv}"
  -- Tiny deltas (1/12 notch) upwards at the top of page 2: eleven are not enough to turn
  -- back, the twelfth (one notch in all) is.
  for _ in [0:11] do wheelEv "<MouseWheel>" 10
  out := out.push s!"page-after-11-tiny-up: {← page}"
  wheelEv "<MouseWheel>" 10
  out := out.push s!"page-after-12-tiny-up: {← page}"
  out := out.push s!"y-after-tiny-up: {← yv}"
  -- Small deltas accumulate: twelve 1/12 notches scroll as far as one notch.
  let y0 ← yv
  for _ in [0:12] do wheelEv "<MouseWheel>" 10
  let y1 ← yv
  wheelEv "<MouseWheel>" 120
  let y2 ← yv
  out := out.push s!"y-frac: {first y0} {first y1} {first y2}"
  out := out.push s!"region-h: {(← st.get).regionH}"
  -- X11 legacy wheel buttons (Tk 8.6; Tk 9 turns real wheel buttons into <MouseWheel>).
  let b0 ← yv
  sendEvent ".c" "<Button-5>" ["-x", "200", "-y", "200"]
  let b1 ← yv
  sendEvent ".c" "<Button-4>" ["-x", "200", "-y", "200"]
  out := out.push s!"button-5-4: {first b0} {first b1} {first (← yv)}"
  -- Shift+wheel scrolls horizontally and never turns the page.
  let x0 ← xv
  wheelEv "<Shift-MouseWheel>" (-120)
  let x1 ← xv
  for _ in [0:60] do wheelEv "<Shift-MouseWheel>" (-120)
  out := out.push s!"shift-wheel: {first x0} {first x1} {← xv}"
  out := out.push s!"page-after-shift-wheel: {← page}"
  -- File → Close empties the window and disables the document commands.
  invoke .close
  out := out.push s!"title-after-close: {← run ["wm", "title", "."]}"
  out := out.push s!"states-after-close: {← statesOf [.close, .nextPage, .zoomIn, .openFile, .quit]}"
  IO.FS.writeFile (file "menu.txt") ("\n".intercalate out.toList ++ "\n")
  -- File → Quit ends the run.
  invoke .quit

/-- Smoke steps of the marks test (`SAFEPDF_VIEWER_SMOKE_MODE=marks`, task 9.4), on the text
PDF of `smokeText` (page 1: `Hello safe world` with a black marker under `safe`; the
non-embedded Helvetica is not painted, so the page is white except the marker): double-click
`world` + the toolbar's Highlight → the pixels there turn PDF.js yellow; Edit → Highlight
colour → Green recolours the selected highlight; `safe` + Edit → Highlight selection
highlights in green while the black marker stays black (multiply); a click selects the
`world` highlight and Delete removes it (white again); right-click at a blank point + Add
note… creates a note, its popup's text is set and saved, the icon is drawn; a click on the
icon reopens the popup with the text, which is edited; marks stay after zooming in,
rotating, going to page 2 (no marks there) and back; the note is deleted through Edit →
Delete mark. Results go into `marks.txt` as `key: value` lines. -/
def smokeMarks (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let status : IO String := run [".status", "cget", "-text"]
  let mut out : Array String := #[]
  discard <| run ["update"]
  -- The page image pixel at page point `p` ("R G B").
  let px (p : Pt) : IO String := do
    let s ← st.get
    let some bx := shownBox s | return "<no page>"
    let q := toScreen s.shownZoom s.shownRot bx p
    try run [photoOf s.page, "get", toString q.x.floor, toString q.y.floor]
    catch _ => pure "<outside>"
  let clickAt (pos : String × String) : IO Unit := do
    sendEvent ".c" "<ButtonPress-1>" ["-x", pos.1, "-y", pos.2]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2]
  let count : IO Nat := return (← st.get).marks.marks.size
  let .ok ix ← pageIndex st 0 | do
    IO.FS.writeFile (file "marks.txt") "error: no text index\n"
    discard <| run ["destroy", "."]
  let boxOf (q : String) : Option Box := do
    let (a, b) ← (ix.hits (Select.normQuery q))[0]?
    (Select.rangeBoxes ix.cells a b).head?
  let (some world, some safe) := (boxOf "world", boxOf "safe") | do
    IO.FS.writeFile (file "marks.txt") "error: words not found\n"
    discard <| run ["destroy", "."]
  let worldC : Pt := ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩
  -- Inside the black marker (y 700–712.6) and above it, inside the box of `safe`.
  let safeIn : Pt := ⟨(safe.llx + safe.urx) / 2, 706⟩
  let safeAbove : Pt := ⟨(safe.llx + safe.urx) / 2, (712.6 + safe.ury) / 2⟩
  out := out.push s!"world-before: {← px worldC}"
  -- 1. Highlight `world` with the toolbar button (current colour yellow).
  let some wpos ← boxWindowPos st world | return
  for _ in [0:2] do clickAt wpos
  out := out.push s!"sel-before-highlight: {(← st.get).sel.isSome}"
  sendEvent ".bar.highlight" "<ButtonPress-1>" ["-x", "16", "-y", "16"]
  sendEvent ".bar.highlight" "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  out := out.push s!"marks-after-highlight: {← count}"
  out := out.push s!"world-yellow: {← px worldC}"
  out := out.push s!"sel-after-highlight: {(← st.get).sel.isSome}"
  out := out.push s!"selected-after-highlight: {(← st.get).markSel.isSome}"
  -- 2. Recolour the selected highlight.
  discard <| run [".menubar.edit.hl", "invoke", Marks.Color.green.label]
  out := out.push s!"world-green: {← px worldC}"
  out := out.push s!"color-var: {← run ["set", Menu.colorVar]}"
  -- 3. Highlight `safe` from the Edit menu in the current colour (green).
  let some spos ← boxWindowPos st safe | return
  for _ in [0:2] do clickAt spos
  out := out.push s!"edit-highlight-state: {← run [".menubar.edit", "entrycget", Menu.Cmd.highlight.label, "-state"]}"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  out := out.push s!"marks-after-edit-highlight: {← count}"
  out := out.push s!"safe-marker: {← px safeIn}"
  out := out.push s!"safe-above-marker: {← px safeAbove}"
  -- 4. Click the `world` highlight to select it, then Delete.
  clickAt wpos
  let selW := (← st.get).markSel
  out := out.push s!"selected-world: {selW.isSome && ((← st.get).marks.find? (selW.getD 0)).map (·.color) == some .green}"
  sendKey "Delete"
  out := out.push s!"marks-after-delete: {← count}"
  out := out.push s!"world-after-delete: {← px worldC}"
  -- 5. A note at a blank point through the context menu.
  let notePt : Pt := ⟨300, 400⟩
  let some npos ← boxWindowPos st ⟨300, 400, 300, 400⟩ | return
  sendEvent ".c" "<ButtonPress-3>" ["-x", npos.1, "-y", npos.2]
  out := out.push s!"pop-delete-state: {← run [Menu.popPath, "entrycget", Menu.Cmd.deleteMark.label, "-state"]}"
  out := out.push s!"pop-entries: {← run [Menu.popPath, "type", "3"]} {← run [Menu.popPath, "entrycget", "4", "-label"]}|{← run [Menu.popPath, "entrycget", "5", "-label"]}|{← run [Menu.popPath, "entrycget", "6", "-label"]}"
  discard <| run [Menu.popPath, "invoke", Menu.Cmd.addNote.label]
  discard <| run ["update", "idletasks"]
  out := out.push s!"note-popup: {← run ["winfo", "exists", ".note"]}"
  let text1 := "First note [exit 7] $HOME {x\" \\"
  discard <| run [".note.t", "insert", "end", text1]
  discard <| run [".note.b.save", "invoke"]
  let noteId := (← st.get).marks.marks.findSome? fun m => if m.isNote then some m.id else none
  let noteText : IO String := return (((← st.get).marks.find? (noteId.getD 0)).map (·.text)).getD "<none>"
  out := out.push s!"marks-after-note: {← count}"
  out := out.push s!"note-text-ok: {(← noteText) == text1}"
  out := out.push s!"note-popup-after-save: {← run ["winfo", "exists", ".note"]}"
  -- The icon is drawn where the model puts it (upper-left corner at the point).
  let iconOk : IO Bool := do
    let s ← st.get
    let some bx := shownBox s | return false
    let some m := s.marks.find? (noteId.getD 0) | return false
    let some ib := m.iconBox bx | return false
    let (x0, y0, x1, y1) := canvasRect s bx ib
    match ((← run [".c", "bbox", "note"]).splitOn " ").filterMap String.toInt? with
    | [a, b, c, d] =>
      return (a - x0.floor).natAbs ≤ 3 && (b - y0.floor).natAbs ≤ 3 &&
        (c - x1.ceil).natAbs ≤ 3 && (d - y1.ceil).natAbs ≤ 3
    | _ => return false
  out := out.push s!"note-icon: {decide ((← tagCount "note") > 0)} {← iconOk}"
  -- 6. A click on the icon reopens the popup with the text; edit it.
  let iconCentre : IO (Option (String × String)) := do
    let s ← st.get
    let some bx := shownBox s | return none
    let some m := s.marks.find? (noteId.getD 0) | return none
    let some ib := m.iconBox bx | return none
    boxWindowPos st ib
  if let some ipos ← iconCentre then clickAt ipos
  discard <| run ["update", "idletasks"]
  out := out.push s!"note-popup-reopened: {← run ["winfo", "exists", ".note"]}"
  let shown ← try run [".note.t", "get", "1.0", "end - 1 chars"] catch _ => pure "<none>"
  out := out.push s!"note-popup-text-ok: {shown == text1}"
  let text2 := "Edited: ünïcode ✓"
  try
    -- Task 16.4: a reopened note is read-only until Edit (or a double click).
    out := out.push s!"note-reopened-state: {← run [".note.t", "cget", "-state"]}"
    discard <| run [".note.b.edit", "invoke"]
    discard <| run [".note.t", "delete", "1.0", "end"]
    discard <| run [".note.t", "insert", "end", text2]
    discard <| run [".note.b.save", "invoke"]
  catch _ => pure ()
  out := out.push s!"note-edited-ok: {(← noteText) == text2}"
  -- 7. Zoom in twice, rotate, page 2 and back: the marks follow.
  out := out.push s!"zoom-pct0: {View.zoomPct (← st.get).shownZoom (← st.get).scaling}"
  sendKey "plus"; sendKey "plus"
  out := out.push s!"zoom-pct1: {View.zoomPct (← st.get).shownZoom (← st.get).scaling}"
  out := out.push s!"zoom-safe: {← px safeIn}|{← px safeAbove}"
  out := out.push s!"zoom-note-icon: {decide ((← tagCount "note") > 0)} {← iconOk}"
  sendKey "r"
  out := out.push s!"rot-deg: {View.rotDeg (← st.get).shownRot}"
  out := out.push s!"rot-safe: {← px safeIn}|{← px safeAbove}"
  out := out.push s!"rot-note-icon: {decide ((← tagCount "note") > 0)} {← iconOk}"
  sendKey "R"
  sendKey "End"
  out := out.push s!"page2-mark-items: {(← st.get).page + 1} {← tagCount "mark"}"
  sendKey "Home"
  out := out.push s!"back-safe: {(← st.get).page + 1} {← px safeIn}|{← px safeAbove}"
  out := out.push s!"back-note-icon: {decide ((← tagCount "note") > 0)} {← iconOk}"
  -- 8. Delete the note through the Edit menu after selecting it; a toolbar click without a
  -- selection asks for a colour.
  out := out.push s!"edit-delete-state0: {← run [".menubar.edit", "entrycget", Menu.Cmd.deleteMark.label, "-state"]}"
  if let some ipos ← iconCentre then clickAt ipos
  discard <| run ["destroy", ".note"]
  out := out.push s!"edit-delete-state1: {← run [".menubar.edit", "entrycget", Menu.Cmd.deleteMark.label, "-state"]}"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.deleteMark.label]
  out := out.push s!"marks-after-note-delete: {← count} {← tagCount "note"}"
  sendEvent ".bar.highlight" "<ButtonPress-1>" ["-x", "16", "-y", "16"]
  sendEvent ".bar.highlight" "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  out := out.push s!"status-highlight-nosel: {← status}"
  out := out.push s!"ids: {(← st.get).marks.marks.map (·.id) |>.toList} next {(← st.get).marks.nextId}"
  IO.FS.writeFile (file "marks.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the selection bubble and the Highlight pop-over
(`SAFEPDF_VIEWER_SMOKE_MODE=bubble`, task 9.8), on the text PDF of `smokeText` (page 1 white
except the black marker under `safe`; substitute fonts off): a drag over `world` shows the
float bubble at the end of the selection; its Highlight button highlights in yellow and the
edit bubble replaces it; a click on blank paper dismisses it; a click on the highlight shows
the edit bubble again, which follows a zoom; its colour button opens the picker, whose blue
row recolours the highlight; its Delete removes it. The toolbar's Highlight button (no
selection) turns the tool on and opens the pop-over; its pink swatch makes pink current; a
drag over `safe` then highlights at once in pink; the slider sets the thickness (press and
drag); the "Show all" switch hides the highlight (white) and shows it again; the edit bubble's
Comment adds a note anchored to the highlight's quads and reopens it later; Escape closes the
pop-over and dismisses the bubble; with the tool off a new selection's bubble goes on Escape
and on a page change. Results go into `bubble.txt` as `key: value` lines. -/
def smokeBubble (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  discard <| run ["update"]
  let px (p : Pt) : IO String := do
    let s ← st.get
    let some bx := shownBox s | return "<no page>"
    let q := toScreen s.shownZoom s.shownRot bx p
    try run [photoOf s.page, "get", toString q.x.floor, toString q.y.floor]
    catch _ => pure "<outside>"
  let idle : IO Unit := discard <| run ["update", "idletasks"]
  let clickAt (pos : String × String) : IO Unit := do
    let t := toString (← IO.monoMsNow)
    sendEvent ".c" "<ButtonPress-1>" ["-x", pos.1, "-y", pos.2, "-time", t]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2, "-time", t]
    idle
  -- Window position of a canvas point.
  let winOf (x y : Rat) : IO (String × String) := do
    let vx := (View.parseDecimal (← run [".c", "canvasx", "0"])).getD 0
    let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
    return (toString (x - vx).floor, toString (y - vy).floor)
  let btnPos (b : Bubble.Btn) : IO (Option (String × String)) := do
    let some (k, r) := (← st.get).bubble | return none
    let some (_, x0, x1) := k.layout.find? (·.1 == b) | return none
    return some (← winOf (r.x0 + (x0 + x1) / 2) ((r.y0 + r.y1) / 2))
  let clickBtn (b : Bubble.Btn) : IO Unit := do
    if let some pos ← btnPos b then clickAt pos
  let kindName : IO String := return match (← st.get).bubble with
    | some (.float, _) => "float"
    | some (.edit, _) => "edit"
    | some (.editor, _) => "editor"
    | none => "none"
  let count : IO Nat := return (← st.get).marks.marks.size
  let popClickAt (x y : Rat) : IO Unit := do
    sendEvent ".hlbar" "<ButtonPress-1>" ["-x", toString x.floor, "-y", toString y.floor]
    sendEvent ".hlbar" "<ButtonRelease-1>" ["-x", toString x.floor, "-y", toString y.floor]
  let .ok ix ← pageIndex st 0 | do
    IO.FS.writeFile (file "bubble.txt") "error: no text index\n"
    discard <| run ["destroy", "."]
  let rangeOf (q : String) : Option (Nat × Nat) := (ix.hits (Select.normQuery q))[0]?
  let (some (wa, wb), some (sa, sb)) := (rangeOf "world", rangeOf "safe") | do
    IO.FS.writeFile (file "bubble.txt") "error: words not found\n"
    discard <| run ["destroy", "."]
  let dragSel (a b : Nat) : IO Unit := do
    if let (some p0, some p1) := (← cellWindowPos st ix a, ← cellWindowPos st ix b) then
      sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
      sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
      sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
      idle
  let some world := (Select.rangeBoxes ix.cells wa wb).head? | return
  let some safe := (Select.rangeBoxes ix.cells sa sb).head? | return
  let worldC : Pt := ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩
  let safeAbove : Pt := ⟨(safe.llx + safe.urx) / 2, (712.6 + safe.ury) / 2⟩
  let some wpos ← boxWindowPos st world | return
  let some spos ← boxWindowPos st safe | return
  let some blank ← boxWindowPos st ⟨300, 400, 300, 400⟩ | return
  -- The bubble's right edge and top against the last point of the boxes `bs` (page space).
  let atEnd (bs : List Box) : IO Bool := do
    let s ← st.get
    let some bx := shownBox s | return false
    let some (_, r) := s.bubble | return false
    let some (lx, ly) := Bubble.lastPoint (bs.map (canvasR s bx)) | return false
    return r.x1 == lx && r.y0 == ly + Bubble.gap
  out := out.push s!"bubble0: {← kindName} {← tagCount "bub"}"
  -- 1. A drag over `world`: the float bubble at the end of the selection.
  dragSel wa wb
  out := out.push s!"sel-world: {(← st.get).sel.isSome}"
  out := out.push s!"bubble-float: {← kindName} {decide ((← tagCount "bub") > 0)}"
  out := out.push s!"bubble-at-end: {← atEnd [world]}"
  -- 2. Its Highlight button.
  clickBtn .highlight
  out := out.push s!"marks-after-bubble-highlight: {← count}"
  out := out.push s!"world-yellow: {← px worldC}"
  out := out.push s!"bubble-after-highlight: {← kindName} {← atEnd [world]}"
  -- 3. A click on blank paper dismisses it.
  clickAt blank
  out := out.push s!"bubble-after-blank: {← kindName} {← tagCount "bub"}"
  -- 4. A click on the highlight: the edit bubble; it follows a zoom.
  clickAt wpos
  out := out.push s!"bubble-edit: {← kindName} {(← st.get).markSel.isSome}"
  sendKey "plus"
  out := out.push s!"bubble-zoom: {← kindName} {← atEnd [world]}"
  sendKey "minus"
  -- 5. The colour button opens the picker; its blue row recolours the highlight.
  clickBtn .color
  out := out.push s!"picker-open: {(← st.get).pickerAt.isSome} {decide ((← tagCount "picker") > 0)}"
  if let some pr := (← st.get).pickerAt then
    if let some (_, x, y) := (Bubble.pickerSwatches pr).find? (·.1 == .blue) then
      clickAt (← winOf x y)
  out := out.push s!"world-blue: {← px worldC}"
  out := out.push s!"picker-closed: {(← st.get).pickerAt.isNone} {← tagCount "picker"}"
  out := out.push s!"bubble-after-pick: {← kindName}"
  -- 6. Delete.
  clickBtn .delete
  out := out.push s!"marks-after-bubble-delete: {← count}"
  out := out.push s!"world-after-delete: {← px worldC}"
  out := out.push s!"bubble-after-delete: {← kindName} {← tagCount "bub"}"
  -- 7. The toolbar's Highlight button without a selection: tool on, pop-over open.
  sendEvent ".bar.highlight" "<ButtonPress-1>" ["-x", "16", "-y", "16"]
  sendEvent ".bar.highlight" "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  idle
  out := out.push s!"popover: {← run ["winfo", "ismapped", ".hlbar"]} {← run ["set", Menu.hlToolVar]} {← run ["set", "::safepdf::btn(tog,.bar.highlight)"]}"
  let px0 := (View.parseDecimal (← run ["winfo", "x", ".hlbar"])).getD 0
  let bR := (View.parseDecimal (← run ["winfo", "rootx", ".bar.highlight"])).getD 0 -
    (View.parseDecimal (← run ["winfo", "rootx", "."])).getD 0 +
    (View.parseDecimal (← run ["winfo", "width", ".bar.highlight"])).getD 0
  out := out.push s!"popover-right-aligned: {px0 + Bubble.Popover.width == bR}"
  popClickAt (Bubble.Popover.swatchX 3) Bubble.Popover.swatchY
  out := out.push s!"color-after-swatch: {(← st.get).hlColor.name} {← run ["set", Menu.colorVar]}"
  -- 8. With the tool on, a drag over `safe` highlights at once.
  dragSel sa sb
  out := out.push s!"marks-tool: {← count} {(← st.get).sel.isSome}"
  out := out.push s!"safe-pink: {← px safeAbove}"
  -- 9. The slider: a press sets the thickness, a drag moves it.
  popClickAt (Bubble.Popover.thumbX 20) Bubble.Popover.sliderY
  let t1 := (← st.get).ui.thickness
  sendEvent ".hlbar" "<ButtonPress-1>" ["-x", toString (Bubble.Popover.thumbX 20).floor, "-y",
    toString Bubble.Popover.sliderY.floor]
  sendEvent ".hlbar" "<B1-Motion>" ["-x", "300", "-y", toString Bubble.Popover.sliderY.floor,
    "-state", "256"]
  sendEvent ".hlbar" "<ButtonRelease-1>" ["-x", "300", "-y", toString Bubble.Popover.sliderY.floor,
    "-state", "256"]
  out := out.push s!"thickness: {t1} {(← st.get).ui.thickness}"
  -- 10. "Show all" off hides the highlight, on shows it again.
  let t := Bubble.Popover.toggleRect
  popClickAt ((t.x0 + t.x1) / 2) ((t.y0 + t.y1) / 2)
  out := out.push s!"showall-off: {← px safeAbove} {← run ["set", Menu.showAllVar]}"
  clickAt spos
  out := out.push s!"hidden-not-selectable: {(← st.get).markSel.isNone}"
  popClickAt ((t.x0 + t.x1) / 2) ((t.y0 + t.y1) / 2)
  out := out.push s!"showall-on: {← px safeAbove} {← run ["set", Menu.showAllVar]}"
  -- 11. Comment through the edit bubble: a note on the highlight's quads; reopened later.
  clickAt spos
  out := out.push s!"bubble-safe: {← kindName}"
  let hlId := (← st.get).markSel
  clickBtn .comment
  out := out.push s!"comment-popup: {← run ["winfo", "exists", ".note"]} {← count}"
  let anchored : IO Bool := do
    let s ← st.get
    let some h := hlId.bind s.marks.find? | return false
    return (s.marks.noteOn 0 h.quads).isSome
  out := out.push s!"comment-anchored: {← anchored}"
  try
    discard <| run [".note.t", "insert", "end", "On safe"]
    discard <| run [".note.b.save", "invoke"]
  catch _ => pure ()
  clickAt spos
  clickBtn .comment
  let shown ← try run [".note.t", "get", "1.0", "end - 1 chars"] catch _ => pure "<none>"
  out := out.push s!"comment-reopened: {← run ["winfo", "exists", ".note"]} {shown} {← count}"
  discard <| run ["destroy", ".note"]
  -- 12. Escape closes the pop-over and dismisses the bubble (the tool stays on). (Wait past
  -- Tk's double-click time first: generated clicks in quick succession count as a double
  -- click, which with the tool on would highlight the word.)
  discard <| run ["after", "600"]
  clickAt spos
  out := out.push s!"before-escape: {← kindName} {← run ["winfo", "ismapped", ".hlbar"]} {← count}"
  sendKey "Escape"
  out := out.push s!"after-escape: {← kindName} {← tagCount "bub"} {← run ["winfo", "ismapped", ".hlbar"]} {(← st.get).ui.tool}"
  -- 13. Tool off (Edit menu); a selection's bubble goes on Escape and on a page change. The
  -- drags run from the end of `world` back to its start: the `safe` comment's icon covers the
  -- start of `world`, and since task 16.4 a press on a note icon drags the note.
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.hlTool.label]
  out := out.push s!"tool-off: {(← st.get).ui.tool} {← run ["set", Menu.hlToolVar]}"
  dragSel (wb - 1) wa
  out := out.push s!"float-again: {← kindName} {← count}"
  sendKey "Escape"
  out := out.push s!"float-escape: {← kindName} {(← st.get).sel.isSome}"
  dragSel (wb - 1) wa
  sendKey "End"
  out := out.push s!"page-change: {(← st.get).page + 1} {← kindName} {← tagCount "bub"}"
  IO.FS.writeFile (file "bubble.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

end SafePdf.Shell.App.Viewer.Smoke
