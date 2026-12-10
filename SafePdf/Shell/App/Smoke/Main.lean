import SafePdf.Shell.App.Smoke.Panels

/-!
# The viewer's test executable: smoke dispatcher and hooks (task 17.4a)

Plan.md §6 "Phase 17 — Capability theorems" (ledger Decisions 17.1 §8): `viewer-test`
(`apps/SafePdfViewerTest.lean`) is the viewer plus its test drivers and is never shipped. It
reads the test-only environment (`SAFEPDF_VIEWER_SMOKE`, `SAFEPDF_VIEWER_SMOKE_MODE`,
`SAFEPDF_VIEWER_DRIVE`, `SAFEPDF_VIEWER_PLATFORM`, `SAFEPDF_WORKER_DEADLINE_MS`, and on macOS
`SAFEPDF_SMOKE_FOREGROUND`, `SAFEPDF_SMOKE_TRACE_ACTIVATION`) into a `Viewer.Hooks` record
(`hooksOfEnv`) and the shim's test options (`shimOptionsOfEnv`, task 17.6) and runs
`Viewer.main` with them. The shipped `viewer` runs
`Viewer.main` with the empty record, so none of this code or these variables is in it.
-/

namespace SafePdf.Shell.App.Viewer.Smoke

open SafePdf.Shell
open SafePdf.Core.Doc (Doc)
open SafePdf.Core.Raster (Clip.Image)
open SafePdf.Core.Raster.Geom (Pt Box rotAdd toPage toScreen)

/-- One step of the smoke test. Every step but the last schedules the next one 300 ms later
(the prefetch runs 100 ms after a page is shown). Files written into the smoke directory:
* step 0: `f` (fit page; the viewer opens in Automatic Zoom);
* step 1: `page-1.ppm` (fit page), then `Next`;
* step 2: `page-2.ppm`, `state.txt` (title, status, page; the status says whether page 2
  came from the prefetched cache); then `Home`, `0` (100 %);
* step 3: `zoom-100.ppm`, then `+`; step 4: `zoom-in.ppm` (125 %), then `-` `-`;
* step 5: `zoom-out.ppm` (75 %), then `r`; step 6: `rot.ppm` (75 %, 90°), then `R` and
  `+` ×4 (200 %), and the scroll test: `Down`, `Next` must scroll within page 1; `Next`
  repeated must reach page 2; `Prior` at the top of page 2 must reach the bottom of page 1;
  results in `view.txt`.
A document that failed to open ends after step 2. -/
def smoke (st : IO.Ref State) : IO Unit := do
  let s ← st.get
  let some dir := s.smokeDir | return
  if s.smokeMode == "text" then smokeText st dir; return
  if s.smokeMode == "worker" then
    try smokeWorker st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "worker.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "nav" then smokeNav st dir; return
  if s.smokeMode == "menu" then smokeMenu st dir; return
  if s.smokeMode == "toolbar" then smokeToolbar st dir; return
  if s.smokeMode == "bubble" then
    try smokeBubble st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "bubble.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "save" || s.smokeMode == "reopen" || s.smokeMode == "encrypted" ||
      s.smokeMode == "edit" then
    let name := s!"{s.smokeMode}.txt"
    try
      if s.smokeMode == "save" then smokeSave st dir
      else if s.smokeMode == "reopen" then smokeReopen st dir
      else if s.smokeMode == "edit" then smokeEdit st dir
      else smokeEncrypted st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / name) s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "undo" then
    try smokeUndo st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "undo.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "xfdf" then
    try smokeXfdf st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "xfdf.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "modes" || s.smokeMode == "scroll" then
    let name := s!"{s.smokeMode}.txt"
    try
      if s.smokeMode == "modes" then smokeModes st dir else smokeScroll st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / name) s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "wheelflow" then
    try smokeWheelFlow st dir
    catch e =>
      -- Task 10.c2: appended, after the lines already written.
      appendLine ((dir : System.FilePath) / "wheelflow.txt") s!"error: {e}"
      progressLine s!"wheelflow-progress: error: {e}"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "async" then
    try smokeAsync st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "async.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "keys" then
    try smokeKeys st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "keys.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "r4" then
    try smokeR4 st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "r4.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "honest" then
    try smokeHonest st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "honest.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "opensettings" then
    try smokeOpenSettings st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "opensettings.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "thumbs" || s.smokeMode == "thumbperf" then
    try
      if s.smokeMode == "thumbs" then smokeThumbs st dir else smokeThumbPerf st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / s!"{s.smokeMode}.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "interleave" then
    try smokeInterleave st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "interleave.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "attach" then
    try smokeAttach st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "attach.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "layers" then
    try smokeLayers st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "layers.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "noteclose" then
    try smokeNoteClose st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "noteclose.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "tint" then
    try smokeTint st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "tint.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "dismiss" then
    try smokeDismiss st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "dismiss.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "tools" then
    try smokeTools st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "tools.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "savedlg" then
    try smokeSaveDialogs st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "savedlg.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "lockdown" then
    try smokeLockdown st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "lockdown.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "editors" || s.smokeMode == "editors-shot" then
    try
      if s.smokeMode == "editors" then smokeEditors st dir else smokeEditorsShot st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "editors.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "m9" || s.smokeMode == "m9-reopen" || s.smokeMode == "m9-shot" then
    let name := s!"{s.smokeMode}.txt"
    try
      if s.smokeMode == "m9" then smokeM9 st dir
      else if s.smokeMode == "m9-shot" then smokeM9Shot st dir
      else smokeM9Reopen st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / name) s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  if s.smokeMode == "marks" then
    try smokeMarks st dir
    catch e =>
      IO.FS.writeFile ((dir : System.FilePath) / "marks.txt") s!"error: {e}\n"
      discard <| run ["destroy", "."]
    return
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  -- Writing an empty photo fails in Tk; that only means there is nothing to write.
  let write (name : String) : IO Unit :=
    try discard <| run [photoOf (← st.get).page, "write", ((dir : System.FilePath) / name).toString,
      "-format", "ppm"]
    catch _ => pure ()
  let next : IO Unit := discard <| run ["after", "300", "::safepdf::emit smoke"]
  let yview : IO String := run [".c", "yview"]
  match s.smokeStep with
  | 0 =>
    -- Fit page first (the default is Automatic Zoom, task 9.7), so that Next turns the page
    -- and the prefetch of page 2 happens before step 1 looks at it.
    sendKey "f"
    next
  | 1 =>
    write "page-1.ppm"
    if s.pageCount ≥ 2 then sendKey "Next"
    next
  | 2 =>
    if s.pageCount ≥ 2 then write "page-2.ppm"
    let title ← run ["wm", "title", "."]
    let status ← run [".status", "cget", "-text"]
    IO.FS.writeFile ((dir : System.FilePath) / "state.txt")
      s!"title: {title}\nstatus: {status}\npage: {(← st.get).page + 1}/{s.pageCount}\n"
    if s.pageCount ≥ 2 then
      sendKey "Home"; sendKey "0"; next
    else discard <| run ["destroy", "."]
  | 3 => write "zoom-100.ppm"; sendKey "plus"; next
  | 4 => write "zoom-in.ppm"; sendKey "minus"; sendKey "minus"; next
  | 5 => write "zoom-out.ppm"; sendKey "r"; next
  | 6 =>
    write "rot.ppm"
    sendKey "R"
    for _ in [0:4] do sendKey "plus"
    let x0 ← run [".c", "xview"]
    let y0 ← yview
    sendKey "Down"
    let y1 ← yview
    sendKey "Next"
    let y2 ← yview
    let p2 := (← st.get).page + 1
    let mut n := 0
    while (← st.get).page == 0 && n < 30 do
      sendKey "Next"; n := n + 1
    let p3 := (← st.get).page + 1
    let y3 ← yview
    sendKey "Prior"
    let p4 := (← st.get).page + 1
    let y4 ← yview
    let s' ← st.get
    IO.FS.writeFile ((dir : System.FilePath) / "view.txt")
      s!"scaling-milli: {(s'.scaling * 1000).floor}\nzoom: {View.zoomPct s'.shownZoom s'.scaling}\n\
        x0: {x0}\ny0: {y0}\ny-down: {y1}\ny-pagedown: {y2}\npage-after-pagedown: {p2}\n\
        pagedowns: {n}\npage-after-pagedowns: {p3}\ny-page2: {y3}\n\
        page-after-prior: {p4}\ny-prior: {y4}\ncache-entries: {s'.cache.entries.size}\n\
        status: {← run [".status", "cget", "-text"]}\n"
    discard <| run ["destroy", "."]
  | _ => discard <| run ["destroy", "."]

/-- The usage lines of the test executable's environment variables. -/
def testUsage : String :=
  "
SAFEPDF_VIEWER_SMOKE=DIR: scripted smoke test writing images and state into DIR, then exit
(SAFEPDF_VIEWER_SMOKE_MODE=text: the selection/copy/search steps instead;
SAFEPDF_VIEWER_SMOKE_MODE=nav: the outline/link/history/go-to steps;
SAFEPDF_VIEWER_SMOKE_MODE=menu: the menubar steps;
SAFEPDF_VIEWER_SMOKE_MODE=toolbar: the toolbar and sidebar steps;
SAFEPDF_VIEWER_SMOKE_MODE=marks: the highlight and note steps;
SAFEPDF_VIEWER_SMOKE_MODE=bubble: the selection bubble and Highlight pop-over steps;
SAFEPDF_VIEWER_SMOKE_MODE=save / reopen / encrypted: the save flow, reopening the saved file,
saving an encrypted file).
SAFEPDF_VIEWER_SMOKE_MODE=xfdf: XFDF export and import (task 9.11);
SAFEPDF_VIEWER_SMOKE_MODE=editors: Add text and Draw, save, move, delete (task 9.9);
=editors-shot: a text box, a drawing and the Draw pop-over, kept up 20 s for a screenshot;
SAFEPDF_VIEWER_SMOKE_MODE=modes: the view-mode steps; =scroll: scroll the document through in
the vertical mode and write timings (a benchmark).
SAFEPDF_VIEWER_SMOKE_MODE=lockdown: Tk send and hostile X resources (task 8.7).
SAFEPDF_VIEWER_SMOKE_MODE=async: rendering on worker threads, placeholders, stale results
(task 8.8).
SAFEPDF_VIEWER_DRIVE=1: test hook keeping Tk's send command (scripts/viewer-corpus.sh drives
the viewer through it); without it other X clients cannot send Tcl to the viewer.
SAFEPDF_VIEWER_SMOKE_MODE=opensettings: the document open settings steps (task 9.r8).
SAFEPDF_VIEWER_PLATFORM=aqua (smoke runs only): the aqua key mapping on X11.
SAFEPDF_WORKER_DEADLINE_MS=N (smoke runs only): the worker request deadline.
macOS: a smoke run stays in the background (never activated, windows transparent and off
screen) unless SAFEPDF_SMOKE_FOREGROUND=1; SAFEPDF_SMOKE_TRACE_ACTIVATION=1 logs each blocked
activation call."

/-- The test hooks from this process's environment: a smoke run under `SAFEPDF_VIEWER_SMOKE=DIR`
(mode `SAFEPDF_VIEWER_SMOKE_MODE`, the aqua mapping under `SAFEPDF_VIEWER_PLATFORM=aqua`, the
worker deadline `SAFEPDF_WORKER_DEADLINE_MS`). -/
def hooksOfEnv : IO Hooks := do
  let smokeDir ← IO.getEnv "SAFEPDF_VIEWER_SMOKE"
  let smokeMode := (← IO.getEnv "SAFEPDF_VIEWER_SMOKE_MODE").getD ""
  let smk := smokeDir.map (·, smokeMode)
  let forceAqua := smk.isSome && (← IO.getEnv "SAFEPDF_VIEWER_PLATFORM") == some "aqua"
  let deadline ← if smk.isSome then
      pure ((← IO.getEnv "SAFEPDF_WORKER_DEADLINE_MS").bind String.toNat?)
    else pure none
  return { smoke := smk, forceAqua, workerDeadlineMs := deadline, step := smoke,
           usage := testUsage }

/-- The shim's test options from this process's environment (task 17.6; before task 17.4a/17.6
`c/tk_shim.c` read them itself, so the shipped viewer did): Tk's `send` kept under
`SAFEPDF_VIEWER_DRIVE=1` (the drive mode of `scripts/viewer-corpus.sh`); on macOS the
background mode of a smoke run (task 10.11: `SAFEPDF_VIEWER_SMOKE` set and not empty, unless
`SAFEPDF_SMOKE_FOREGROUND=1`) and its activation trace (`SAFEPDF_SMOKE_TRACE_ACTIVATION=1`). -/
def shimOptionsOfEnv : IO Unit := do
  let keepSend := (← IO.getEnv "SAFEPDF_VIEWER_DRIVE") == some "1"
  let smoke := ((← IO.getEnv "SAFEPDF_VIEWER_SMOKE").getD "") != ""
  let background := smoke && (← IO.getEnv "SAFEPDF_SMOKE_FOREGROUND") != some "1"
  let trace := (← IO.getEnv "SAFEPDF_SMOKE_TRACE_ACTIVATION") == some "1"
  Shim.setTestOptions keepSend background trace

/-- Entry point of `viewer-test`: the shim's test options (`shimOptionsOfEnv`), then the viewer
with the hooks of `hooksOfEnv`. -/
def main (args : List String) : IO UInt32 := do
  shimOptionsOfEnv
  Viewer.main args (← hooksOfEnv)

end SafePdf.Shell.App.Viewer.Smoke
