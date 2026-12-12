import SafePdf.Shell.App.Smoke.Editors

/-!
# Viewer smoke drivers: the thumbnails, interleaving, attachments, layers, undo, tint and honest-UI steps (task 17.4a)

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

/-- Waits until the thumbnails panel has rendered every thumbnail it wants (task 9.r9 smoke
tests): processes Tk events, starts renders (`thumbView`), waits for them (`thumbPoll`). -/
def thumbSettle (st : IO.Ref State) : IO Unit := do
  for _ in [0:400] do
    discard <| run ["update"]
    thumbView st
    let js := (← st.get).thJobs
    if js.isEmpty then break
    for j in js do discard <| IO.wait j.task
    thumbPoll st
  discard <| run ["update"]

/-- `VmRSS` and `VmHWM` of this process in KiB (Linux `/proc/self/status`; `0` elsewhere). -/
def memKiB : IO (Nat × Nat) := do
  let txt ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let field (k : String) : Nat :=
    match (txt.splitOn "\n").find? (·.startsWith k) with
    | some l => (((l.drop k.length).toString.trimAscii.toString.splitOn " ").head?.bind (·.toNat?)).getD 0
    | none => 0
  return (field "VmRSS:", field "VmHWM:")

/-- One line describing the sidebar for the thumbnails smoke test: shown, panel, the panel
buttons mapped, the toggle mapped, the heading, thumbnails laid out / rendered / kept, the
highlighted and selected page, the current page. -/
def thumbRow (st : IO.Ref State) (name : String) : IO String := do
  discard <| run ["update"]
  let s ← st.get
  let mut btns : List String := []
  for i in Sidebar.panels do
    if (← run ["winfo", "ismapped", i.button]) == "1" then btns := btns ++ [i.key]
  let vis := match ← thumbBand s with
    | some (top, bot) => Sidebar.thumbsIn s.thSlots top bot
    | none => []
  return s!"{name}: shown={s.outlineShown} panel={s.panel.info.key} \
    buttons={",".intercalate btns} toggle={← run ["winfo", "ismapped", ".bar.sidebar"]} \
    head={← run [".ol.h", "cget", "-text"]} slots={s.thSlots.size} rendered={s.thRendered} \
    have={s.thHave.length} visible={vis.length} first-visible={(vis.head?.map (· + 1)).getD 0} \
    marked={(s.thMarked.map (· + 1)).getD 0} sel={(s.thSel.map (· + 1)).getD 0} \
    page={s.page + 1} photos={(← run ["image", "names"]).splitOn " " |>.filter (·.startsWith "::safepdf::th") |>.length} \
    status={← run [".status", "cget", "-text"]}"

/-- Window y in `.ol.th` of the middle of page `p`'s thumbnail, scrolled into view first. -/
def thumbWinY (st : IO.Ref State) (p : Nat) : IO (Option String) := do
  let s ← st.get
  let some t := s.thSlots[p]? | return none
  thumbSee st t
  discard <| run ["update"]
  let some (top, _) ← thumbBand (← st.get) | return none
  return some (toString ((t.y + t.h / 2 : Nat) - (top : Int)))

/-- Smoke steps of task 9.r9 (`SAFEPDF_VIEWER_SMOKE_MODE=thumbs`), started on
`th-outline.pdf` (60 pages with an outline, page 5 `/Rotate 90`) next to `th-thumbs.pdf` (60
pages, `/PageMode /UseThumbs`, no outline) and `th-plain.pdf` (3 pages, nothing). Writes one
`thumbRow` per step to `thumbs.txt`: opened with the outline and both buttons; the Thumbnails
button (lazy: only the visible thumbnails and the margin rendered); the rotated page's slot;
a click on thumbnail 3; the main view at page 40 (highlight follows, scrolled into view);
Down, Down, Return in the panel; the panel scrolled to the end (at most
`Sidebar.thumbBudget` kept); a rotation (laid out again); the UseThumbs file (opens with
thumbnails, no outline button, no note); the plain file (closed, toggle shown) and its
toggle (thumbnails). -/
def smokeThumbs (st : IO.Ref State) (dir : String) : IO Unit := do
  let base := dirOf ((← st.get).path.getD "")
  let mut out : Array String := #[]
  settle st
  out := out.push (← thumbRow st "outline-open")
  discard <| run ["::safepdf::btnInvoke", ".ol.sw.thumbnails"]
  thumbSettle st
  out := out.push (← thumbRow st "thumbs-open")
  let s ← st.get
  out := out.push s!"rot-slot: {(s.thSlots[4]?.map fun t => s!"{t.w}x{t.h}").getD "-"} \
    {(s.thSlots[0]?.map fun t => s!"{t.w}x{t.h}").getD "-"}"
  -- Click on thumbnail 3.
  if let some y ← thumbWinY st 2 then
    sendEvent ".ol.th" "<ButtonRelease-1>" ["-x", "100", "-y", y]
  settle st
  thumbSettle st
  out := out.push (← thumbRow st "click-3")
  -- The main view goes to page 40: the highlight follows and is scrolled into view.
  discard <| run ["::safepdf::emit", "goto", "40"]
  settle st
  thumbSettle st
  out := out.push (← thumbRow st "main-40")
  -- Keyboard: Down, Down, Return.
  sendEvent ".ol.th" "<Key-Down>"
  sendEvent ".ol.th" "<Key-Down>"
  out := out.push (← thumbRow st "keys-down2")
  sendEvent ".ol.th" "<Key-Return>"
  settle st
  thumbSettle st
  out := out.push (← thumbRow st "keys-return")
  -- Scroll the panel through the whole document: at most the budget is kept.
  let mut maxHave := 0
  for k in [0:11] do
    discard <| run [".ol.th", "yview", "moveto", fmtFrac ((k : Rat) / 10)]
    thumbSettle st
    maxHave := max maxHave (← st.get).thHave.length
  out := out.push s!"{← thumbRow st "scrolled-end"} max-have={maxHave} budget={Sidebar.thumbBudget}"
  -- Rotation: laid out again with the rotated sizes.
  discard <| run ["::safepdf::emit", "rotate", "cw"]
  settle st
  thumbSettle st
  let s ← st.get
  out := out.push (← thumbRow st "rotated")
  out := out.push s!"rotated-slots: slot1={(s.thSlots[0]?.map fun t => s!"{t.w}x{t.h}").getD "-"} \
    slot5={(s.thSlots[4]?.map fun t => s!"{t.w}x{t.h}").getD "-"}"
  -- A UseThumbs file without an outline opens with the thumbnails.
  openPath st s!"{base}/th-thumbs.pdf"
  settle st
  thumbSettle st
  out := out.push (← thumbRow st "usethumbs")
  -- A file with neither: closed, but the toggle shows and opens the thumbnails.
  openPath st s!"{base}/th-plain.pdf"
  settle st
  out := out.push (← thumbRow st "plain")
  discard <| run ["::safepdf::btnInvoke", ".bar.sidebar"]
  thumbSettle st
  out := out.push (← thumbRow st "plain-toggle")
  discard <| run ["::safepdf::btnInvoke", ".bar.sidebar"]
  out := out.push (← thumbRow st "plain-toggle2")
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "thumbs.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Thumbnail performance (task 9.r9, `SAFEPDF_VIEWER_SMOKE_MODE=thumbperf` on any file):
reopens the start-up file with the thumbnails panel (as the event loop runs it: Tk events and
`poll` until the visible thumbnails are shown) and writes `thumbperf.txt`: time to open, to
the first thumbnail and to every visible one; the longest main-view page change (Next)
while thumbnails render; then the panel scrolled through the whole document in steps of one
panel height: total time, most thumbnails kept, thumbnails rendered; memory (VmRSS before,
after the first screen, VmHWM at the end, KiB). -/
def smokeThumbPerf (st : IO.Ref State) (dir : String) : IO Unit := do
  let path := (← st.get).path.getD ""
  let (rss0, _) ← memKiB
  let t0 ← IO.monoNanosNow
  st.modify ({ · with panel := .thumbnails })
  openPath st path
  if !(← st.get).outlineShown then showSidebar st (some .thumbnails)
  if (← st.get).panel != .thumbnails then showPanel st .thumbnails
  let tOpen ← IO.monoNanosNow
  -- The event loop: until every visible thumbnail is shown (at most 60 s).
  let mut tAll := 0
  for _ in [0:30000] do
    discard <| run ["update"]
    let s ← st.get
    if let some (top, bot) ← thumbBand s then
      let vis := Sidebar.thumbsIn s.thSlots top bot
      if !vis.isEmpty && vis.all s.thHave.contains then
        tAll := (← IO.monoNanosNow) - t0
        break
    IO.sleep 2
  let (rss1, _) ← memKiB
  -- Page changes of the main view while thumbnails render.
  let mut worst := 0
  discard <| run [".ol.th", "yview", "moveto", "0.5"]
  for _ in [0:5] do
    let a ← IO.monoNanosNow
    discard <| run ["::safepdf::emit", "next"]
    let b ← IO.monoNanosNow
    worst := max worst (b - a)
    discard <| run ["update"]
  -- Scroll the panel through the document.
  let t1 ← IO.monoNanosNow
  let s ← st.get
  let hgt := ((← run ["winfo", "height", ".ol.th"]).toNat?).getD 1
  let steps := s.thHeight / (max hgt 1) + 1
  let mut maxHave := 0
  for k in [0:steps + 1] do
    discard <| run [".ol.th", "yview", "moveto", fmtFracFine ((k : Rat) / (steps : Rat))]
    thumbSettle st
    maxHave := max maxHave (← st.get).thHave.length
  let t2 ← IO.monoNanosNow
  let (rss2, hwm) ← memKiB
  let s ← st.get
  IO.FS.writeFile ((dir : System.FilePath) / "thumbperf.txt")
    s!"file: {path}\npages: {s.pageCount}\nopen-ms: {formatMs (tOpen - t0)}\n\
      first-thumb-ms: {(s.thFirstNs.map formatMs).getD "-"}\nvisible-thumbs-ms: {formatMs tAll}\n\
      worst-next-ms: {formatMs worst}\nscroll-all-ms: {formatMs (t2 - t1)}\nscroll-steps: {steps + 1}\n\
      max-kept: {maxHave}\nbudget: {Sidebar.thumbBudget}\nrendered: {s.thRendered}\n\
      rss0-kib: {rss0}\nrss-first-screen-kib: {rss1}\nrss-end-kib: {rss2}\nhwm-kib: {hwm}\n"
  discard <| run ["destroy", "."]

/-- Task 12.3b: the live photos without a reservation plus the reservations without a live
photo (expected 0): page photos with an image, tile photos (task 16.12) and kept thumbnails
against `photoTix`, and each reservation against its Tk image's present size
(`Budget.photoBytes`). -/
def photoMismatch (st : IO.Ref State) : IO Nat := do
  let s ← st.get
  let live := (s.photos.toList.filterMap fun (p, r) => match r with
    | .ok _ => some (photoOf p) | .error _ => none) ++ s.thHave.map thumbPhoto ++
    (s.tiles.toList.filter (·.res.toBool)).map (tilePhoto ·.key)
  let mut bad := (live.filter fun n => !s.photoTix.any (·.1 == n)).length
  for (n, t) in s.photoTix do
    if !live.contains n then bad := bad + 1; continue
    let w := (← run ["image", "width", n]).toNat?.getD 0
    let h := (← run ["image", "height", n]).toNat?.getD 0
    if Budget.photoBytes w h != t.bytes then bad := bad + 1
  if s.photoPool.used != s.photoTix.foldl (fun a (_, t) => a + t.bytes) 0 then bad := bad + 1
  return bad

/-- **The interleave scenario** (task 12.3, `SAFEPDF_VIEWER_SMOKE_MODE=interleave`, driven by
`scripts/interleave.sh`, which samples the resident memory of this process and of its workers
meanwhile): reopens the start-up file with the thumbnails panel and runs `rounds` rounds of
zoom in `zoomSteps` steps (from 75 % to 200 %), two searches (a frequent word and one that is nowhere, which indexes every page under
one work allowance), the thumbnails panel scrolled on, two page changes and zoom out as many steps
— each
step followed by 250 ms of the event loop, so renders, thumbnails and text requests overlap.
Task 12.3b adds the deep zoom phase: 600 % and then 800 %, each scrolled through the whole
document in 12 steps of 400 ms (task 16.12: the pages are tiled there, no longer zoom-limited;
the resident memory after each step is logged). Then waits for everything in flight and writes
`interleave.txt`: the pool's peak and what it holds at the end (must be nothing: no
reservation leaks), waits, lowered thumbnails, refusals, unreserved text requests, stopped
searches, renders and worker statistics; the photo pool's peak, evictions, refusals and
`photoMismatch` (expected 0), the deep zoom steps, status line and peak. -/
def smokeInterleave (st : IO.Ref State) (dir : String) (rounds : Nat := 8) (zoomSteps : Nat := 4) :
    IO Unit := do
  let mut deepSteps := 0
  let path := (← st.get).path.getD ""
  let t0 ← IO.monoNanosNow
  st.modify ({ · with panel := .thumbnails })
  openPath st path
  if !(← st.get).outlineShown then showSidebar st (some .thumbnails)
  if (← st.get).panel != .thumbnails then showPanel st .thumbnails
  let pump (ms : Nat) : IO Unit := do
    let t ← IO.monoMsNow
    let stop := t + ms
    while (← IO.monoMsNow) < stop do
      discard <| run ["update"]
      IO.sleep 5
  let rssNow : IO Nat := do
    let (r, _) ← memKiB
    if r > 0 then return r
    try
      let o ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)] }
      return o.stdout.trimAscii.toString.toNat?.getD 0
    catch _ => return 0
  let mut log : Array String := #[]
  pump 500
  for r in [0:rounds] do
    for _ in [0:zoomSteps] do
      discard <| run ["::safepdf::emit", "zoom", "in"]
      pump 250
    find st ["next", "the"]
    pump 250
    find st ["next", "zqxjkvw"]
    pump 250
    discard <| run [".ol.th", "yview", "moveto", fmtFracFine ((r : Rat) / (rounds : Rat))]
    discard <| run ["::safepdf::emit", "thView"]
    pump 250
    discard <| run ["::safepdf::emit", "next"]
    pump 250
    discard <| run ["::safepdf::emit", "next"]
    pump 250
    for _ in [0:zoomSteps] do
      discard <| run ["::safepdf::emit", "zoom", "out"]
      pump 250
    let s ← st.get
    log := log.push s!"round {r}: page {s.page + 1} pool-used {s.pool.used} held {s.pool.held.length} jobs {s.jobs.size} thumbs {s.thJobs.size} rss-kib {← rssNow} photo-pool {s.photoPool.used} cache {s.cache.bytes} status {← run [".status", "cget", "-text"]}"
  -- Task 12.3b: the deep zoom phase — 600 % and 800 %, scrolled through the document.
  let mut rssPeak := 0
  -- Task 16.12: the pages are tiled there (no zoom limit): steps whose current page is tiled
  -- and shows tiles, the most tiles at once.
  let mut tiledSteps := 0
  let mut tilesMax := 0
  for pct in ["600", "800"] do
    zoomChoose st pct
    pump 600
    for k in [0:12] do
      discard <| run [".c", "yview", "moveto", fmtFracFine ((k : Rat) / 12)]
      viewChanged st
      pump 400
      -- A slow runner (CI) may need longer than the 400 ms for the first tile of a step to
      -- land: wait for it in 100 ms slices, at most 10 s (the check still needs tiles shown).
      let mut waited := 0
      while waited < 100 do
        let s ← st.get
        if !(s.isTiled s.page) || s.hasTiles s.page then break
        pump 100
        waited := waited + 1
      let s ← st.get
      let rss ← rssNow
      deepSteps := deepSteps + 1
      rssPeak := max rssPeak rss
      if s.isTiled s.page && s.hasTiles s.page then tiledSteps := tiledSteps + 1
      tilesMax := max tilesMax s.tiles.size
      let px := s.photos.foldl (fun n (_, r) => match r with | .ok i => n + i.w * i.h | _ => n) 0
      let tpx := s.tiles.foldl (fun n t => match t.res with | .ok i => n + i.w * i.h | _ => n) 0
      log := log.push s!"zoom {pct} step {k}: page {s.page + 1} photos {s.photos.size} photo-px {px} tiles {s.tiles.size} tile-px {tpx} tile-jobs {s.tileJobs.size} photo-pool {s.photoPool.used} cache {s.cache.bytes} pool-used {s.pool.used} jobs {s.jobs.size} rss-kib {rss}"
  log := log.push s!"zoom-status: {← run [".status", "cget", "-text"]}"
  log := log.push s!"deep-tiled-steps: {tiledSteps}"
  log := log.push s!"deep-tiles-max: {tilesMax}"
  log := log.push s!"tiles-put: {(← st.get).tilesPut}"
  log := log.push s!"tile-renders: {(← st.get).tileRenders}"
  log := log.push s!"tiles-cancelled: {(← st.get).tilesCancelled}"
  zoomChoose st "auto"
  pump 500
  log := log.push s!"zoom-rss-peak-kib: {rssPeak}"
  -- Everything in flight finishes; then the pool must be empty.
  settle st
  thumbSettle st
  for j in (← st.get).textJobs ++ (← st.get).linkJobs do discard <| IO.wait j.task
  sweepSide st
  let t1 ← IO.monoNanosNow
  let s ← st.get
  let spawns ← match s.worker with
    | some ses => pure (← ses.state.get).spawns
    | none => pure 0
  let timeouts ← match s.worker with
    | some ses => pure (← ses.state.get).timeouts
    | none => pure 0
  let kills ← match s.worker with
    | some ses => pure (← ses.state.get).kills
    | none => pure 0
  let fields : List String := [s!"file: {path}", s!"pages: {s.pageCount}", s!"rounds: {rounds}",
    s!"elapsed-ms: {formatMs (t1 - t0)}", s!"pool-ceiling: {s.pool.ceiling}",
    s!"pool-peak: {s.poolPeak}", s!"pool-used-end: {s.pool.used}",
    s!"pool-held-end: {s.pool.held.length}", s!"waits: {s.budgetWaits}",
    s!"degraded: {s.budgetDegraded}", s!"refused: {s.budgetRefused}",
    s!"unreserved: {s.budgetUnreserved}", s!"search-stops: {s.searchStops}",
    s!"renders: {s.renders}", s!"worker-renders: {s.workerRenders}",
    s!"worker-texts: {s.workerTexts}", s!"thumbs-rendered: {s.thRendered}",
    s!"spawns: {spawns}", s!"timeouts: {timeouts}", s!"kills: {kills}",
    s!"worker: {s.worker.isSome}", s!"photo-ceiling: {s.photoPool.ceiling}",
    s!"photo-peak: {s.photoPeak}", s!"photo-used-end: {s.photoPool.used}",
    s!"photo-evicted: {s.photoEvicted}", s!"photo-refused: {s.photoRefused}",
    s!"photo-mismatch: {← photoMismatch st}", s!"deep-zoom-steps: {deepSteps}", "done"]
  IO.FS.writeFile ((dir : System.FilePath) / "interleave.txt")
    ("\n".intercalate (log.toList ++ fields) ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the attachments panel (`SAFEPDF_VIEWER_SMOKE_MODE=attach`, task 9.r10), on
the generated `att.pdf` (`/PageMode /UseAttachments`, an outline, two files in the
`/EmbeddedFiles` tree, one external file specification, a file attachment annotation on page
2) with `outline.pdf` and `noatt.pdf` beside it. Writes `attach.txt`: the panel as opened
(sidebar, panel, switcher buttons, toggle), the rows before any decoding (name and size
column) and two tooltips (one probed, `attProbe`); Save attachment as… of every row to
`save-N.bin` in `DIR` (the dialog answered by `::safepdf::autoPath`; the dialog's proposed
name); the refused targets (the opened PDF, a read-only file, a read-only folder, a folder);
the switcher buttons; the sidebar toggle; a click on the annotation's icon (sidebar closed on
the outline panel before) selects its row; the other two files (no attachments button). -/
def smokeAttach (st : IO.Ref State) (dir : String) : IO Unit := do
  let base := dirOf ((← st.get).path.getD "")
  let mut out : Array String := #[]
  let panelRow (name : String) : IO String := do
    discard <| run ["update"]
    let s ← st.get
    return s!"{name}: shown={s.outlineShown} panel={s.panel.info.key} \
      outlineBtn={← run ["winfo", "ismapped", ".ol.sw.outline"]} \
      attBtn={← run ["winfo", "ismapped", ".ol.sw.attachments"]} \
      list={← run ["winfo", "ismapped", ".ol.at"]} \
      toggle={← run ["winfo", "ismapped", ".bar.sidebar"]} atts={s.attList.size}"
  let status : IO String := run [".status", "cget", "-text"]
  let rowsNow : IO String := do
    let items := (← run [".ol.at", "children", ""]).splitOn " " |>.filter (!·.isEmpty)
    let mut rows : Array String := #[]
    for i in items do
      rows := rows.push s!"{← run [".ol.at", "item", i, "-text"]}|{← run [".ol.at", "set", i, "size"]}"
    return ";".intercalate rows.toList
  out := out.push (← panelRow "start")
  out := out.push s!"rows: {← rowsNow}"
  let tip (i : Nat) : IO String := do
    return (← run ["set", s!"::safepdf::attTip(a{i})"]).replace "\n" " / "
  out := out.push s!"tip0: {← tip 0}"
  out := out.push s!"tip1: {← tip 1}"
  -- The tooltip's probe decodes data.bin (its size is not in the file).
  discard <| run ["::safepdf::emit", "attProbe", "0"]
  out := out.push s!"probed: {← rowsNow} tip0={← tip 0}"
  -- Save attachment as… for every row.
  let n := (← st.get).attList.size
  for k in [0:n] do
    discard <| run ["set", "::safepdf::lastDialog", ""]
    discard <| run ["set", "::safepdf::autoPath", s!"{dir}/save-{k}.bin"]
    discard <| run ["::safepdf::emit", "attSave", toString k]
    let dlg ← run ["lindex", ← run ["set", "::safepdf::lastDialog"], "1"]
    out := out.push s!"save-{k}: proposed={dlg} status={← status}"
  -- Refused targets: the opened PDF, a read-only file, a read-only folder, a folder.
  let some pdf := (← st.get).path | return
  IO.FS.writeFile s!"{dir}/ro.bin" "read-only\n"
  discard <| Run.Tk.cmd ["file", "attributes", s!"{dir}/ro.bin", "-permissions", "0444"]
  IO.FS.createDirAll s!"{dir}/rodir"
  discard <| Run.Tk.cmd ["file", "attributes", s!"{dir}/rodir", "-permissions", "0555"]
  for (nm, target) in [("pdf", pdf), ("ro", s!"{dir}/ro.bin"), ("rodir", s!"{dir}/rodir/x.bin"),
      ("folder", dir)] do
    discard <| run ["set", "::safepdf::autoPath", target]
    discard <| run ["::safepdf::emit", "attSave", "0"]
    out := out.push s!"refused-{nm}: {← status}"
  discard <| Run.Tk.cmd ["file", "attributes", s!"{dir}/rodir", "-permissions", "0755"]
  discard <| run ["set", "::safepdf::autoPath", ""]
  -- The selection's status line and the context menu's entry.
  discard <| run [".ol.at", "selection", "set", "a1"]
  discard <| run ["update"]
  out := out.push s!"select-a1: {← status}"
  out := out.push s!"menu: {← run [".attmenu", "entrycget", "0", "-label"]}"
  -- The switcher and the toggle.
  discard <| run ["::safepdf::btnInvoke", ".ol.sw.outline"]
  out := out.push (← panelRow "switch-outline")
  discard <| run ["::safepdf::btnInvoke", ".ol.sw.attachments"]
  out := out.push (← panelRow "switch-attachments")
  discard <| run ["::safepdf::btnInvoke", ".bar.sidebar"]
  out := out.push (← panelRow "toggle-off")
  discard <| run ["::safepdf::btnInvoke", ".bar.sidebar"]
  out := out.push (← panelRow "toggle-on")
  -- The annotation's icon on page 2: with the sidebar closed on the outline panel, a click on
  -- it opens the attachments panel and selects its row.
  showPanel st .outline
  showSidebar st none
  let s ← st.get
  if let some ic := s.attIcons.head? then
    goTo st ic.page
    settle st
    let s ← st.get
    if let some sl := slotOf s ic.page then
      let (x0, y0, x1, y1) := sl.rect (Box.ofRect ic.rect)
      let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
        View.parseDecimal (← run [".c", "canvasy", "0"])) | return
      let wx := toString ((x0 + x1) / 2 - vx).floor
      let wy := toString ((y0 + y1) / 2 - vy).floor
      sendEvent ".c" "<ButtonPress-1>" ["-x", wx, "-y", wy]
      sendEvent ".c" "<ButtonRelease-1>" ["-x", wx, "-y", wy]
      discard <| run ["update"]
      out := out.push s!"{← panelRow "icon"} sel={← run [".ol.at", "selection"]} \
        entry={ic.entry} status={← status}"
  -- A file with an outline and no attachments; a file with neither.
  for f in ["outline", "noatt"] do
    openPath st s!"{base}/{f}.pdf"
    settle st
    out := out.push (← panelRow f)
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "attach.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the layers panel (`SAFEPDF_VIEWER_SMOKE_MODE=layers`, task 9.r11b), on the
generated `oc.pdf` (`/PageMode /UseOC`; one page whose squares and words belong to the groups
Base (ON), Extra (OFF), Notes (ON), the radio pair English (ON) / French (OFF) under the
heading "Languages", Locked (locked, ON, nested under Notes), Orphan (ON, not in `/Order`: under
"Additional Layers", collapsed at first) and an OCMD AllOn(Base, Extra)) with `oc-nomode.pdf`, `oc-noorder.pdf` and `plain.pdf` beside it.
Writes `layers.txt`: the panel as opened and its rows (as Tk shows them); the page's pixels
at each square and the search hits of each word; a thumbnail pixel before and after; toggling
Extra (its square, the OCMD square and its word appear); French (English goes off); the locked
group (no change); Additional Layers opened and Orphan toggled off and on; collapsing the
heading; a note saved into the file (Ctrl+S, Overwrite) and
the reopen after the save (state kept); opening the file again (defaults); the other files.
The smoke script runs it on a copy of `oc.pdf` (`saved.pdf`), so the original stays. -/
def smokeLayers (st : IO.Ref State) (dir : String) : IO Unit := do
  let base := dirOf ((← st.get).path.getD "")
  let mut out : Array String := #[]
  let status : IO String := run [".status", "cget", "-text"]
  let panelRow (name : String) : IO String := do
    discard <| run ["update"]
    let s ← st.get
    return s!"{name}: shown={s.outlineShown} panel={s.panel.info.key} \
      layersBtn={decide ((← run ["winfo", "manager", ".ol.sw.layers"]) == "pack")} \
      list={← run ["winfo", "ismapped", ".ol.ly"]} rows={s.lyRows.length} \
      title={← run [".ol.h", "cget", "-text"]}"
  let tagText (tag : String) : IO String := do
    match (← run [".ol.ly", "tag", "ranges", tag]).splitOn " " with
    | [a, b] => run [".ol.ly", "get", a, b]
    | _ => pure "?"
  -- The rows as Tk shows them: depth, label, kind, checkbox value, disabled, mapped.
  let rowsNow : IO String := do
    discard <| run ["update"]
    let s ← st.get
    let mut parts : Array String := #[]
    let mut i := 0
    for r in s.lyRows do
      let w := s!".ol.ly.c{i}"
      if r.group.isSome then
        let v ← run ["set", s!"::safepdf::ly({i})"]
        parts := parts.push s!"{r.depth}:{← tagText s!"g{i}"}:{v}\
          {if (← run [w, "instate", "disabled"]) == "1" then ":locked" else ""}\
          {if (← run ["winfo", "ismapped", w]) == "1" then "" else ":hidden"}"
      else
        parts := parts.push s!"{r.depth}:[{← tagText s!"h{i}"}]"
      i := i + 1
    return ";".intercalate parts.toList
  let rowOf (label : String) : IO Nat := do
    return ((← st.get).lyRows.findIdx? (·.label == label)).getD 9999
  let invoke (label : String) : IO Unit := do
    discard <| run [s!".ol.ly.c{← rowOf label}", "invoke"]
    settle st
  -- Square centres (page points) and the pixel colour there.
  let squares : List (String × Pt) := [("base", ⟨100, 650⟩), ("extra", ⟨250, 650⟩),
    ("ocmd", ⟨400, 650⟩), ("en", ⟨100, 450⟩), ("fr", ⟨250, 450⟩), ("locked", ⟨400, 450⟩),
    ("orphan", ⟨100, 250⟩)]
  let pixels : IO String := do
    discard <| run ["update"]
    let mut parts : Array String := #[]
    for (n, q) in squares do parts := parts.push s!"{n}=({← photoPixel st 0 q})"
    return " ".intercalate parts.toList
  let hits : IO String := do
    match ← pageIndex st 0 with
    | .ok ix =>
      let mut parts : Array String := #[]
      for w in ["alpha", "bravo", "english", "french", "always"] do
        parts := parts.push s!"{w}={(ix.hits (Select.normQuery w)).size}"
      return " ".intercalate parts.toList
    | .error e => return s!"error {e}"
  -- The thumbnail of page 1 at the Extra square (thumbnail pixels: page point × zoom).
  let thumbPx : IO String := do
    discard <| run ["::safepdf::btnInvoke", ".ol.sw.thumbnails"]
    thumbSettle st
    let s ← st.get
    let some doc := s.doc | return "-"
    let z := thumbZoom s doc 0
    let x := ((250 : Rat) * z).floor
    let y := (((792 : Rat) - 650) * z).floor
    let px ← try run [thumbPhoto 0, "get", toString x, toString y] catch _ => pure "<none>"
    discard <| run ["::safepdf::btnInvoke", ".ol.sw.layers"]
    return s!"have={s.thHave.contains 0} px=({px})"
  settle st
  out := out.push s!"{← panelRow "start"} status={← status}"
  out := out.push s!"rows: {← rowsNow}"
  out := out.push s!"px-start: {← pixels}"
  out := out.push s!"text-start: {← hits}"
  out := out.push s!"thumb-start: {← thumbPx}"
  out := out.push (← panelRow "back")
  -- Extra on: its square and word, and the OCMD square (AllOn Base, Extra).
  invoke "Extra"
  out := out.push s!"extra-on: {← rowsNow}"
  out := out.push s!"px-extra: {← pixels}"
  out := out.push s!"text-extra: {← hits}"
  -- The radio pair: French on turns English off.
  invoke "French"
  out := out.push s!"french-on: {← rowsNow}"
  out := out.push s!"px-french: {← pixels}"
  out := out.push s!"text-french: {← hits}"
  -- The locked group: its disabled checkbox does nothing, nor does the event itself.
  invoke "Locked"
  discard <| run ["::safepdf::emit", "layer", toString (← rowOf "Locked")]
  settle st
  out := out.push s!"locked: {← rowsNow} status={← status}"
  out := out.push s!"px-locked: {← pixels}"
  -- Additional Layers (the groups not in /Order) starts collapsed; opened, Orphan toggles.
  let aRow := ((← st.get).lyRows.findIdx? (·.italic)).getD 9999
  discard <| run ["::safepdf::emit", "lyToggle", toString aRow]
  out := out.push s!"additional-open: {← rowsNow}"
  invoke "Orphan"
  out := out.push s!"orphan-off: {← rowsNow}"
  out := out.push s!"px-orphan: {← pixels}"
  invoke "Orphan"
  out := out.push s!"px-orphan-on: {← pixels}"
  -- Collapsing the heading hides its checkboxes; opening shows them again.
  let hRow := ((← st.get).lyRows.findIdx? (·.group.isNone)).getD 9999
  discard <| run ["::safepdf::emit", "lyToggle", toString hRow]
  out := out.push s!"collapsed: {← rowsNow}"
  discard <| run ["::safepdf::emit", "lyToggle", toString hRow]
  out := out.push s!"expanded: {← rowsNow}"
  out := out.push s!"thumb-after: {← thumbPx}"
  -- A note saved into the file: the reopen after the save keeps the layers' state.
  smokeNoteAt st 500 100 "layers"
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  settle st
  out := out.push s!"{← panelRow "saved"} dirty={(← st.get).marks.dirty} status={← status}"
  out := out.push s!"saved-rows: {← rowsNow}"
  out := out.push s!"px-saved: {← pixels}"
  -- Opened again: the document's default state.
  openPath st ((← st.get).path.getD "")
  settle st
  out := out.push (← panelRow "reopened")
  out := out.push s!"reopened-rows: {← rowsNow}"
  out := out.push s!"px-reopened: {← pixels}"
  out := out.push s!"text-reopened: {← hits}"
  for f in ["oc-nomode", "oc-noorder", "plain"] do
    openPath st s!"{base}/{f}.pdf"
    settle st
    out := out.push s!"{← panelRow f} status={← status}"
    out := out.push s!"{f}-rows: {← rowsNow}"
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "layers.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of delete and undo/redo on marks (`SAFEPDF_VIEWER_SMOKE_MODE=undo`, task 10.7)
on a copy of the text PDF of `smokeText` (substitute fonts off: the page is white where the
words are). `world` is highlighted (Edit → Highlight selection), selected by a click and
removed with Backspace (white again); Ctrl+Z brings it back (tinted pixels), Ctrl+Shift+Z
removes it again; two more Ctrl+Z go back to before the highlight (clean, Undo disabled), a
Ctrl+Shift+Z redoes it. A note at a blank point gets the text `first`, then `second`; Ctrl+Z
gives back `first`, then the empty new note, then no note; Ctrl+Shift+Z twice gives `first`
again. Ctrl+S (answered Overwrite) saves the highlight and the note and reopens the file (the
history is cleared). The saved highlight is selected and deleted with Delete (dirty, white);
Ctrl+Z restores it (clean again, the saved mark shown from the file: tinted, Save disabled);
it is recoloured green and Ctrl+S writes that: the reopened file holds both marks, the
highlight green with its id. With the highlight selected, Backspace and Delete typed into the
find entry and into the note's popup edit their text (marks, selection and page unchanged).
Each click takes `world`'s position from the current view and carries its own `-time` (task
10.14: untimed clicks were double clicks on Aqua; the word they selected anchored the note to
the highlight's quads, making it the comment that Delete removes with the highlight). Results
in `undo.txt`. -/
def smokeUndo (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let boxOf (q : String) : Option Box := do
    let (a, b) ← (ix.hits (Select.normQuery q))[0]?
    (Select.rangeBoxes ix.cells a b).head?
  let some world := boxOf "world" | throw (IO.userError "word not found")
  -- Tinted (coloured) pixels among 7 × 3 points inside a box: 0 without a highlight.
  let tinted (b : Box) : IO Nat := do
    let mut n := 0
    for i in [1:8] do
      for j in [1:4] do
        let q : Pt := ⟨b.llx + (b.urx - b.llx) * i / 8, b.lly + (b.ury - b.lly) * j / 4⟩
        let cs := ((← k.px q).splitOn " ").filterMap String.toNat?
        if cs.length == 3 && (cs.foldl max 0) - (cs.foldl min 255) > 40 then n := n + 1
    return n
  let shade : IO String := return if (← tinted world) > 0 then "tinted" else "white"
  let count : IO Nat := return (← st.get).marks.marks.size
  let undoKey : IO Unit := sendEvent ".c" "<Control-Key-z>"
  let redoKey : IO Unit := sendEvent ".c" "<Control-Key-Z>"
  let states : IO String := return s!"{← k.menuState .undo} {← k.menuState .redo}"
  let path := (← st.get).path.getD ""
  -- Task 10.14: `world`'s window position is taken from the current view before each click
  -- (Save reopens the file, which can scroll), scrolled into the window first when it is
  -- outside; every click carries an explicit `-time` 2 s after the previous one (Tk Aqua counts
  -- generated clicks without `-time` as double clicks, which select the word under them).
  let wposNow : IO (String × String) := do
    settle st
    let s ← st.get
    let some bx := shownBox s | throw (IO.userError "world not shown")
    let (x0, y0, x1, y1) := canvasRect s bx world
    let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
      View.parseDecimal (← run [".c", "canvasy", "0"])) | throw (IO.userError "no view")
    if y0 < vy || vy + (s.canvasH : Rat) < y1 then
      discard <| run [".c", "yview", "moveto",
        fmtFrac (((y0 + y1) / 2 - (s.canvasH : Rat) / 2) / (s.regionH : Rat))]
    if x0 < vx || vx + (s.canvasW : Rat) < x1 then
      discard <| run [".c", "xview", "moveto",
        fmtFrac (((x0 + x1) / 2 - (s.canvasW : Rat) / 2) / (s.regionW : Rat))]
    settle st
    let some p ← boxWindowPos st world | throw (IO.userError "world not shown")
    return p
  let clock ← IO.mkRef ((← IO.monoMsNow) % 1000000000)
  -- `n` press/release pairs 1 ms apart (2: a double click), 2 s after the last click.
  let clicks (n : Nat) : IO Unit := do
    let pos ← wposNow
    clock.modify (· + 2000)
    for i in [0:n] do
      let t := toString ((← clock.get) + i)
      sendEvent ".c" "<ButtonPress-1>" ["-x", pos.1, "-y", pos.2, "-time", t]
      sendEvent ".c" "<ButtonRelease-1>" ["-x", pos.1, "-y", pos.2, "-time", t]
    discard <| run ["update", "idletasks"]
  -- The click's selection: (a mark selected, a text selection).
  let selState : IO String := do
    let s ← st.get
    return s!"{s.markSel.isSome} {s.sel.isSome}"
  out := out.push s!"start: {← count} {← shade} {← states}"
  -- 1. Highlight `world`, select it, Backspace removes it.
  clicks 2
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  syncMenus st
  out := out.push s!"highlighted: {← count} {← shade} {(← st.get).marks.dirty} {← states}"
  clicks 1
  let hid := (← st.get).markSel
  out := out.push s!"select-click: {← selState}"
  sendKey "BackSpace"
  syncMenus st
  out := out.push s!"backspace: {hid.isSome} {← count} {← shade} {← states}"
  -- 2. Undo brings it back, redo removes it again.
  undoKey
  syncMenus st
  out := out.push s!"undo-delete: {← count} {← shade} {((← st.get).marks.marks.toList.map (·.id)) == hid.toList} {← states}"
  redoKey
  syncMenus st
  out := out.push s!"redo-delete: {← count} {← shade} {← states}"
  -- 3. Back to before the highlight: clean, nothing more to undo; redo highlights again.
  undoKey
  undoKey
  syncMenus st
  out := out.push s!"undo-all: {← count} {← shade} {(← st.get).marks.dirty} {← k.star} {← states}"
  undoKey
  out := out.push s!"undo-empty: {← count} {← k.status}"
  redoKey
  syncMenus st
  out := out.push s!"redo-highlight: {← count} {← shade} {← states}"
  -- 4. A note: `first`, then `second`; undo steps back through its texts and its creation.
  smokeNoteAt st 300 400 "first"
  discard <| run ["destroy", ".note"]
  let noteText : IO String := do
    let s ← st.get
    return ((s.marks.marks.toList.find? (·.isNote)).map (·.text)).getD "<none>"
  let nid := ((← st.get).marks.marks.toList.find? (·.isNote)).map (·.id)
  out := out.push s!"note: {nid.isSome} {← noteText} {← states}"
  -- Anchored at its point, not to a (stale) word selection: that would make it the
  -- highlight's comment, which Delete on the highlight removes with it (9.5g).
  let anchorKind (m : Marks.Mark) : String := if m.quads.isEmpty then "point" else "quads"
  out := out.push s!"note-anchor: {((← st.get).marks.marks.toList.find? (·.isNote)).map anchorKind}"
  if let some n := nid then noteSave st (toString n) "second"
  out := out.push s!"note-edited: {← noteText}"
  undoKey
  out := out.push s!"note-undo1: {← noteText}"
  undoKey
  out := out.push s!"note-undo2: [{← noteText}]"
  undoKey
  out := out.push s!"note-undo3: {← noteText} {← count}"
  redoKey
  redoKey
  syncMenus st
  out := out.push s!"note-redo: {← noteText} {← count} {← states}"
  -- 5. Save (Overwrite): the history starts again with the reopened file.
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  syncMenus st
  let s1 ← st.get
  out := out.push s!"saved: {s1.path == some path} {s1.marks.marks.size} {s1.marks.dirty} {← k.star} {← shade} {← states}"
  -- 6. The saved highlight: Delete, undo (clean again, drawn from the file).
  clicks 1
  out := out.push s!"saved-select: {← selState}"
  let sid := (← st.get).markSel
  let savedSel := sid.any (← st.get).marks.isSaved
  sendKey "Delete"
  syncMenus st
  out := out.push s!"saved-delete: {savedSel} {← count} {(← st.get).marks.dirty} {← k.star} {← shade} {← k.menuState .save}"
  undoKey
  syncMenus st
  let s2 ← st.get
  out := out.push s!"saved-undo: {← count} {s2.marks.dirty} {← k.star} {← shade} {← k.menuState .save} {(sid.bind s2.marks.find?).isSome} {!s2.previewing}"
  -- 7. Recoloured green and saved: the file holds both marks, the highlight green.
  clicks 1
  discard <| run [".menubar.edit.hl", "invoke", Marks.Color.green.label]
  sendEvent ".c" "<Control-Key-s>"
  syncMenus st
  let s3 ← st.get
  out := out.push s!"resaved: {s3.marks.marks.size} {s3.marks.dirty} {((sid.bind s3.marks.find?).map (·.color.name))} {← k.px ⟨(world.llx + world.urx) / 2, (world.lly + world.ury) / 2⟩} {← states}"
  out := out.push s!"file-marks: {← fileMarks path}"
  -- 8. With the highlight selected, Backspace and Delete typed into the find bar's entry and
  -- into a note popup's text edit the text there; the marks and the page stay.
  clicks 1
  let pg0 := (← st.get).page
  sendEvent ".c" "<Control-Key-f>"
  discard <| run ["update"]
  discard <| run [".find.e", "delete", "0", "end"]
  discard <| run [".find.e", "insert", "end", "abcd"]
  discard <| run [".find.e", "icursor", "2"]
  sendEvent ".find.e" "<Key-BackSpace>"
  sendEvent ".find.e" "<Key-Delete>"
  out := out.push s!"find-keys: {← run [".find.e", "get"]} {← count} {← selState} {(← st.get).page == pg0}"
  sendEvent ".find.e" "<Key-Escape>"
  if let some n := (← st.get).marks.marks.toList.find? (·.isNote) then
    openNote st n.id
    -- Task 16.4: the text is read-only in view mode; Edit makes it editable.
    discard <| run [".note.b.edit", "invoke"]
    discard <| run ["update"]
    discard <| run [".note.t", "mark", "set", "insert", "1.2"]
    sendEvent ".note.t" "<Key-BackSpace>"
    sendEvent ".note.t" "<Key-Delete>"
    out := out.push s!"note-keys: {← run [".note.t", "get", "1.0", "end-1c"]} {← count} {(← st.get).page == pg0}"
    discard <| run ["destroy", ".note"]
  -- 9. Right-click → Add note… (task 10.17, `addNote st (some pos)`): far from a word
  -- selection it is a point note; inside the selection it is a comment on it (quads).
  let noteKind : IO String := do
    let s ← st.get
    return ((s.markSel.bind s.marks.find?).map anchorKind).getD "<none>"
  clicks 2
  let selected := (← st.get).sel.isSome
  let pos ← wposNow
  let (some px0, some py0) := (pos.1.toInt?, pos.2.toInt?) | throw (IO.userError "bad position")
  addNote st (some (px0, py0 + 150))
  out := out.push s!"note-far: {selected} {← noteKind} {(← st.get).sel.isSome}"
  discard <| run ["destroy", ".note"]
  clicks 2
  let pos1 ← wposNow
  let (some px1, some py1) := (pos1.1.toInt?, pos1.2.toInt?) | throw (IO.userError "bad position")
  addNote st (some (px1, py1))
  out := out.push s!"note-inside: {← noteKind} {(← st.get).sel.isSome}"
  discard <| run ["destroy", ".note"]
  IO.FS.writeFile (file "undo.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The tint photos that exist (`::safepdf::tint`, task 10.10). -/
def tintImages : IO Nat := do
  let l ← run ["lsearch", "-all", "-inline", ← run ["image", "names"], "::safepdf::tint_*"]
  return (l.splitOn " ").filter (!·.isEmpty) |>.length

/-- Milliseconds (two decimals) of `k` runs of `act`, averaged. -/
def timeMs (k : Nat) (act : IO Unit) : IO String := do
  let t0 ← IO.monoNanosNow
  for _ in [0:k] do act
  let t1 ← IO.monoNanosNow
  let us := (t1 - t0) / (1000 * max 1 k)
  let frac := (us % 1000) / 10
  return s!"{us / 1000}.{if frac < 10 then "0" else ""}{frac}"

/-- Smoke steps of the highlight fills (`SAFEPDF_VIEWER_SMOKE_MODE=tint`, task 10.10) on a page
whose first line is `Hello safe world` over a black marker under `safe` (as 1d) and whose
other lines repeat `safe` (hundreds of search hits; non-embedded Helvetica unpainted). Writes
`tint.txt`: the item kind of the selection (Ctrl+A) and of the hits (search `safe`), item and
tint photo counts, and probes — at a canvas point, the items there bottom to top as
`tag=kind`, image items with their pixel `(R G B A)` — over the marker (ink) and over white
paper, for the selection, the current hit and another hit; drawing times of the overlays
(average of 5 `drawOverlay` + `update idletasks`) as tint photos and as stippled rectangles,
and the cost of filling one page-sized photo (option (b), a full overlay image, for
comparison). Background mode cannot capture the composited window, so the smoke test
composites the probed page and fill pixels itself. -/
def smokeTint (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  settle st
  discard <| run ["update"]
  out := out.push s!"aqua: {!(← st.get).stipple}"
  out := out.push s!"tk: {← run ["package", "provide", "Tk"]} rgba-put={← run ["set", "::safepdf::tintRgba"]} get-alpha={← run ["set", "::safepdf::getAlpha"]}"
  let .ok ix ← pageIndex st (← st.get).page | do
    IO.FS.writeFile (file "tint.txt") "error: no text index\n"
    discard <| run ["destroy", "."]
  let hits := ix.hits (Select.normQuery "safe")
  let boxOf (k : Nat) : Option Box := do
    let (a, b) ← hits[k]?
    (Select.rangeBoxes ix.cells a b).head?
  let (some safe, some other, some hello) := (boxOf 0, boxOf 1, (ix.cells[0]?).map (·.box)) | do
    IO.FS.writeFile (file "tint.txt") "error: words not found\n"
    discard <| run ["destroy", "."]
  let centre (b : Box) : Pt := ⟨(b.llx + b.urx) / 2, (b.lly + b.ury) / 2⟩
  -- Inside the black marker (y 700–712.6) under `safe`.
  let inkPt : Pt := ⟨(safe.llx + safe.urx) / 2, 706⟩
  let probe (p : Pt) : IO String := do
    let s ← st.get
    let some bx := shownBox s | return "<no page>"
    let (cx, cy, _, _) := canvasRect s bx ⟨p.x, p.y, p.x, p.y⟩
    let (x, y) := (cx.floor, cy.floor)
    let ids := ((← run [".c", "find", "overlapping", toString x, toString y, toString x,
      toString y]).splitOn " ").filter (!·.isEmpty)
    let mut parts : Array String := #[]
    for id in ids do
      let tag := ((← run [".c", "gettags", id]).splitOn " ").headD ""
      let kind ← run [".c", "type", id]
      if kind == "image" then
        let img ← run [".c", "itemcget", id, "-image"]
        let px ← match ((← run [".c", "coords", id]).splitOn " ").filterMap View.parseDecimal with
          | [ix0, iy0] =>
            try run ["::safepdf::pixel", img, toString (x - ix0.floor), toString (y - iy0.floor)]
            catch _ => pure "outside"
          | _ => pure "?"
        parts := parts.push s!"{tag}={kind}({px})"
      else parts := parts.push s!"{tag}={kind}"
    return ";".intercalate parts.toList
  let kindOf (tag : String) : IO String := do
    match ((← run [".c", "find", "withtag", tag]).splitOn " ").head? with
    | some id => if id.isEmpty then pure "none" else run [".c", "type", id]
    | none => pure "none"
  let redraw : IO Unit := do drawOverlay st; discard <| run ["update", "idletasks"]
  -- 1. Select the page.
  sendEvent ".c" "<Control-Key-a>"
  discard <| run ["update"]
  out := out.push s!"sel: kind={← kindOf "sel"} items={← tagCount "sel"} photos={← tintImages}"
  out := out.push s!"sel-ink: {← probe inkPt}"
  out := out.push s!"sel-paper: {← probe (centre hello)}"
  out := out.push s!"ms-sel: {← timeMs 5 redraw}"
  -- 1b. Selection bands (task 10.18): the `sel` items' bounding boxes in drawing order, each
  -- full line's extent (rounded as `drawOverlay`), then a selection from the middle of line 3
  -- to the middle of line 5 (runs 2–4 after the heading) with the canvas x of its start and
  -- end glyphs and a probe in the paper between lines 3 and 4.
  let px (v : Rat) : String := toString (v + 1 / 2).floor
  let bandsNow : IO String := do
    let ids := ((← run [".c", "find", "withtag", "sel"]).splitOn " ").filter (!·.isEmpty)
    let mut bs : Array String := #[]
    for id in ids do bs := bs.push (",".intercalate ((← run [".c", "bbox", id]).splitOn " "))
    return ";".intercalate bs.toList
  let runs := (Select.lineRuns ix.cells 0 (ix.cells.size - 1)).toArray
  let s1 ← st.get
  if let some sl := slotOf s1 s1.page then
    let lineX := runs.toList.map fun (_, _, b) =>
      let (x0, _, x1, _) := sl.rect b
      s!"{px x0},{px x1}"
    out := out.push s!"sel-bands: {← bandsNow}"
    out := out.push s!"sel-lines: {";".intercalate lineX}"
    if let (some (_, i2, b2), some (_, _, b3), some (_, i4, _)) := (runs[2]?, runs[3]?, runs[4]?) then
      let (a, b) := (i2 + 22, i4 + 22)
      st.modify ({ · with sel := some (s1.page, a, b) })
      redraw
      let cx (i : Nat) (hi : Bool) : String := match ix.cells[i]? with
        | some c => let (x0, _, x1, _) := sl.rect c.box; px (if hi then x1 else x0)
        | none => "?"
      out := out.push s!"sel3-bands: {← bandsNow}"
      out := out.push s!"sel3-ends: {cx a false},{cx b true}"
      -- In the paper gap above line 3, a quarter of the way down from line 2's glyph boxes.
      out := out.push s!"sel3-gap: {← probe ⟨(b3.llx + b3.urx) / 2, b3.ury + (b2.lly - b3.ury) / 4⟩}"
      out := out.push s!"sel3-text: {(Select.rangeText ix.cells a b).length}"
  -- 2. Search `safe`: the first hit (current, orange) lies over the marker.
  st.modify ({ · with sel := none })
  sendEvent ".c" "<Control-Key-f>"
  discard <| run ["update", "idletasks"]
  discard <| run ["set", "::safepdf::query", "safe"]
  sendEvent ".find.e" "<Key-Return>"
  discard <| run ["update"]
  -- Task 13.68: wait by condition (at most 5 s times `SAFEPDF_TIME_SCALE`) until the search
  -- status shows and no render, poll, deferred resize (the find bar's `<Configure>`, 100 ms
  -- later) or redraw of the page is pending, three checks 10 ms apart in a row; a redraw that
  -- lands meanwhile (late under load) must keep the search result in the status line.
  let scale ← smokeTimeScale
  let mut calm := 0
  for _ in [0:500 * scale] do
    discard <| run ["update"]
    let s ← st.get
    let shown := ((← run [".status", "cget", "-text"]).splitOn "hit ").length > 1
    let resizing := (← Run.Tk.eval "expr {![catch {after info $::safepdf::resizeId}]}") == "1"
    calm := if shown && !resizing && s.jobs.isEmpty && !s.renderQueued && !s.pollQueued
      then calm + 1 else 0
    if calm ≥ 3 then break
    IO.sleep 10
  out := out.push s!"hit-settled: {decide (calm ≥ 3)} canvas={(← st.get).canvasW}x{(← st.get).canvasH}"
  out := out.push s!"hit: kind={← kindOf "hit"} items={← tagCount "hit"} photos={← tintImages} status={← run [".status", "cget", "-text"]}"
  out := out.push s!"hit-ink: {← probe inkPt}"
  out := out.push s!"hit-paper: {← probe (centre other)}"
  out := out.push s!"ms-hits: {← timeMs 5 redraw}"
  -- 3. Everything at once, then the same as stippled rectangles (the X11 drawing).
  sendEvent ".c" "<Control-Key-a>"
  discard <| run ["update"]
  out := out.push s!"ms-all: {← timeMs 5 redraw} items={(← tagCount "sel") + (← tagCount "hit")}"
  let stip := (← st.get).stipple
  st.modify ({ · with stipple := !stip })
  out := out.push s!"ms-all-other: {← timeMs 5 redraw} stipple={!stip}"
  st.modify ({ · with stipple := stip })
  redraw
  -- 4. One page-sized overlay photo filled with a translucent colour (option (b)'s floor).
  let pg := photoOf (← st.get).page
  let (w, h) := (← run ["image", "width", pg], ← run ["image", "height", pg])
  let fill : IO Unit := do
    discard <| run ["image", "create", "photo", "::safepdf::tintProbe", "-width", w, "-height", h]
    discard <| run ["::safepdf::tintFill", "::safepdf::tintProbe", Tint.sel.rgb, Tint.sel.alphaHex, w, h]
    discard <| run ["image", "delete", "::safepdf::tintProbe"]
  out := out.push s!"ms-fullpage-photo: {← timeMs 5 fill} size={w}x{h}"
  -- 5. Closing the search and dropping the selection leaves no fill and no photo.
  sendEvent ".find.e" "<Key-Escape>"
  st.modify ({ · with sel := none })
  redraw
  out := out.push s!"closed: items={(← tagCount "sel") + (← tagCount "hit")} photos={← tintImages}"
  out := out.push "done"
  IO.FS.writeFile (file "tint.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The smoke test of task 12.5 (`SAFEPDF_VIEWER_SMOKE_MODE=honest`, honest UI for hidden
content). The viewer opens `ocr.pdf` (a visible line and a `Tr 3` line); `full.pdf`
(`/PageMode /FullScreen`) and `prefs.pdf` (`/HideToolbar`) lie next to it. Writes `honest.txt`:
* `copy`: select all + copy: the status (it counts the invisible characters) and whether the
  clipboard holds the invisible text;
* `full` / `full-escape`, `prefs` / `prefs-escape`, `plain`: whether the identity line `.ident`
  is packed, its text, and the status (the full-screen note stays, task 10.13);
* `save1`: a highlight saved into `ocr.pdf` (no deleted mark: no notice); `save2`: that saved
  highlight deleted and saved again: the revision-retention notice. -/
def smokeHonest (st : IO.Ref State) (dir : String) : IO Unit := do
  let base := dirOf ((← st.get).path.getD "")
  let mut out : Array String := #[]
  let status : IO String := run [".status", "cget", "-text"]
  let ident : IO String := do
    discard <| run ["update"]
    return s!"ident={← run ["winfo", "manager", ".ident"]} full={(← st.get).fullScreen} \
      text={← run [".ident", "cget", "-text"]}"
  settle st
  -- 1. Copy with invisible text.
  selectAll st
  copySel st
  let clip ← try run ["clipboard", "get"] catch _ => pure "<empty>"
  out := out.push s!"copy: hidden-in-clipboard={decide ((clip.splitOn "hidden words").length > 1)} \
    status={← status}"
  out := out.push s!"plain: {← ident}"
  -- 2. The identity line in document full screen and with hidden chrome.
  let ocr := (← st.get).path.getD ""
  for f in ["full", "prefs"] do
    openPath st s!"{base}/{f}.pdf"
    settle st
    out := out.push s!"{f}: {← ident} status={← status}"
    if f == "full" && (← isAqua) then
      discard <| run ["after", "1000"]
      discard <| run ["update"]
    discard <| escapeWindow st
    settle st
    out := out.push s!"{f}-escape: {← ident}"
  -- 3. Delete a saved mark, save: the revision-retention notice.
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  openPath st ocr
  settle st
  selectAll st
  highlight st none
  discard <| save st  -- `autoAnswer` overwrite answers the first-overwrite question
  out := out.push s!"save1: marks={(← st.get).marks.marks.size} saved={(← st.get).marks.saved.length} \
    status={← status}"
  match (← st.get).marks.marks[0]? with
  | some m =>
    st.modify fun s => { s with marks := s.marks.remove m.id }
    marksChanged st
  | none => pure ()
  out := out.push s!"deleted: dirty={(← st.get).marks.dirty} \
    deletedSaved={(← st.get).marks.deletedSaved.length}"
  discard <| save st  -- `autoAnswer` overwrite answers the first-overwrite question
  out := out.push s!"save2: marks={(← st.get).marks.marks.size} status={← status}"
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "honest.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

end SafePdf.Shell.App.Viewer.Smoke
