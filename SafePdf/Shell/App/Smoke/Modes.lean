import SafePdf.Shell.App.Smoke.Save

/-!
# Viewer smoke drivers: the view-mode, scroll, wheel-flow, async, worker, review (9.r4), open-settings, keys, save-dialog and lockdown steps (task 17.4a)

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

/-- Window position of the centre of a page-space box on page `p` (any laid-out page, task 9.3). -/
def boxWindowPosOn (st : IO.Ref State) (p : Nat) (b : Box) : IO (Option (String × String)) := do
  let s ← st.get
  let some sl := slotOf s p | return none
  let (x0, y0, x1, y1) := sl.rect b
  let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
    View.parseDecimal (← run [".c", "canvasy", "0"])) | return none
  return some (toString ((x0 + x1) / 2 - vx).floor, toString ((y0 + y1) / 2 - vy).floor)

/-- The pixel ("R G B") of page `p`'s photo at page point `q`. -/
def photoPixel (st : IO.Ref State) (p : Nat) (q : Pt) : IO String := do
  let s ← st.get
  let some sl := slotOf s p | return "<not laid out>"
  if !s.hasPhoto p then return "<no photo>"
  let d := toScreen sl.vp.zoom sl.vp.rot sl.vp.box q
  try run [photoOf p, "get", toString d.x.floor, toString d.y.floor]
  catch _ => pure "<outside>"

/-- Smoke steps of the view modes (`SAFEPDF_VIEWER_SMOKE_MODE=modes`, task 9.3), on a
three-page text PDF (substitute fonts off, so the pages are white) whose pages say `Alpha`,
`Bravo` and `zebra`. Every mode is chosen through its View menu entry. Continuous: three page
frames, the wheel scrolls through the document and the page field follows 1, 2, 3 without page
turns, Home goes back; Next page; a double click on `Bravo` (page 2) + `h` highlights it (photo
pixels yellow); a search for `zebra` from page 1 goes to page 3 and scrolls the hit into the
view. Continuous facing (odd): pages 1 and 2 side by side, the highlight still drawn. Facing
(page scrolling, odd spreads): two frames, Next moves 1 → 3, Previous back, Next disabled in the
last spread, a wheel notch at fit page turns to the next spread. Even spreads: page 1 alone,
Next → 2|3. Back to single page. Writes `modes.txt`. -/
def smokeModes (st : IO.Ref State) (dir : String) : IO Unit := do
  let mut out : Array String := #[]
  discard <| run ["update"]
  let invoke (c : Menu.Cmd) : IO Unit := do
    let path := ((Menu.locate c).map (·.1)).getD ".menubar.view"
    discard <| run [path, "invoke", c.label]
    discard <| run ["update", "idletasks"]
  let field : IO String := run ["set", "::safepdf::pageText"]
  let page : IO Nat := return (← st.get).page + 1
  let slotsStr : IO String := do
    return ",".intercalate ((← st.get).slots.toList.map fun sl => toString (sl.place.page + 1))
  let frames : IO Nat := tagCount "pageframe"
  let yv : IO String := run [".c", "yview"]
  let .ok ix2 ← pageIndex st 1 | throw (IO.userError "no text on page 2")
  let some (ba, bb) := (ix2.hits (Select.normQuery "Bravo"))[0]? | throw (IO.userError "no Bravo")
  let some bravo := (Select.rangeBoxes ix2.cells ba bb).head? | throw (IO.userError "no box")
  let bravoC : Pt := ⟨(bravo.llx + bravo.urx) / 2, (bravo.lly + bravo.ury) / 2⟩
  out := out.push s!"frames-single: {← frames}"
  -- 1. Continuous (Vertical Scrolling).
  invoke .scrollVertical
  settle st
  out := out.push s!"scroll-var: {← run ["set", Menu.scrollVar]}"
  out := out.push s!"frames-continuous: {← frames}"
  out := out.push s!"slots-continuous: {← slotsStr}"
  let s ← st.get
  out := out.push s!"region-vs-canvas: {s.regionH} {s.canvasH}"
  -- The wheel scrolls the whole document; the page field follows the page under the centre.
  let mut seen : Array String := #[← field]
  let mut maxPhotos := (← st.get).photos.size
  let mut notches := 0
  let mut lastTop : Rat := -1
  let mut monotone := true
  for _ in [0:400] do
    if let some (a, b) := viewFracs (← yv) then
      if b ≥ 1 then break
      if a < lastTop then monotone := false
      lastTop := a
    sendEvent ".c" "<MouseWheel>" ["-delta", "-120", "-x", "200", "-y", "200"]
    notches := notches + 1
    settle st
    let f ← field
    if seen.back? != some f then seen := seen.push f
    maxPhotos := max maxPhotos (← st.get).photos.size
  out := out.push s!"wheel-pages-seen: {",".intercalate seen.toList}"
  out := out.push s!"wheel-notches: {notches}"
  out := out.push s!"wheel-monotone: {monotone}"
  out := out.push s!"wheel-end: {← yv}"
  out := out.push s!"page-at-end: {← page}"
  out := out.push s!"max-photos: {maxPhotos}"
  sendKey "Home"
  settle st
  out := out.push s!"page-after-home: {← page} {← field}"
  out := out.push s!"y-after-home: {← yv}"
  -- 2. Next page; a highlight on page 2 (double click on `Bravo`, then `h`).
  invoke .nextPage
  settle st
  out := out.push s!"page-after-next: {← page} {← field}"
  -- Zooming in keeps the page point at the window centre there (C2 anchoring on its slot).
  let cx : Int := ((← st.get).canvasW / 2 : Nat)
  let cy : Int := ((← st.get).canvasH / 2 : Nat)
  let before ← pagePointAt st cx cy
  sendKey "plus"
  settle st
  let after ← pagePointAt st cx cy
  out := out.push s!"zoom-anchor: {match before, after with
    | some (p0, q0), some (p1, q1) =>
      decide (p0 == p1 ∧ (q0.x - q1.x) * (q0.x - q1.x) + (q0.y - q1.y) * (q0.y - q1.y) ≤ 4)
    | _, _ => false} {← page}"
  let some bpos ← boxWindowPosOn st 1 bravo | throw (IO.userError "page 2 not laid out")
  for _ in [0:2] do
    sendEvent ".c" "<ButtonPress-1>" ["-x", bpos.1, "-y", bpos.2]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", bpos.1, "-y", bpos.2]
  out := out.push s!"sel-page: {((← st.get).sel.map (·.1 + 1)).getD 0}"
  sendKey "h"
  settle st
  out := out.push s!"marks: {(← st.get).marks.marks.toList.map (·.page + 1)}"
  out := out.push s!"hl-continuous: {← photoPixel st 1 bravoC}"
  -- 3. Search from page 1: the hit on page 3 is scrolled into view.
  sendKey "Home"
  settle st
  sendEvent ".c" "<Control-Key-f>"
  discard <| run ["update", "idletasks"]
  discard <| run ["set", "::safepdf::query", "zebra"]
  sendEvent ".find.e" "<Key-Return>"
  settle st
  out := out.push s!"find-status: {← run [".status", "cget", "-text"]}"
  out := out.push s!"page-after-find: {← page} {← field}"
  let hitBox := ((← run [".c", "bbox", "hit"]).splitOn " ").filterMap String.toInt?
  let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
  let ch : Rat := (← st.get).canvasH
  out := out.push s!"hit-in-view: {match hitBox with
    | [_, y0, _, y1] => decide (vy ≤ (y0 : Rat) ∧ (y1 : Rat) ≤ vy + ch)
    | _ => false}"
  sendEvent ".find.e" "<Key-Escape>"
  -- 4. Continuous facing (odd spreads): pages 1 and 2 side by side.
  invoke .spreadOdd
  settle st
  out := out.push s!"spread-var: {← run ["set", Menu.spreadVar]}"
  let s ← st.get
  let ys := s.slots.toList.map fun sl => sl.place.y
  let xs := s.slots.toList.map fun sl => sl.place.x
  out := out.push s!"cfacing-rows: {match ys, xs with
    | [y0, y1, y2], [x0, x1, _] => decide (y0 == y1 ∧ x0 < x1 ∧ y2 > y0)
    | _, _ => false}"
  invoke .firstPage
  settle st
  out := out.push s!"hl-cfacing: {← photoPixel st 1 bravoC}"
  -- 5. Facing: page scrolling, odd spreads.
  invoke .scrollPage
  settle st
  out := out.push s!"facing-frames: {← frames} {← slotsStr} {← page}"
  out := out.push s!"hl-facing: {← photoPixel st 1 bravoC}"
  invoke .nextPage
  out := out.push s!"facing-next: {← page} {← field} {← slotsStr}"
  out := out.push s!"facing-next-state: {← run [".menubar.go", "entrycget", Menu.Cmd.nextPage.label, "-state"]}"
  invoke .nextPage
  out := out.push s!"facing-next-at-end: {← page}"
  invoke .prevPage
  out := out.push s!"facing-prev: {← page} {← slotsStr}"
  -- A wheel notch at fit page turns to the next spread.
  sendKey "f"
  sendEvent ".c" "<MouseWheel>" ["-delta", "-120", "-x", "200", "-y", "200"]
  out := out.push s!"facing-wheel: {← page} {← slotsStr}"
  sendEvent ".c" "<MouseWheel>" ["-delta", "120", "-x", "200", "-y", "200"]
  out := out.push s!"facing-wheel-up: {← page} {← slotsStr}"
  -- 6. Even spreads: page 1 alone, then 2|3.
  invoke .spreadEven
  out := out.push s!"even-first: {← page} {← slotsStr}"
  invoke .nextPage
  out := out.push s!"even-next: {← page} {← slotsStr}"
  out := out.push s!"even-next-state: {← run [".menubar.go", "entrycget", Menu.Cmd.nextPage.label, "-state"]}"
  out := out.push s!"hl-even: {← photoPixel st 1 bravoC}"
  -- 7. Back to the single page.
  invoke .spreadNone
  out := out.push s!"single-again: {← page} {← slotsStr} {← frames}"
  out := out.push s!"status: {← run [".status", "cget", "-text"]}"
  IO.FS.writeFile ((dir : System.FilePath) / "modes.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Scrolls the document from top to bottom with generated wheel notches in the view mode set
by `SAFEPDF_VIEWER_VIEW` (task 9.3; in the vertical modes the wheel scrolls the document, in
the page modes it turns the pages), rendering every page that comes into view before the next
notch (`SAFEPDF_VIEWER_SMOKE_MODE=scroll`; a benchmark, not part of the smoke test). Writes
`scroll.txt`: wall time, notches, pages rendered and the time spent rendering, the most photos
alive at once, the cache. -/
def smokeScroll (st : IO.Ref State) (dir : String) : IO Unit := do
  discard <| run ["update"]
  let t0 ← IO.monoNanosNow
  settle st
  let mut notches := 0
  let mut maxPhotos := (← st.get).photos.size
  for _ in [0:5000] do
    let s ← st.get
    if let some (_, b) := viewFracs (← run [".c", "yview"]) then
      if b ≥ 1 && s.page + 1 ≥ s.pageCount then break
    sendEvent ".c" "<MouseWheel>" ["-delta", "-120", "-x", "200", "-y", "200"]
    notches := notches + 1
    settle st
    maxPhotos := max maxPhotos (← st.get).photos.size
  let t1 ← IO.monoNanosNow
  let s ← st.get
  IO.FS.writeFile ((dir : System.FilePath) / "scroll.txt")
    s!"pages: {s.pageCount}\nnotches: {notches}\ntotal-ms: {formatMs (t1 - t0)}\n\
      renders: {s.renders}\nrender-ms: {formatMs s.renderNs}\n\
      max-photos: {maxPhotos}\ncache-entries: {s.cache.entries.size}\n\
      cache-mib: {s.cache.bytes / 1048576}\nlast-page: {s.page + 1}\n\
      canvas: {s.canvasW}x{s.canvasH}\nstatus: {← run [".status", "cget", "-text"]}\n"
  discard <| run ["destroy", "."]

/-- The current page and the view's top edge in scroll-region pixels (task 9.r1 traces). -/
def wheelPos (st : IO.Ref State) : IO (Nat × Nat) := do
  let s ← st.get
  let some (a, _) := viewFracs (← run [".c", "yview"]) | return (s.page, 0)
  return (s.page, (a * (s.regionH : Rat) + 1 / 2).floor.toNat)

/-- The `-delta` of a generated `<TouchpadScroll>` event with pixel deltas `dx`, `dy` (Tk 9
packs them as `dx << 16 | dy & 0xffff`; `tk::PreciseScrollDeltas` unpacks them). -/
def touchpadDelta (dx dy : Int) : Int :=
  dx * 65536 + (if dy < 0 then dy + 65536 else dy)

/-- Appends the line `l` to the file `f` (created if missing) and flushes it, so that a run
killed by the smoke script's timeout keeps what it wrote (task 10.c2). -/
def appendLine (f : System.FilePath) (l : String) : IO Unit := do
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn l
  h.flush

/-- Prints `l` on stdout and flushes it (smoke progress lines that the smoke script shows even
when it kills the run, task 10.c2). -/
def progressLine (l : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStrLn l
  o.flush

/-- One burst of wheel events for `smokeWheelFlow` (task 9.r1): from the top of page 1 in
the current view mode, sends `ev i` for `i = 0, 1, …` 8 ms apart with no pause (a trackpad
gesture or a fast wheel; between events only Tk's event loop runs, as for a user, no settling
of renders) until the current spread reaches the spread of page `target + 1`, or `maxEv`
events. Task 10.c2: the burst also stops after `stallCap` consecutive events that move nothing
(an event type the platform drops) or once it has run `budgetMs` (a slow display), and says
why (`stopped=`). Appends `label event ms page top` lines to `trace` and returns a summary
line: `reached`, `events`, the longest run of events that moved nothing (`max-stall`), moves
backwards (`back`), the largest move between two events on one page or, in the vertical
modes, in the document (`max-step`, pixels), and the largest top of a page just turned to in
the page modes (`turn-top`). -/
def flowBurst (st : IO.Ref State) (trace : IO.Ref (Array String)) (label : String)
    (ev : Nat → IO Unit) (target maxEv : Nat) (stallCap : Nat := 300)
    (budgetMs : Nat := 8000) : IO String := do
  sendKey "Home"
  settle st
  let s0 ← st.get
  let sp := s0.spread
  let goal := View.spreadOf sp (min target (s0.pageCount - 1))
  let vertical := s0.scroll == .vertical
  let t0 ← IO.monoMsNow
  let (p, y) ← wheelPos st
  let mut p0 := p
  let mut y0 := y
  let mut stall := 0
  let mut maxStall := 0
  let mut back := 0
  let mut maxStep := 0
  let mut turnTop := 0
  let mut events := 0
  let mut stopped := "none"
  for i in [0:maxEv] do
    if View.spreadOf sp (← st.get).page ≥ goal then break
    if stall ≥ stallCap then
      stopped := "stall"
      break
    if (← IO.monoMsNow) - t0 > budgetMs then
      stopped := "time"
      break
    ev i
    events := i + 1
    discard <| run ["update"]
    IO.sleep 8
    let (p1, y1) ← wheelPos st
    trace.modify (·.push s!"{label} {i} {(← IO.monoMsNow) - t0} {p1 + 1} {y1}")
    if p1 == p0 && y1 == y0 then
      stall := stall + 1
      maxStall := max maxStall stall
    else stall := 0
    if vertical then
      if y1 < y0 then back := back + 1
      maxStep := max maxStep (y1 - y0)
    else if p1 < p0 || (p1 == p0 && y1 < y0) then back := back + 1
    else if p1 == p0 then maxStep := max maxStep (y1 - y0)
    else turnTop := max turnTop y1
    p0 := p1
    y0 := y1
  let s ← st.get
  return s!"flow-{label}: reached={decide (View.spreadOf sp s.page ≥ goal)} page={s.page + 1} \
    events={events} max-stall={maxStall} back={back} max-step={maxStep} turn-top={turnTop} \
    view={s.canvasH} ms={(← IO.monoMsNow) - t0} stopped={stopped}"

/-- Wheel flow across page boundaries (`SAFEPDF_VIEWER_SMOKE_MODE=wheelflow`, task 9.r1): first
the view mode a freshly opened file is in (`default:`, the state and the View menu's radio
variables); then, in each of the four view modes at Page Width and in the single-page mode at
Page Fit, a trackpad-like burst of small `<TouchpadScroll>` deltas (12 px down, with ±1 px
of sideways jitter, as Tk 9 on macOS delivers them), a burst of third-notch `<MouseWheel>`
deltas (high-resolution wheels) and (task 10.c2) a burst of `<Button-5>` presses (the X11
wheel of Tk 8.6, one notch each) from page 1 to page 5 (`flowBurst`). Task 10.c2: every line
of `wheelflow.txt` and each burst's part of the per-event trace `wheelflow-trace.txt` are
written as soon as they are known, progress goes to stdout (`wheelflow-progress:`), and past
`totalMs` the run stops with an `error:` line instead of running into the smoke script's
timeout. -/
def smokeWheelFlow (st : IO.Ref State) (dir : String) (totalMs : Nat := 140000) : IO Unit := do
  let file := (dir : System.FilePath) / "wheelflow.txt"
  let traceFile := (dir : System.FilePath) / "wheelflow-trace.txt"
  IO.FS.writeFile file ""
  IO.FS.writeFile traceFile ""
  let tStart ← IO.monoMsNow
  let out (l : String) : IO Unit := appendLine file l
  let progress (l : String) : IO Unit := do
    progressLine s!"wheelflow-progress: {(← IO.monoMsNow) - tStart} ms {l}"
  progress "start"
  discard <| run ["update"]
  settle st
  let s0 ← st.get
  out s!"pages: {s0.pageCount}"
  out s!"default: scroll={s0.scroll.key} spread={s0.spread.key} \
    radio={← run ["set", Menu.scrollVar]} {← run ["set", Menu.spreadVar]} \
    continuous={← run ["set", "::safepdf::continuous"]}"
  let trace ← IO.mkRef (#[] : Array String)
  let tk ← run ["package", "provide", "Tk"]
  -- `<TouchpadScroll>` exists from Tk 8.7 on; on Tk 8.6 (Ubuntu's tk-dev) `bind` does not fail
  -- through `run`, so probing the binding reported a touchpad there (CI 50d5dd9) — test the
  -- version instead.
  let touchpad := (← run ["package", "vsatisfies", tk, "8.7-"]) == "1"
  let ws ← run ["tk", "windowingsystem"]
  out s!"tk: {tk} touchpad={touchpad} ws={ws}"
  progress s!"tk {tk} touchpad={touchpad} ws={ws}"
  let pad (i : Nat) : IO Unit :=
    sendEvent ".c" "<TouchpadScroll>"
      ["-delta", toString (touchpadDelta ([0, 1, 0, -1].getD (i % 4) 0) (-12)), "-x", "300", "-y", "300"]
  let fine (_ : Nat) : IO Unit :=
    sendEvent ".c" "<MouseWheel>" ["-delta", "-40", "-x", "300", "-y", "300"]
  let button (_ : Nat) : IO Unit := do
    sendEvent ".c" "<Button-5>" ["-x", "300", "-y", "300"]
    sendEvent ".c" "<ButtonRelease-5>" ["-x", "300", "-y", "300"]
  let cases : List (String × String × String × Toolbar.ZoomChoice) :=
    [("single", "page", "none", .pageWidth), ("continuous", "vertical", "none", .pageWidth),
     ("facing", "page", "odd", .pageWidth), ("continuous-facing", "vertical", "odd", .pageWidth),
     ("single-fit", "page", "none", .pageFit)]
  let burst (name : String) (ev : Nat → IO Unit) : IO Unit := do
    if (← IO.monoMsNow) - tStart > totalMs then
      throw <| IO.userError s!"time budget of {totalMs} ms used up before flow-{name}"
    progress s!"flow-{name} begins"
    trace.set #[]
    let l ← flowBurst st trace name ev 4 3000
    out l
    for t in (← trace.get) do appendLine traceFile t
    progress l
  for (label, sc, sp, z) in cases do
    progress s!"mode {label}"
    setViewMode st "scroll" sc
    setViewMode st "spread" sp
    setMode st z none
    settle st
    -- Task 10.c1: Tk 8.6 has no `<TouchpadScroll>` (generated ones are dropped, and the
    -- burst would run its 3000 events without moving).
    if touchpad then burst s!"{label}-pad" pad
    else out s!"flow-{label}-pad: skipped (Tk {tk} has no <TouchpadScroll>)"
    burst s!"{label}-fine" fine
    burst s!"{label}-button" button
  progress "done"
  discard <| run ["destroy", "."]

/-- Smoke steps of non-blocking rendering (`SAFEPDF_VIEWER_SMOKE_MODE=async`, task 8.8; the
viewer starts with `syncWaitMs := some 0`, so no event waits for a render) on a two-page PDF
whose page 1 takes the renderer seconds (`scripts/viewer-smoke-pdf.py --slow`). Step 0 (page 1
still rendering at the opening zoom Z0): records the placeholder, starts a Tcl timer that
counts its runs every 20 ms, and zooms in (`+`, zoom Z1): the event must return at once with
two renders running. Step 1 (400 ms later): the timer ran meanwhile, page 1 still has no photo,
both renders still run; `End` goes to the light page 2 at once. Step 2: page 2 shown and the
page field says 2 while page 1 still renders; `Home` goes back to page 1 (its Z1 render keeps
running). Later steps wait until no render runs, then record the dropped stale result (Z0),
page 1's photo size against its slot (Z1) and the status line, write `async.txt` and close. -/
def smokeAsync (st : IO.Ref State) (dir : String) : IO Unit := do
  let file : System.FilePath := (dir : System.FilePath) / "async.txt"
  let append (l : String) : IO Unit := do
    let old ← try IO.FS.readFile file catch _ => pure ""
    IO.FS.writeFile file (old ++ l ++ "\n")
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let next (ms : Nat) : IO Unit := discard <| run ["after", toString ms, "::safepdf::emit smoke"]
  let timed (act : IO Unit) : IO Nat := do
    let t0 ← IO.monoNanosNow
    act
    return ((← IO.monoNanosNow) - t0) / 1000000
  let running (p : Nat) (s : State) : Nat := (s.jobs.filter (·.key.page == p)).size
  match s.smokeStep with
  | 0 =>
    append s!"start: page {s.page + 1} photo {s.hasPhoto 0} jobs {s.jobs.size} placeholders {← tagCount "w0"}"
    append s!"status0: {← run [".status", "cget", "-text"]}"
    discard <| run ["set", "::safepdf::smkTicks", "0"]
    discard <| run ["proc", "::safepdf::smkTick", "",
      "incr ::safepdf::smkTicks; after 20 ::safepdf::smkTick"]
    discard <| run ["::safepdf::smkTick"]
    let ms ← timed (sendKey "plus")
    let s ← st.get
    append s!"zoom-event-ms: {ms}"
    append s!"after-zoom: jobs {running 0 s} photo {s.hasPhoto 0} placeholders {← tagCount "w0"}"
    next 400
  | 1 =>
    append s!"ticks: {← run ["set", "::safepdf::smkTicks"]}"
    append s!"during: jobs {running 0 s} photo {s.hasPhoto 0} placeholders {← tagCount "w0"}"
    let ms ← timed (sendKey "End")
    append s!"end-event-ms: {ms}"
    next 400
  | 2 =>
    append s!"page2: page {s.page + 1} field {← run ["set", "::safepdf::pageText"]} photo {s.hasPhoto 1} slow-jobs {running 0 s}"
    let ms ← timed (sendKey "Home")
    let s ← st.get
    append s!"home-event-ms: {ms}"
    append s!"home: page {s.page + 1} photo {s.hasPhoto 0} placeholders {← tagCount "w0"}"
    next 300
  | k =>
    if !s.jobs.isEmpty && k < 200 then next 300; return
    let sz ← match s.photos.find? (·.1 == 0), slotOf s 0 with
      | some (_, .ok img), some sl =>
        pure s!"{img.w}x{img.h} slot {sl.place.w}x{sl.place.h}"
      | _, _ => pure "none"
    append s!"final: page {s.page + 1} jobs {s.jobs.size} stale {s.staleDropped} renders {s.renders}"
    append s!"final-photo: {sz}"
    append s!"render-ms: {formatMs (s.renderNs / max 1 s.renders)} avg"
    append s!"status: {← run [".status", "cget", "-text"]}"
    append s!"ticks-end: {← run ["set", "::safepdf::smkTicks"]}"
    append "done"
    discard <| run ["destroy", "."]

/-- Median of a non-empty list of numbers (0 for none). -/
def median (xs : List Nat) : Nat :=
  let ys := xs.mergeSort
  ys.getD (ys.length / 2) 0

/-- Times the render of page `p` at its current zoom and rotation three times in this process
(`SmokeLocal.render`) and three times through the document worker (request to answer, the image
sent over the pipe and decoded), and returns the medians (task 12.2c's measurement; blocks the
event loop: smoke mode only). -/
def measureRender (st : IO.Ref State) (p : Nat) : IO String := do
  let some doc ← SmokeLocal.doc st | return "no document"
  let some opened := (← st.get).doc | return "no document"
  let s ← st.get
  let some sl := slotOf s p | return "no slot"
  let key := keyOf s sl
  let mut here : List Nat := []
  for _ in [0:3] do
    let t0 ← IO.monoNanosNow
    let r ← SmokeLocal.render doc p key.zoom key.rot s.subst s.oc
    let ok := match r with | .ok _ => true | .error _ => false
    let t1 ← IO.monoNanosNow
    if ok then here := (t1 - t0) :: here
  let some (ses, src) ← workerFor st opened | return "no worker"
  let mut viaWorker : List Nat := []
  for _ in [0:3] do
    let (_, t) ← ses.submit src (.render p key.zoom (Worker.rotationToNat key.rot) (← st.get).oc) 0
    if let .response (.image ..) ns ← IO.wait t then viaWorker := ns :: viaWorker
  return s!"page {p + 1} {sl.place.w}x{sl.place.h} px: in-process {formatMs (median here)} ms, \
    worker {formatMs (median viaWorker)} ms (medians of {here.length} and {viaWorker.length})"

/-- Smoke runs only (task 13.c5): `SAFEPDF_TIME_SCALE`, a whole number ≥ 1 (default 1;
`scripts/sanitize.sh` sets it for the slower sanitizer build), which multiplies the step
bounds of the worker smoke cases and the m9 wait for the imported highlight. -/
def smokeTimeScale : IO Nat := do
  return max 1 (((← IO.getEnv "SAFEPDF_TIME_SCALE").bind String.toNat?).getD 1)

/-- What page `p` shows: `image WxH`, `error: …` or `none`. -/
def photoKind (s : State) (p : Nat) : String :=
  match s.photos.find? (·.1 == p) with
  | some (_, .ok img) => s!"image {img.w}x{img.h}"
  | some (_, .error e) => s!"error: {e}"
  | none => "none"

/-- Smoke steps of the document worker (`SAFEPDF_VIEWER_SMOKE_MODE=worker`, task 12.2c; run
with `SAFEPDF_WORKER_DEADLINE_MS`, e.g. 4000, and a second file `next.pdf` in the output
directory). Step 0: the opened pages came from the worker; render times in this process and
through the worker (`measureRender`); then **no-block** (a): the next workers sleep 1.5 s
before each render (`Worker.TestHooks`, through a new document id, so a new worker), no event
waits for renders (`syncWaitMs := some 0`), a 10 ms Tcl heartbeat records its largest gap, and
`+` zooms. Phase a waits for that render: the gap, the photo. **Kill/restart** (b): workers
sleep ten minutes, `+` again; phase b waits until the render ends: after the deadline the page
shows the timeout and the status says so. (c) the stall is lifted, `+` again: the same document
in a fresh worker (spawned with the bytes again). (d) `next.pdf` opens and renders through a
new worker; its render times. Writes `worker.txt`. -/
def smokeWorker (st : IO.Ref State) (dir : String) : IO Unit := do
  let file : System.FilePath := (dir : System.FilePath) / "worker.txt"
  let append (l : String) : IO Unit := do
    let old ← try IO.FS.readFile file catch _ => pure ""
    IO.FS.writeFile file (old ++ l ++ "\n")
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let next (ms : Nat) : IO Unit := discard <| run ["after", toString ms, "::safepdf::emit smoke"]
  let finish : IO Unit := do
    append "done"
    discard <| run ["destroy", "."]
  let some ses := s.worker | do
    append "error: no worker session"
    finish
  let stats : IO String := do
    let w ← ses.state.get
    return s!"spawns {w.spawns} timeouts {w.timeouts} kills {w.kills}"
  let timed (act : IO Unit) : IO Nat := do
    let t0 ← IO.monoNanosNow
    act
    return ((← IO.monoNanosNow) - t0) / 1000000
  let nowMs : IO Nat := return (← IO.monoNanosNow) / 1000000
  let hbReset : IO Unit := do
    discard <| run ["set", "::safepdf::hbMax", "0"]
    discard <| Run.Tk.eval "set ::safepdf::hbLast [clock milliseconds]"
  let hbMax : IO String := run ["set", "::safepdf::hbMax"]
  let status : IO String := run [".status", "cget", "-text"]
  let phase ← Run.Tk.eval "expr {[info exists ::safepdf::wkPhase] ? $::safepdf::wkPhase : {}}"
  let setPhase (p : String) : IO Unit := discard <| run ["set", "::safepdf::wkPhase", p]
  let scale ← smokeTimeScale
  let waiting : Bool := (!s.jobs.isEmpty || s.opening.isSome) && s.smokeStep < 200 * scale
  match phase with
  | "" =>
    append s!"open: page {s.page + 1} {photoKind s s.page} worker-renders {s.workerRenders} \
      renders {s.renders} {← stats}"
    append s!"measure-a: {← measureRender st s.page}"
    -- Task 12.2d: the page's text index and links come from the worker and equal the ones
    -- read in this process.
    let t0 ← IO.monoNanosNow
    let ix ← pageIndex st s.page
    let ls ← linksOf st s.page
    let t1 ← IO.monoNanosNow
    let s1 ← st.get
    let loc ← SmokeLocal.doc st
    let (here, hereLinks) := match loc with
      | some d => SmokeLocal.textAndLinks d s.page s1.oc
      | none => (none, 0)
    let wtext := match ix with | .ok i => some (Select.fullText i.cells) | .error _ => none
    append s!"text: worker-texts {s1.workerTexts} worker-links {s1.workerLinks} \
      same-text {decide (wtext.isSome && wtext == here)} chars {(wtext.map (·.length)).getD 0} \
      links {ls.size} same-links {decide (ls.size == hereLinks)} \
      ms {(t1 - t0) / 1000000}"
    -- (a) no-block: a 10 ms heartbeat, renders that take 1.5 s longer, a zoom.
    discard <| Run.Tk.eval "proc ::safepdf::hb {} {
  set n [clock milliseconds]
  set d [expr {$n - $::safepdf::hbLast}]
  if {$d > $::safepdf::hbMax} { set ::safepdf::hbMax $d }
  set ::safepdf::hbLast $n
  incr ::safepdf::hbTicks
  after 10 ::safepdf::hb
}"
    discard <| run ["set", "::safepdf::hbTicks", "0"]
    hbReset
    discard <| run ["::safepdf::hb"]
    ses.setStall 1500
    st.modify fun s => { s with srcSerial := s.srcSerial + 1, syncWaitMs := some 0 }
    discard <| run ["set", "::safepdf::wkT0", toString (← nowMs)]
    let ms ← timed (sendKey "plus")
    append s!"a-event-ms: {ms}"
    setPhase "a"
    next 300
  | "a" =>
    if waiting then next 300; return
    let t0 := ((← run ["set", "::safepdf::wkT0"]).toNat?).getD 0
    append s!"noblock: {photoKind s s.page} elapsed-ms {(← nowMs) - t0} max-gap-ms {← hbMax} \
      ticks {← run ["set", "::safepdf::hbTicks"]} {← stats}"
    append s!"noblock-status: {← status}"
    -- (b) a render that never ends: killed after the deadline.
    ses.setStall 600000
    st.modify fun s => { s with srcSerial := s.srcSerial + 1 }
    hbReset
    discard <| run ["set", "::safepdf::wkT0", toString (← nowMs)]
    let ms ← timed (sendKey "plus")
    append s!"b-event-ms: {ms}"
    setPhase "b"
    next 300
  | "b" =>
    if waiting then next 300; return
    let t0 := ((← run ["set", "::safepdf::wkT0"]).toNat?).getD 0
    append s!"stalled: {photoKind s s.page} elapsed-ms {(← nowMs) - t0} max-gap-ms {← hbMax} \
      deadline-ms {ses.cfg.deadlineMs} {← stats}"
    append s!"stalled-status: {← status}"
    -- (c) the same document again, in a fresh worker (no stall).
    ses.setStall 0
    let ms ← timed (sendKey "plus")
    append s!"c-event-ms: {ms}"
    setPhase "c"
    next 300
  | "c" =>
    if waiting then next 300; return
    append s!"respawn: {photoKind s s.page} {← stats}"
    -- (d) the next file.
    let path := ((dir : System.FilePath) / "next.pdf").toString
    let ms ← timed (openPath st path)
    append s!"d-open-ms: {ms}"
    setPhase "d"
    next 300
  | _ =>
    if waiting then next 300; return
    append s!"next: page {s.page + 1}/{s.pageCount} {photoKind s s.page} outline {s.outline.size} {← stats}"
    append s!"next-status: {← status}"
    append s!"measure-b: {← measureRender st s.page}"
    append s!"cancelled: {s.cancelledRenders} stale {s.staleDropped}"
    finish

/-- Smoke steps of the open through the document worker (`SAFEPDF_VIEWER_SMOKE_MODE=open`, task
13.14a; run with `SAFEPDF_WORKER_DEADLINE_MS`, e.g. 4000, and `stall.pdf`, `next.pdf`,
`wide.pdf`, `long.pdf` in the output directory). Every open here returns at once
(`openWaitMs := some 0`) while a 10 ms Tcl heartbeat records its largest gap: (stall) workers
that sleep ten minutes before `openDoc`/`docFacts` (`Worker.TestHooks`,
`SAFEPDF_WORKER_TEST_STALL_ON=openDoc,docFacts`): the open ends after
the deadline with `cannot open: the document took too long` and no document; (next) the next
file opens in a fresh worker, its outline arrives asynchronously; (wide, long) the
wide-dictionary and long-path adversarial files open. Results in `open.txt`. -/
def smokeOpen (st : IO.Ref State) (dir : String) : IO Unit := do
  let file : System.FilePath := (dir : System.FilePath) / "open.txt"
  let append (l : String) : IO Unit := do
    let old ← try IO.FS.readFile file catch _ => pure ""
    IO.FS.writeFile file (old ++ l ++ "\n")
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let next (ms : Nat) : IO Unit := discard <| run ["after", toString ms, "::safepdf::emit smoke"]
  let finish : IO Unit := do
    append "done"
    discard <| run ["destroy", "."]
  let some ses := s.worker | do
    append "error: no worker session"
    finish
  let stats : IO String := do
    let w ← ses.state.get
    return s!"spawns {w.spawns} timeouts {w.timeouts}"
  let nowMs : IO Nat := return (← IO.monoNanosNow) / 1000000
  let hbReset : IO Unit := do
    discard <| run ["set", "::safepdf::hbMax", "0"]
    discard <| Run.Tk.eval "set ::safepdf::hbLast [clock milliseconds]"
  let status : IO String := run [".status", "cget", "-text"]
  let phase ← Run.Tk.eval "expr {[info exists ::safepdf::opPhase] ? $::safepdf::opPhase : {}}"
  let setPhase (p : String) : IO Unit := discard <| run ["set", "::safepdf::opPhase", p]
  -- An open (or its outline, or its first renders) still running: look again later.
  let scale ← smokeTimeScale
  let busy : Bool := (s.opening.isSome || s.outlineTask.isSome || !s.jobs.isEmpty) &&
    s.smokeStep < 400 * scale
  -- Opens `name` from the output directory without waiting, the heartbeat reset.
  let startOpen (name : String) (p : String) : IO Unit := do
    hbReset
    discard <| run ["set", "::safepdf::opT0", toString (← nowMs)]
    let t0 ← nowMs
    openPath st ((dir : System.FilePath) / name).toString
    append s!"{p}-event-ms: {(← nowMs) - t0}"
    setPhase p
    next 100
  let report (p : String) : IO Unit := do
    let s ← st.get
    let t0 := ((← run ["set", "::safepdf::opT0"]).toNat?).getD 0
    append s!"{p}: doc {s.doc.isSome} pages {s.pageCount} {photoKind s s.page} \
      outline {s.outline.size} elapsed-ms {(← nowMs) - t0} \
      max-gap-ms {← run ["set", "::safepdf::hbMax"]} {← stats}"
    append s!"{p}-status: {← status}"
  match phase with
  | "" =>
    append s!"open: doc {s.doc.isSome} pages {s.pageCount} {photoKind s s.page} {← stats}"
    discard <| Run.Tk.eval "proc ::safepdf::hb {} {
  set n [clock milliseconds]
  set d [expr {$n - $::safepdf::hbLast}]
  if {$d > $::safepdf::hbMax} { set ::safepdf::hbMax $d }
  set ::safepdf::hbLast $n
  after 10 ::safepdf::hb
}"
    hbReset
    discard <| run ["::safepdf::hb"]
    st.modify ({ · with openWaitMs := some 0, syncWaitMs := some 0 })
    -- (stall) the open of a worker that never answers.
    ses.setStall 600000
    ses.setStallOn ["openDoc", "docFacts"]
    startOpen "stall.pdf" "stall"
  | "stall" =>
    if busy then next 100; return
    report "stall"
    -- (next) the next file, in a fresh worker; its outline arrives on its own.
    ses.setStall 0
    ses.setStallOn []
    startOpen "next.pdf" "next"
  | "next" =>
    if busy then next 100; return
    report "next"
    startOpen "wide.pdf" "wide"
  | "wide" =>
    if busy then next 100; return
    report "wide"
    startOpen "long.pdf" "long"
  | _ =>
    if busy then next 100; return
    report "long"
    finish

/-- Smoke step of the fallback switch (`SAFEPDF_VIEWER_SMOKE_MODE=fallback`, task 13.14a): the
opened document, whether a worker session exists and everything runs in this process, the
renders done here and by the worker, and the status line. Results in `fallback.txt`. -/
def smokeFallback (st : IO.Ref State) (dir : String) : IO Unit := do
  settle st
  let s ← st.get
  let status ← run [".status", "cget", "-text"]
  IO.FS.writeFile ((dir : System.FilePath) / "fallback.txt")
    s!"state: doc {s.doc.isSome} worker {s.worker.isSome} in-process {s.inProcess} \
      parsed {s.parsed.isSome} pages {s.pageCount} {photoKind s s.page} \
      worker-renders {s.workerRenders}\nstatus: {status}\ndone\n"
  discard <| run ["destroy", "."]

/-- Smoke steps of Save and the preview through the document worker
(`SAFEPDF_VIEWER_SMOKE_MODE=savewk`, task 13.14b; run with `SAFEPDF_WORKER_DEADLINE_MS`, e.g.
4000, on `doc.pdf` of the output directory, with `doc.orig.pdf` (its pristine copy),
`cap.pdf`/`cap.orig.pdf`, `a.pdf` and `b.pdf` next to it). A 10 ms Tcl heartbeat records its
largest gap while each step runs. (stall-build) a highlight on page 1, then Save (into the opened
file) with workers that sleep ten minutes before `saveBuild` (`Worker.TestHooks`,
`SAFEPDF_WORKER_TEST_STALL_ON=saveBuild`, a fresh document worker): after the deadline the status
says why, the file is byte-identical to `doc.orig.pdf`, no temporary file is left and the marks
are still unsaved; (stall-check) the same with `strictCheck` stalled (the fresh worker of the
check); (saved) without a stall the save succeeds and the file is reopened; (preview) the saved
highlight recoloured: the document worker's `preview`, rendered by the second session (its
spawns), while the page text still comes from the document's session (no new worker there), the
pixel colour under the highlight before and after; (refused) `cap.pdf` (a page over the
4,096-annotation cap) with a highlight: Save is refused with the message and the file is
untouched; (open-b) `a.pdf` opened by workers that sleep before `openDoc`/`docFacts`, then
`b.pdf` opened while A's open is stalled: B opens well before A's deadline. Results in
`savewk.txt`. -/
def smokeSaveWk (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (n : String) : String := ((dir : System.FilePath) / n).toString
  let out : System.FilePath := file "savewk.txt"
  let append (l : String) : IO Unit := do
    let old ← try IO.FS.readFile out catch _ => pure ""
    IO.FS.writeFile out (old ++ l ++ "\n")
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  let next (ms : Nat) : IO Unit := discard <| run ["after", toString ms, "::safepdf::emit smoke"]
  let finish : IO Unit := do
    append "done"
    discard <| run ["destroy", "."]
  let some ses := s.worker | do
    append "error: no worker session"
    finish
  let stats (w : Worker.ClientApp.Session) : IO String := do
    let x ← w.state.get
    return s!"spawns {x.spawns} timeouts {x.timeouts}"
  let spawnsOf (w : Option Worker.ClientApp.Session) : IO Nat := do
    match w with
    | some w => return (← w.state.get).spawns
    | none => return 0
  let nowMs : IO Nat := return (← IO.monoNanosNow) / 1000000
  let hbReset : IO Unit := do
    discard <| run ["set", "::safepdf::hbMax", "0"]
    discard <| Run.Tk.eval "set ::safepdf::hbLast [clock milliseconds]"
  let hbMax : IO String := run ["set", "::safepdf::hbMax"]
  let status : IO String := run [".status", "cget", "-text"]
  let same (a b : String) : IO Bool := do
    try return (← IO.FS.readBinFile (file a)).data == (← IO.FS.readBinFile (file b)).data
    catch _ => return false
  let tmps : IO Nat := do
    let es ← (dir : System.FilePath).readDir
    return (es.filter fun e => e.fileName.endsWith ".tmp" && (e.fileName.splitOn ".safepdf-").length == 2).size
  let phase ← Run.Tk.eval "expr {[info exists ::safepdf::swPhase] ? $::safepdf::swPhase : {}}"
  let setPhase (p : String) : IO Unit := discard <| run ["set", "::safepdf::swPhase", p]
  -- A highlight on page 1 near the CropBox's upper-left corner (no text needed).
  let addMark : IO (Option Nat) := do
    let s ← st.get
    let some o := s.doc | return none
    let some pg := o.pages[0]? | return none
    let b := pg.box
    let q : Box := ⟨b.llx + 72, b.ury - 120, b.llx + 252, b.ury - 96⟩
    let some (marks, id) := s.marks.addHighlight 0 .yellow [q] | return none
    st.modify ({ · with marks })
    marksChanged st
    repaint st
    return some id
  -- The pixel under the middle of mark `id`'s first quad (`R G B`).
  let pxOf (id : Nat) : IO String := do
    settle st
    let s ← st.get
    let some m := s.marks.find? id | return "<no mark>"
    let some q := m.quads.head? | return "<no quad>"
    (saveKit st).px ⟨(q.llx + q.urx) / 2, (q.lly + q.ury) / 2⟩
  -- Save into the opened file, timed, with the heartbeat. Since the Phase 17 merge the
  -- overwrite question is answered as a user would (`::safepdf::autoAnswer overwrite`: the
  -- confirmation mints the write grant, `Op.askChoice`), not skipped.
  let timedSave (tag name orig : String) : IO Unit := do
    hbReset
    discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
    let t0 ← nowMs
    let ok ← save st
    let el := (← nowMs) - t0
    discard <| run ["set", "::safepdf::autoAnswer", ""]
    append s!"{tag}: ok {ok} elapsed-ms {el} max-gap-ms {← hbMax} \
      same-file {← same name orig} tmp-files {← tmps} dirty {(← st.get).marks.dirty} {← stats ses}"
    append s!"{tag}-status: {← status}"
  let scale ← smokeTimeScale
  let busy : Bool := ((← st.get).opening.isSome || (← st.get).outlineTask.isSome) &&
    s.smokeStep < 400 * scale
  match phase with
  | "" =>
    append s!"open: doc {s.doc.isSome} pages {s.pageCount} {photoKind s s.page} {← stats ses}"
    discard <| Run.Tk.eval "proc ::safepdf::hb {} {
  set n [clock milliseconds]
  set d [expr {$n - $::safepdf::hbLast}]
  if {$d > $::safepdf::hbMax} { set ::safepdf::hbMax $d }
  set ::safepdf::hbLast $n
  after 10 ::safepdf::hb
}"
    hbReset
    discard <| run ["::safepdf::hb"]
    let some _ ← addMark | do append "error: no highlight added"; finish
    -- (stall-build) a document worker that never answers `saveBuild` (a fresh one: new id).
    ses.setStall 600000
    ses.setStallOn ["saveBuild"]
    st.modify fun s => { s with srcSerial := s.srcSerial + 1 }
    timedSave "stall-build" "doc.pdf" "doc.orig.pdf"
    -- (stall-check) the fresh worker of the strict check never answers.
    ses.setStall 600000
    ses.setStallOn ["strictCheck"]
    timedSave "stall-check" "doc.pdf" "doc.orig.pdf"
    -- (saved) no stall: the save goes through and the file is reopened.
    ses.setStall 0
    ses.setStallOn []
    st.modify fun s => { s with srcSerial := s.srcSerial + 1 }
    timedSave "saved" "doc.pdf" "doc.orig.pdf"
    setPhase "saved"
    next 300
  | "saved" =>
    if busy then next 100; return
    let s ← st.get
    append s!"reopened: doc {s.doc.isSome} marks {s.marks.marks.size} saved {s.marks.saved.length} \
      dirty {s.marks.dirty} {← stats ses}"
    -- (preview) the saved highlight recoloured.
    let some m := s.marks.marks[0]? | do append "error: no saved mark"; finish
    let before ← pxOf m.id
    let mainBefore ← spawnsOf s.worker
    st.modify fun s => { s with marks := s.marks.recolor m.id .blue }
    marksChanged st
    let changed ← updatePreview st
    let s2 ← st.get
    let isPre := match s2.preview, s2.doc with
      | some pb, some o => Save.isPrefix o.bytes pb && pb.size > o.bytes.size
      | _, _ => false
    let after ← pxOf m.id
    -- The page text still comes from the document's own session.
    let ix ← pageIndex st 0
    let s3 ← st.get
    append s!"preview: changed {changed} previewing {s3.preview.isSome} prefix {isPre} \
      preview-spawns {← spawnsOf s3.previewWorker} main-spawns {mainBefore} {← spawnsOf s3.worker} \
      text {match ix with | .ok _ => "ok" | .error e => e}"
    append s!"preview-px: before {before} after {after}"
    append s!"preview-status: {← status}"
    -- (refused) a page over the 4,096-annotation cap.
    openPath st (file "cap.pdf")
    setPhase "refused"
    next 300
  | "refused" =>
    if busy then next 100; return
    let s ← st.get
    append s!"cap: doc {s.doc.isSome} pages {s.pageCount} previewing {s.previewing}"
    -- Task 13.59: the add-time check counts the page's other annotations from the facts, so the
    -- viewer refuses the add that Save refuses below (`addMark` adds without the check).
    let probe := (s.marks.addHighlight 0 .yellow [⟨72, 600, 252, 624⟩]).bind fun (m, _) =>
      capCheck s m "highlight" 0
    append s!"cap-check: others {othersOn s 0} refused {probe.isSome} {probe.getD ""}"
    let some _ ← addMark | do append "error: no highlight on cap.pdf"; finish
    timedSave "refused" "cap.pdf" "cap.orig.pdf"
    -- (open-b) an open that stalls, then the next file.
    st.modify ({ · with openWaitMs := some 0 })
    ses.setStall 600000
    ses.setStallOn ["openDoc", "docFacts"]
    openPath st (file "a.pdf")
    setPhase "open-a"
    next 500
  | "open-a" =>
    let s ← st.get
    append s!"open-a: opening {s.opening.isSome} {← stats ses}"
    ses.setStall 0
    ses.setStallOn []
    discard <| run ["set", "::safepdf::swT0", toString (← nowMs)]
    openPath st (file "b.pdf")
    setPhase "open-b"
    next 20
  | _ =>
    if busy then next 20; return
    let s ← st.get
    let t0 := ((← run ["set", "::safepdf::swT0"]).toNat?).getD 0
    append s!"open-b: doc {s.doc.isSome} pages {s.pageCount} elapsed-ms {(← nowMs) - t0} \
      {← stats ses}"
    append s!"open-b-status: {← status}"
    finish

/-- Tcl probes of the outline-toggle check of `smokeR4` (task 9.r4): `r4sample WHY` appends
`{WHY canvas-width x y screen-x}` to `::safepdf::r4log`, where x and y are the canvas-window
position of the first page frame and screen-x its x on the screen (`none` without one); it runs at every `<Configure>` of the canvas (after
the viewer's own binding) and every 2 ms while `r4tick` runs. -/
def r4Probe : String := "
set ::safepdf::r4log {}
proc ::safepdf::r4sample {why} {
  set b [.c bbox pageframe]
  if {$b eq {}} { set x none; set y none; set sx none } else {
    set x [expr {round([lindex $b 0] - [.c canvasx 0])}]
    set y [expr {round([lindex $b 1] - [.c canvasy 0])}]
    set sx [expr {[winfo rootx .c] + $x}]
  }
  lappend ::safepdf::r4log [list $why [winfo width .c] $x $y $sx]
}
proc ::safepdf::r4tick {n} {
  ::safepdf::r4sample tick
  if {$n > 0} { after 2 [list ::safepdf::r4tick [expr {$n - 1}]] }
}
bind .c <Configure> {+::safepdf::r4sample conf}
proc ::safepdf::r4toggle {} {
  set ::safepdf::r4log {}
  ::safepdf::r4sample start
  ::safepdf::btnInvoke .bar.sidebar
  ::safepdf::r4tick 200
  set ::safepdf::r4done 0
  after 700 {set ::safepdf::r4done 1}
  vwait ::safepdf::r4done
  ::safepdf::r4sample end
  return $::safepdf::r4log
}
"

/-- Smoke steps of task 9.r4 (`SAFEPDF_VIEWER_SMOKE_MODE=r4`), on the text PDF (bubble) or the
outline PDF (sidebar), started in the default view. Writes `r4.txt`:
* the view-mode drop-down: the default (Vertical Scrolling), each of its four entries
  invoked (scroll and spread variables, the checked entry, the icon), the View menu's Even
  Spreads and the `»` menu's Page Scrolling followed by the drop-down, Two Pages keeping Even
  Spreads; `toolbar.png` / `viewmenu.png` (when `import` is installed);
* with text: a drag over `world` shows the float bubble with its two buttons
  (`bubble.png`); its Add comment adds one note anchored to the selection's quads, opens
  its popup and closes the bubble;
* with an outline: at Page Fit in Single Page and Vertical Scrolling, the outline closed and
  opened, each with the page frame's window position sampled at every canvas `<Configure>`
  and every 2 ms for 700 ms (`r4Probe`); the distinct x positions in order must be just the
  start and the end. -/
def smokeR4 (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  discard <| run ["update"]
  let shot (name : String) (win : String) : IO Unit := do
    discard <| run ["update"]
    try
      let wid ← if win == "root" then pure "root" else run ["winfo", "id", win]
      discard <| IO.Process.output { cmd := "import", args := #["-window", wid, "-depth", "8", file name] }
    catch _ => pure ()
  let vars : IO String := do
    return s!"{← run ["set", "::safepdf::viewSel"]} {← run ["set", Menu.scrollVar]} {← run ["set", Menu.spreadVar]} icon={← run ["set", "::safepdf::viewShown"]} items={(← run [".bar.vmode", "find", "withtag", "vicon"]).splitOn " " |>.length} on={← run ["set", "::safepdf::viewOn"]}"
  out := out.push s!"view0: {← vars}"
  out := out.push s!"view-entries: {← run [".viewmenu", "entrycget", "0", "-label"]}|{← run [".viewmenu", "entrycget", "1", "-label"]}|{← run [".viewmenu", "entrycget", "2", "-label"]}|{← run [".viewmenu", "entrycget", "3", "-label"]}"
  out := out.push s!"view-left: {← run ["pack", "slaves", ".bar.l"]}"
  out := out.push s!"view-tip: {← run ["set", "::safepdf::btn(tip,.bar.vmode)"]}"
  for c in Toolbar.ViewChoice.all.reverse ++ [.vertical] do
    discard <| run [".viewmenu", "invoke", c.label]
    discard <| run ["update"]
    let s ← st.get
    out := out.push s!"view-{c.key}: {← vars} state={s.scroll.key} {s.spread.key} slots={s.slots.size}"
  let invokeMenu (k : Menu.Cmd) : IO Unit := do
    if let some (m, i) := Menu.locate k then discard <| run [m, "invoke", toString i]
    discard <| run ["update"]
  invokeMenu .spreadEven
  out := out.push s!"menu-even: {← vars}"
  discard <| run [".viewmenu", "invoke", "Two Pages"]
  discard <| run ["update"]
  out := out.push s!"view-two-even: {← vars}"
  discard <| run [Toolbar.morePath, "invoke", "Vertical Scrolling"]
  discard <| run ["update"]
  out := out.push s!"more-vertical: {← vars}"
  invokeMenu .spreadNone
  out := out.push s!"menu-none: {← vars}"
  shot "toolbar.png" "."
  discard <| run [".viewmenu", "post", toString ((← run ["winfo", "rootx", ".bar.vmode"]).toNat?.getD 0),
    toString ((← run ["winfo", "rooty", ".bar.vmode"]).toNat?.getD 0 + 34)]
  shot "viewmenu.png" "root"
  discard <| run [".viewmenu", "unpost"]
  -- (a) The float bubble's Add comment.
  if let .ok ix ← pageIndex st 0 then
    if let some (wa, wb) := (ix.hits (Select.normQuery "world"))[0]? then
      if let (some p0, some p1) := (← cellWindowPos st ix wa, ← cellWindowPos st ix (wb - 1)) then
        sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
        sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
        sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
        discard <| run ["update"]
        let s ← st.get
        let quads : List Box := match s.sel with
          | some (_, a, b) => Select.rangeBoxes ix.cells a b
          | none => []
        match s.bubble with
        | some (k, r) =>
          out := out.push s!"bubble: {repr k} {k.btns.map (·.name)} w={r.x1 - r.x0} items={← tagCount "b:comment"}"
          out := out.push s!"bubble-in-region: {decide (0 ≤ r.x0 ∧ r.x1 ≤ (s.regionW : Rat) ∧ 0 ≤ r.y0 ∧ r.y1 ≤ (s.regionH : Rat))}"
          out := out.push s!"bubble-bind: {← run [".c", "bind", "b:comment", "<Enter>"]}"
          shot "bubble.png" "."
          discard <| run ["::safepdf::bubTipShow", "b:comment", "Add comment"]
          out := out.push s!"bubble-tip: {← run ["winfo", "exists", ".tip"]} {← try run [".tip.l", "cget", "-text"] catch _ => pure ""}"
          shot "bubble-tip.png" "root"
          discard <| run ["::safepdf::bubTipHide"]
          let n0 := s.marks.marks.size
          let some (_, x0, x1) := k.layout.find? (·.1 == .comment) | pure ()
          let vx := (View.parseDecimal (← run [".c", "canvasx", "0"])).getD 0
          let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
          let bx := toString (r.x0 + (x0 + x1) / 2 - vx).floor
          let byy := toString ((r.y0 + r.y1) / 2 - vy).floor
          let t := toString (← IO.monoMsNow)
          sendEvent ".c" "<ButtonPress-1>" ["-x", bx, "-y", byy, "-time", t]
          sendEvent ".c" "<ButtonRelease-1>" ["-x", bx, "-y", byy, "-time", t]
          discard <| run ["update"]
          let s ← st.get
          let added := s.marks.marks.toList.drop n0
          let anchored := added.any fun m => match m.kind with
            | .note _ (.quads qs) => qs == quads && !qs.isEmpty
            | _ => false
          out := out.push s!"comment: added={added.length} note-on-selection={anchored} popup={← run ["winfo", "exists", ".note"]} bubble-after={s.bubble.isSome} sel-after={s.sel.isSome}"
          if let some m := added.head? then
            discard <| run ["::safepdf::noteDone", toString m.id, "save"]
            discard <| run ["update"]
        | none => out := out.push "bubble: none"
  -- (c) The outline toggle at Page Fit.
  if !(← st.get).outline.isEmpty then
    discard <| Run.Tk.eval r4Probe
    for c in [Toolbar.ViewChoice.single, .vertical] do
      discard <| run [".viewmenu", "invoke", c.label]
      discard <| run [".zoommenu", "invoke", "Page Fit"]
      discard <| run ["update"]
      if !(← st.get).outlineShown then
        discard <| run ["::safepdf::btnInvoke", ".bar.sidebar"]
        discard <| run ["after", "300", "set ::safepdf::r4w 1"]
        discard <| run ["vwait", "::safepdf::r4w"]
      for what in ["close", "open"] do
        let log ← run ["::safepdf::r4toggle"]
        out := out.push s!"outline-{what}-{c.key}: shown={(← st.get).outlineShown} {log}"
  out := out.push "done"
  IO.FS.writeFile (file "r4.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The fixtures of the open-settings smoke step (task 9.r8), opened one after another from
the directory of the file the viewer started with (`scripts/viewer-smoke.sh` case 1s writes
them). -/
def openSettingsFixtures : List String :=
  ["layout-SinglePage", "layout-OneColumn", "layout-TwoColumnLeft", "layout-TwoColumnRight",
   "layout-TwoPageLeft", "layout-TwoPageRight", "mode-UseOutlines", "mode-UseNone",
   "mode-UseThumbs", "xyz", "fit", "named", "js", "uri", "prefs", "r2l", "full", "window",
   "none"]

/-- Smoke steps of task 9.r8 (`SAFEPDF_VIEWER_SMOKE_MODE=opensettings`): opens each of
`openSettingsFixtures` with `openFile` (the File → Open path after its dialog) and writes one
line per file to `opensettings.txt`: view mode (state and the View menu's variables), right to
left, zoom choice, page, outline shown, full screen (state and `wm attributes`), toolbar /
menubar / scroll bar shown, window title, the view top's offset from the current page's top,
the page frames' x in a spread, and the status line. Escape is pressed after `prefs` (the
hidden toolbar comes back) and after `full` (full screen ends, the outline opens for
`/NonFullScreenPageMode /UseOutlines`); `xyz` is reopened with `keepView` after the user
changed the view (the reopen after Save keeps it); the last file has no settings (nothing
carries over). -/
def smokeOpenSettings (st : IO.Ref State) (dir : String) : IO Unit := do
  let base := dirOf ((← st.get).path.getD "")
  let mut out : Array String := #[]
  let row (name : String) : IO String := do
    discard <| run ["update"]
    let s ← st.get
    let off ← match slotOf s s.page, ← viewBand s with
      | some sl, some (top, _, _, _) => pure s!"{(top : Int) - (sl.place.y : Int)}"
      | _, _ => pure "-"
    let xs := s.slots.toList.take 2 |>.map (fun sl => s!"{sl.place.page}@{sl.place.x}")
    return s!"{name}: view={s.scroll.key},{s.spread.key} vars={← run ["set", Menu.scrollVar]},\
      {← run ["set", Menu.spreadVar]} rtl={s.rtl} zoom={s.zoomSel.label} page={s.page + 1} \
      outline={s.outlineShown} panel={s.panel.info.key} full={s.fullScreen},{← run ["wm", "attributes", ".", "-fullscreen"]} \
      bar={← run ["winfo", "ismapped", ".bar"]} menu={← run [".", "cget", "-menu"]} \
      ys={← run ["winfo", "ismapped", ".ys"]} geom={← run ["wm", "geometry", "."]} off={off} xs={",".intercalate xs} \
      title={← run ["wm", "title", "."]} status={← run [".status", "cget", "-text"]}"
  out := out.push (← row "start")
  for f in openSettingsFixtures do
    openPath st s!"{base}/{f}.pdf"
    settle st
    out := out.push (← row f)
    if f == "prefs" || f == "full" then
      -- Tk Aqua ignores leaving full screen while the window is still entering it: wait for
      -- the transition, as a user would (task 10.11).
      if f == "full" && (← isAqua) then
        discard <| run ["after", "1000"]
        discard <| run ["update"]
      sendEvent ".c" "<Key-Escape>"
      settle st
      out := out.push (← row s!"{f}-escape")
    if f == "xyz" then
      -- The user's changes win until the next open; the reopen after Save keeps them.
      setViewMode st "view" "two"
      zoom st "actual" none
      settle st
      out := out.push (← row "xyz-user")
      openPath st s!"{base}/{f}.pdf" (keepView := true)
      settle st
      out := out.push (← row "xyz-keep")
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "opensettings.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke step of the platform keys and the icon (`SAFEPDF_VIEWER_SMOKE_MODE=keys`, task
9.r3), on the text PDF; with `SAFEPDF_VIEWER_PLATFORM=aqua` the aqua mapping is installed
on X11 (where Tk's `Command` modifier is Meta). Writes `keys.txt`: the platform, menu and
context-menu accelerators, the bindings of Ctrl/Command+S and Ctrl/Command+Shift+S, the
quit binding of the find bar and `primaryBind`, `::tk::mac::Quit`, the Save tooltip, the
status after the primary-modifier Select all key (generated as a Tk event), the icon images'
sizes and, when `xprop` is installed, the start of the window's `_NET_WM_ICON`. Task 10.9
adds (after the 9.r3 lines) the accelerators of Go to page, First page, Forward, Sidebar and
Rotate left, the bindings of the macOS conventions on `.` and in the find bar, and
`::safepdf::cancelBind`. -/
def smokeKeys (_st : IO.Ref State) (dir : String) : IO Unit := do
  let plat ← platformRef.get
  let mut out : Array String := #[]
  out := out.push s!"platform: {repr plat}"
  let accel (c : Menu.Cmd) : IO String := do
    let some (m, i) := Menu.locate c | return "?"
    run [m, "entrycget", toString i, "-accelerator"]
  out := out.push s!"accel-open: {← accel .openFile}"
  out := out.push s!"accel-save: {← accel .save}"
  out := out.push s!"accel-saveas: {← accel .saveAs}"
  out := out.push s!"accel-quit: {← accel .quit}"
  out := out.push s!"accel-zoomin: {← accel .zoomIn}"
  out := out.push s!"accel-back: {← accel .back}"
  out := out.push s!"accel-pop-copy: {← run [Menu.popPath, "entrycget", "Copy", "-accelerator"]}"
  out := out.push s!"accel-pop-delete: {← run [Menu.popPath, "entrycget", "Delete mark", "-accelerator"]}"
  for seq in ["<Control-Key-s>", "<Command-Key-s>", "<Control-Key-S>", "<Command-Key-S>",
      "<Shift-Command-Key-s>", "<Command-Key-q>", "<Command-Key-plus>"] do
    out := out.push s!"bind {seq}: [{← run ["bind", ".", seq]}]"
  out := out.push s!"bind-find: [{← run ["bind", ".find.e", "<Command-Key-q>"]}]"
  out := out.push s!"primaryBind: [{← run ["info", "body", "::safepdf::primaryBind"]}]"
  out := out.push s!"mac-quit: [{← run ["info", "procs", "::tk::mac::Quit"]}] [{←
    try run ["info", "body", "::tk::mac::Quit"] catch _ => pure ""}]"
  out := out.push s!"save-tip: {← run ["set", "::safepdf::btn(tip,.bar.save)"]}"
  -- Task 10.9: the macOS conventions (labels, bindings, ⌘. in dialogs).
  out := out.push s!"accel-goto: {← accel .gotoPage}"
  out := out.push s!"accel-first: {← accel .firstPage}"
  out := out.push s!"accel-forward: {← accel .forward}"
  out := out.push s!"accel-outline: {← accel .outline}"
  out := out.push s!"accel-rotccw: {← accel .rotateCcw}"
  for seq in ["<Command-Key-g>", "<Command-Key-G>", "<Option-Command-Key-g>", "<Control-Key-g>",
      "<Command-Key-bracketleft>", "<Command-Key-Up>", "<Control-Command-Key-s>",
      "<Command-Key-l>", "<Command-Key-9>"] do
    out := out.push s!"bind {seq}: [{← run ["bind", ".", seq]}]"
  out := out.push s!"bind-find-next: [{← run ["bind", ".find.e", "<Command-Key-g>"]}]"
  out := out.push s!"cancelBind: [{← run ["info", "body", "::safepdf::cancelBind"]}]"
  let mods := if plat == .aqua then "Command" else "Control"
  sendEvent ".c" s!"<{mods}-Key-a>"
  discard <| run ["update"]
  out := out.push s!"status-selectall: {← run [".status", "cget", "-text"]}"
  for (n, _) in Icons.all do
    let img := s!"::safepdf::icon{n}"
    out := out.push s!"icon{n}: {← run ["image", "width", img]}x{← run ["image", "height", img]}"
  discard <| run ["update"]
  -- Tk sets the property on the toplevel's wrapper, the X parent of `winfo id .` (without a
  -- window manager `wm frame .` is the window itself).
  if (← run ["auto_execok", "xprop"]) != "" && (← run ["auto_execok", "xwininfo"]) != "" then
    -- Task 17.6: run from Lean (this test executable), not by Tcl `exec`, which the shim's
    -- belt deletes.
    let r ← try
        let id ← run ["winfo", "id", "."]
        let tree ← IO.Process.output { cmd := "xwininfo", args := #["-children", "-id", id] }
        let parent := (tree.stdout.splitOn "\n").findSome? fun l =>
          match l.trimAscii.toString.splitOn "Parent window id: " with
          | ["", rest] => (rest.splitOn " ").head?.filter (·.startsWith "0x")
          | _ => none
        match parent with
        | some p =>
          let args := #["-id", p, "-f", "_NET_WM_ICON", "32c", "-len", "64", "_NET_WM_ICON"]
          let o ← IO.Process.output { cmd := "xprop", args }
          pure o.stdout.trimAsciiEnd.toString
        | none => pure "no wrapper"
      catch e => pure s!"error {e}"
    out := out.push s!"net-wm-icon: {r}"
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "keys.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the save-dialog audit (`SAFEPDF_VIEWER_SMOKE_MODE=savedlg`, task 9.r6) on a
copy of the text PDF alone in its folder `D` (substitute fonts off; files are answered with
`::safepdf::autoPath`, questions with `::safepdf::autoAnswer`):
* the three-way prompt (`::safepdf::choose`, real dialog): Return on the focused default
  gives it, Tab-focus on Cancel + Return gives Cancel (was: the default), Escape Cancel,
  Space on Save As… gives it; the focus goes back to `.c` each time;
* Save As… with a note: the dialog options (`-filetypes` only off aqua) and its folder `D`;
  a 244-character name is written (the temporary name is cut); a dotted name without `.pdf`
  gets `.pdf`; one that then names an existing file asks (answered No: untouched); a
  read-only file, a folder and a file in a read-only folder are refused with their reason,
  the title keeps `* ` and Save stays enabled; a name with spaces, Tcl metacharacters,
  quotes and non-ASCII is written and shown in the title;
* Export annotations…: the opened PDF chosen writes `NAME.pdf.xfdf` beside it (the PDF
  unchanged; was: the PDF replaced by XML), a name without `.xfdf` gets it;
* the opened file deleted behind the viewer's back: Save asks with the "no longer there"
  question (Cancel) and creates nothing.
Results in `savedlg.txt`; the shell checks them and that no temporary file is left. -/
def smokeSaveDialogs (st : IO.Ref State) (dir : String) : IO Unit := do
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let orig := (← st.get).path.getD ""
  let d := dirOf orig
  let file (name : String) : String := ((d : System.FilePath) / name).toString
  discard <| run ["set", "::safepdf::autoAnswer", ""]
  -- 1. The three-way prompt from the keyboard.
  let chooseWith (keys : String) : IO String := do
    discard <| run ["focus", "-force", ".c"]
    discard <| run ["update"]
    -- Generated keys go to the focus (forced: no window manager); a dialog that ignores them
    -- answers `timeout` after 3 s instead of hanging the run.
    discard <| run ["after", "400", keys]
    discard <| run ["after", "3000", "set ::safepdf::chooseAnswer timeout"]
    let a ← run ["::safepdf::choose", "Save", "Save 1 mark?", "overwrite", "cancel",
      "overwrite", "Overwrite", "saveas", "Save As…", "cancel", "Cancel"]
    discard <| run ["update"]
    discard <| run ["after", "cancel", "set ::safepdf::chooseAnswer timeout"]
    return s!"{a} {← run ["focus"]}"
  let b := ".choose.f.b"
  out := out.push s!"choose-return: {← chooseWith s!"focus -force {b}.overwrite; update; event generate {b}.overwrite <Key-Return>"}"
  out := out.push s!"choose-tab-cancel: {← chooseWith s!"focus -force {b}.cancel; update; event generate {b}.cancel <Key-Return>"}"
  out := out.push s!"choose-escape: {← chooseWith s!"focus -force {b}.overwrite; update; event generate {b}.overwrite <Key-Escape>"}"
  out := out.push s!"choose-space: {← chooseWith s!"focus -force {b}.saveas; update; event generate {b}.saveas <Key-space>"}"
  -- 2. Save As… cases.
  smokeNoteAt st 300 400 "dialog audit"
  let saveAsTo (p : String) : IO String := do
    discard <| run ["set", "::safepdf::autoPath", p]
    discard <| run ["set", "::safepdf::lastAsk", ""]
    discard <| run [".menubar.file", "invoke", Menu.Cmd.saveAs.label]
    discard <| run ["set", "::safepdf::autoPath", ""]
    k.status
  let long := String.ofList (List.replicate 240 'L') ++ ".pdf"
  let st1 ← saveAsTo (file long)
  let dlg ← run ["set", "::safepdf::lastDialog"]
  out := out.push s!"dialog-dir: {(← run ["lindex", dlg, "0"]) == d} {← run ["lindex", dlg, "1"]}"
  out := out.push s!"dialog-filetypes: {(dlg.splitOn "-filetypes").length == 2} {(← onAqua)} {(dlg.splitOn "-defaultextension .pdf").length == 2}"
  out := out.push s!"long-name: {st1.startsWith "saved"} {decide ((← k.size (file long)) > 0)}"
  smokeNoteAt st 300 400 "dialog audit 2"
  let st2 ← saveAsTo (file "3453483.3454032-final")
  out := out.push s!"dotted-name: {st2.startsWith "saved"} {decide ((← k.size (file "3453483.3454032-final.pdf")) > 0)} {(← k.size (file "3453483.3454032-final")) == 0}"
  smokeNoteAt st 300 400 "dialog audit 3"
  IO.FS.writeFile (file "exists.pdf") "keep me\n"
  discard <| run ["set", "::safepdf::autoAnswer", "no"]
  let st3 ← saveAsTo (file "exists")
  discard <| run ["set", "::safepdf::autoAnswer", ""]
  out := out.push s!"ext-exists: {st3 == "save cancelled"} {(← k.lastAsk) == Save.replaceQuestion "exists.pdf"} {(← IO.FS.readFile (file "exists.pdf")) == "keep me\n"}"
  IO.FS.writeFile (file "ro.pdf") "read-only\n"
  discard <| Run.Tk.cmd ["file", "attributes", file "ro.pdf", "-permissions", "0444"]
  let st4 ← saveAsTo (file "ro.pdf")
  out := out.push s!"read-only: {st4.startsWith "cannot save: ro.pdf is read-only"} {(← IO.FS.readFile (file "ro.pdf")) == "read-only\n"}"
  IO.FS.createDirAll (file "folder.pdf")
  let st5 ← saveAsTo (file "folder.pdf")
  out := out.push s!"folder: {st5.startsWith "cannot save: folder.pdf is a folder"}"
  IO.FS.createDirAll (file "rodir")
  discard <| Run.Tk.cmd ["file", "attributes", file "rodir", "-permissions", "0555"]
  let st6 ← saveAsTo (file "rodir/x.pdf")
  discard <| Run.Tk.cmd ["file", "attributes", file "rodir", "-permissions", "0755"]
  out := out.push s!"ro-folder: {st6.startsWith "cannot save: the folder of x.pdf is not writable"} {(← k.size (file "rodir/x.pdf")) == 0}"
  out := out.push s!"refused-state: {(← st.get).marks.dirty} {← k.star} {← k.menuState .save}"
  let weird := "we ird $x [exit 3] {b} \"q\" ü ✓.pdf"
  let st7 ← saveAsTo (file weird)
  out := out.push s!"weird-name: {st7.startsWith "saved"} {decide ((← k.size (file weird)) > 0)} {(← run ["wm", "title", "."]).startsWith weird} {(← st.get).marks.dirty}"
  -- 3. Export annotations….
  let pdf := (← st.get).path.getD ""
  let pdfBytes ← IO.FS.readBinFile pdf
  discard <| run ["set", "::safepdf::autoPath", pdf]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.exportXfdf.label]
  out := out.push s!"export-onto-pdf: {(← k.status).startsWith "exported"} {(← IO.FS.readBinFile pdf).data == pdfBytes.data} {decide ((← k.size (pdf ++ ".xfdf")) > 0)}"
  discard <| run ["set", "::safepdf::autoPath", file "notes"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.exportXfdf.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  let xd ← run ["set", "::safepdf::lastDialog"]
  out := out.push s!"export-ext: {(← k.status).startsWith "exported"} {decide ((← k.size (file "notes.xfdf")) > 0)} {(xd.splitOn "-filetypes").length == 2} {(← run ["lindex", xd, "1"])}"
  -- 4. The opened file vanished: Save asks, nothing is created.
  smokeNoteAt st 300 400 "vanished"
  IO.FS.removeFile pdf
  discard <| run ["set", "::safepdf::autoAnswer", "cancel"]
  discard <| run ["set", "::safepdf::lastAsk", ""]
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"vanished: {(← k.lastAsk).startsWith s!"{weird} is no longer there"} {!(← System.FilePath.pathExists pdf)} {(← st.get).marks.dirty}"
  out := out.push "done"
  IO.FS.writeFile ((dir : System.FilePath) / "savedlg.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["set", "::safepdf::autoAnswer", "dontsave"]
  discard <| run ["destroy", "."]

/-- Smoke steps of the Tcl lockdown (`SAFEPDF_VIEWER_SMOKE_MODE=lockdown`, task 8.7), run by
`scripts/viewer-smoke.sh` with `HOME` holding a hostile `~/.Xdefaults` (script-valued
resources that would create the file `pwned`) and, on the same display, a second Tk
interpreter that tries `send` into the viewer. Step 0 records whether the `send` command
exists, the registered interpreters and the options the resources target (on the page field,
the overflow menu, the main window and freshly created probe widgets), exercises them
(typing into the page field, posting the menu, keyboard traversal) and writes `up`; the next
steps wait (at most 20 s) for the other interpreter's `attacked` file, then write
`lockdown.txt` and close the window. With `SAFEPDF_VIEWER_DRIVE=1` step 0 also renames the
application to a unique name and records it (`appname`, task 10.19). Task 17.6: step 0 also
records which of `socket`, `exec`, `send` are left (the shim's belt) and whether `open` and
`file` stayed, and, on X11, picks the document in Tk's own file dialog (`dialog-pick`). -/
def smokeLockdown (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : System.FilePath := (dir : System.FilePath) / name
  let s ← st.get
  st.modify ({ · with smokeStep := s.smokeStep + 1 })
  if s.smokeStep == 0 then
    discard <| run ["update"]
    let get (w o : String) : IO String := do
      try return s!"[{← run [w, "cget", o]}]" catch e => return s!"error {e}"
    -- Task 10.19: with the drive hook the viewer takes a unique application name and reports
    -- it, so the control run targets exactly this viewer, not a guessed `tk` (on Aqua
    -- `winfo interps` also lists stale and foreign interpreters). Without the hook nothing
    -- registers: `tk appname NAME` would re-create the `send` the shim deleted (task 17.6).
    let mut out : Array String := #[]
    if (← IO.getEnv "SAFEPDF_VIEWER_DRIVE") == some "1" then
      discard <| run ["tk", "appname", s!"safepdf-lock-{← IO.Process.getPID}"]
      out := out.push s!"appname: {← run ["tk", "appname"]}"
    out := out.push s!"send-command: [{← run ["info", "commands", "::send"]}]"
    -- Task 17.6, the belt: the shim deleted `exec`, `socket` and `send` at Tk start-up (`send`
    -- stays with the drive hook); `open` and `file` stay for Tk's file dialog. Read from the
    -- whole command list, so this step names none of them as a Tcl word.
    let cmds := (← run ["info", "commands"]).splitOn " "
    out := out.push s!"belt-left: {["socket", "exec", "send"].filter cmds.contains}"
    out := out.push s!"belt-kept: {["open", "file"].filter cmds.contains}"
    -- Task 17.6: Tk's own file dialog still works without them. On X11 it is Tcl code (loaded
    -- by the autoloader on first use, listing folders with `file` and `glob`): opened on the
    -- folder of the document, its name typed and OK pressed 500 ms later, it must return the
    -- document. Aqua's dialog is native (nothing to check here).
    if (← run ["tk", "windowingsystem"]) == "x11" then
      if let some path := s.path then
        let w := ".__tk_filedialog.contents.f2"
        discard <| run ["after", "500", s!"catch \{{w}.ent delete 0 end; {w}.ent insert 0 {Tcl.quote (baseName path)}; {w}.ok invoke}"]
        let got ← try run ["tk_getOpenFile", "-parent", ".", "-initialdir", dirOf path]
          catch e => pure s!"error {e}"
        out := out.push s!"dialog-pick: {baseName got}"
      else out := out.push "dialog-pick: no document"
    else out := out.push "dialog-pick: skipped"
    out := out.push s!"interps: [{← try run ["winfo", "interps"] catch e => pure s!"error {e}"}]"
    out := out.push s!"pg-validate: {← get ".bar.pg.e" "-validate"} {← get ".bar.pg.e" "-validatecommand"}"
    out := out.push s!"more-postcommand: {← get ".more" "-postcommand"}"
    out := out.push s!"root-takefocus: {← get "." "-takefocus"}"
    discard <| run ["entry", ".lockE"]
    discard <| run ["menu", ".lockM"]
    discard <| run ["toplevel", ".lockT"]
    out := out.push s!"probe-entry: {← get ".lockE" "-validate"} {← get ".lockE" "-validatecommand"} {← get ".lockE" "-textvariable"} {← get ".lockE" "-takefocus"}"
    out := out.push s!"probe-menu: {← get ".lockM" "-postcommand"} {← get ".lockM" "-tearoffcommand"}"
    out := out.push s!"probe-toplevel: {← get ".lockT" "-use"} {← get ".lockT" "-screen"} {← get ".lockT" "-container"}"
    -- Exercise what the resources would hook: validation, posting, traversal.
    discard <| run [".bar.pg.e", "insert", "end", "1"]
    discard <| run [".lockE", "insert", "end", "1"]
    discard <| run [".lockM", "post", "0", "0"]
    discard <| run [".lockM", "unpost"]
    discard <| run ["tk_focusNext", "."]
    discard <| run ["tk_focusNext", ".lockE"]
    discard <| run ["destroy", ".lockE", ".lockM", ".lockT"]
    discard <| run ["update"]
    IO.FS.writeFile (file "lockdown.txt") ("\n".intercalate out.toList ++ "\n")
    IO.FS.writeFile (file "up") ""
    discard <| run ["after", "250", "::safepdf::emit smoke"]
  else if (← (file "attacked").pathExists) || s.smokeStep > 80 then
    let old ← IO.FS.readFile (file "lockdown.txt")
    IO.FS.writeFile (file "lockdown.txt") (old ++ s!"attacked-file: {← (file "attacked").pathExists}\ndone\n")
    discard <| run ["destroy", "."]
  else
    discard <| run ["after", "250", "::safepdf::emit smoke"]

end SafePdf.Shell.App.Viewer.Smoke
