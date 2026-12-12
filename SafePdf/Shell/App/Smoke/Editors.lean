import SafePdf.Shell.App.Smoke.Modes

/-!
# Viewer smoke drivers: the Add text / Draw steps, the consolidated M9 run, note closing, dismissal and tool steps (task 17.4a)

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

/-- Free text or ink of a mark as `key: value` text for the smoke files (task 9.9). -/
def editorDesc (m : Option Marks.Mark) : String :=
  match (m.map (·.kind) : Option Marks.Kind) with
  | some (.freeText t p z c) => s!"text {t} {num p.x} {num p.y} {z} {Marks.rgbHex c}"
  | some (.ink ss w o c) => s!"ink {ss.length} {ss.map List.length} {w} {o} {Marks.rgbHex c}"
  | _ => "none"

/-- Smoke steps of Add text and Draw (`SAFEPDF_VIEWER_SMOKE_MODE=editors`, task 9.9) on a copy
of the text PDF (substitute fonts on, so the saved free text is painted): the toolbar's Add
text turns the mode on with its pop-over; a click at (100, 400) opens a text box, typed text
and Escape make a free-text mark (canvas text items); a double click edits it (a click
elsewhere commits); the pop-over's red swatch and size slider (20) change it; Draw: blue,
thickness 4, two strokes form one drawing (two canvas lines); Ctrl+S (Overwrite) writes into
the opened file and reopens it (both read back, the text box's pixels dark, the stroke blue, drawn by the
renderer); dragging the text box moves it by 50 units (saved, read back moved); Delete removes
the text box and the drawing's bubble Delete the drawing; Ctrl+S leaves none in the file and
white paper. Results in `editors.txt` (boxes for the external `mutool` check of
`editors1.pdf`, the file with both). -/
def smokeEditors (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let winAt (x y : Rat) : IO (String × String) := do
    let some pos ← boxWindowPos st ⟨x, y, x, y⟩ | throw (IO.userError "page not shown")
    return pos
  let press (w : String × String) : IO Unit :=
    sendEvent ".c" "<ButtonPress-1>" ["-x", w.1, "-y", w.2]
  let release (w : String × String) : IO Unit :=
    sendEvent ".c" "<ButtonRelease-1>" ["-x", w.1, "-y", w.2]
  let motion (w : String × String) : IO Unit :=
    sendEvent ".c" "<Motion>" ["-x", w.1, "-y", w.2, "-state", "256"]
  let btn (w : String) : IO Unit := do
    sendEvent w "<ButtonPress-1>" ["-x", "16", "-y", "16"]
    sendEvent w "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  let edAt (x y : Rat) : IO Unit := do
    sendEvent ".edbar" "<ButtonPress-1>" ["-x", toString x.floor, "-y", toString y.floor]
    sendEvent ".edbar" "<ButtonRelease-1>" ["-x", toString x.floor, "-y", toString y.floor]
  let firstOf (pred : Marks.Mark → Bool) : IO (Option Marks.Mark) := do
    return (← st.get).marks.marks.toList.find? pred
  -- Non-white pixels among 9 × 3 points inside a box (page space).
  let inked (b : Box) : IO Nat := do
    let mut n := 0
    for i in [1:10] do
      for j in [1:4] do
        let q : Pt := ⟨b.llx + (b.urx - b.llx) * i / 10, b.lly + (b.ury - b.lly) * j / 4⟩
        let cs := ((← k.px q).splitOn " ").filterMap String.toNat?
        if cs.length == 3 && cs.any (· < 200) then n := n + 1
    return n
  -- 1. Add text: mode, pop-over, a text box.
  btn ".bar.text"
  discard <| run ["update"]
  out := out.push s!"text-mode: {(← st.get).ui.editor == .text} {← run ["winfo", "ismapped", ".edbar"]} {← run ["::safepdf::btnState", ".bar.text"]}"
  let p1 ← winAt 100 400
  press p1; release p1
  out := out.push s!"editor-open: {← run ["winfo", "exists", ".c.ft"]} {(← st.get).ftEdit.isSome}"
  discard <| run [".c.ft", "insert", "end", "Hello text"]
  discard <| run ["update"]
  sendEvent ".c.ft" "<Key-Escape>"
  let ft ← firstOf isFt
  out := out.push s!"text-added: {(← st.get).marks.marks.size} {editorDesc ft} {← tagCount "ft"} {← run ["winfo", "exists", ".c.ft"]}"
  let some ftm := ft | throw (IO.userError s!"no text box; {out}; status: {← k.status}")
  let some fbox := ftm.box | throw (IO.userError "no text box box")
  -- 2. A double click edits it; a click elsewhere commits.
  discard <| run ["after", "600"]
  let inside ← winAt (fbox.llx + 6) ((fbox.lly + fbox.ury) / 2)
  press inside; release inside; press inside; release inside
  discard <| run ["update"]
  let shown ← try run [".c.ft", "get", "1.0", "end - 1 chars"] catch _ => pure "<none>"
  out := out.push s!"edit-open: {shown == "Hello text"}"
  if shown != "Hello text" then
    throw (IO.userError s!"no editor; {out}; status: {← k.status}")
  discard <| run [".c.ft", "delete", "1.0", "end"]
  discard <| run [".c.ft", "insert", "end", "Edited text ✓"]
  let away ← winAt 400 150
  press away; release away
  out := out.push s!"text-edited: {editorDesc (← firstOf isFt)} {(← st.get).markSel == some ftm.id}"
  -- 3. Colour and size from the pop-over (applied to the selected text box).
  edAt (Bubble.EdPop.swatchX 1) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.fontSize.thumbX 20) (Bubble.EdPop.ctrlY 1)
  out := out.push s!"text-styled: {editorDesc (← firstOf isFt)} {(← st.get).ui.ftSize}"
  -- 4. Draw: blue, thickness 4, two strokes = one drawing.
  btn ".bar.draw"
  out := out.push s!"draw-mode: {(← st.get).ui.editor == .draw} {← run ["winfo", "ismapped", ".edbar"]} {← run ["::safepdf::btnState", ".bar.text"]}"
  edAt (Bubble.EdPop.swatchX 2) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.thickness.thumbX 4) (Bubble.EdPop.ctrlY 1)
  for (y, xs) in [((300 : Rat), [(300 : Rat), 330, 360, 390, 420]), (250, [300, 340, 380, 420])] do
    let ws ← xs.mapM fun x => winAt x (y + (x - 300) / 4)
    if let some w0 := ws.head? then press w0
    for w in ws.drop 1 do motion w
    if let some wl := ws.getLast? then release wl
  let ink ← firstOf isInk
  out := out.push s!"drawn: {(← st.get).marks.marks.size} {editorDesc ink} {← tagCount "ink"}"
  sendKey "Escape"
  btn ".bar.draw"
  out := out.push s!"modes-off: {(← st.get).ui.editor == .none} {← run ["winfo", "ismapped", ".edbar"]}"
  -- 5. Save (into the opened file, answered Overwrite; reopened): both read back, painted by
  -- the renderer.
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  let s1 ← st.get
  let path := s1.path.getD ""
  out := out.push s!"saved: {s1.marks.marks.size} {s1.marks.saved.length} {s1.marks.dirty} {← fileMarks path}"
  let ft1 ← firstOf isFt
  let ink1 ← firstOf isInk
  out := out.push s!"after-save-text: {editorDesc ft1}"
  out := out.push s!"after-save-ink: {editorDesc ink1}"
  out := out.push s!"canvas-after-save: {← tagCount "ft"} {← tagCount "ink"}"
  let some tb := ft1.bind (·.box) | throw (IO.userError "text box lost")
  out := out.push s!"text-box: {num tb.llx} {num tb.lly} {num tb.urx} {num tb.ury}"
  out := out.push s!"text-pixels: {decide ((← inked tb) > 3)}"
  let mid : Pt := ⟨345, 300 + 45 / 4⟩
  out := out.push s!"ink-mid: {num mid.x} {num mid.y}"
  out := out.push s!"ink-px: {← k.px mid}"
  out := out.push s!"subst: {(← SafePdf.Shell.Fonts.findFiles).any (·.1 == .helvetica)}"
  IO.FS.writeBinFile (file "editors1.pdf") (← IO.FS.readBinFile path)
  -- 6. Move the text box 50 units right by dragging it; save; read back moved.
  discard <| run ["after", "600"]
  let a ← winAt (tb.llx + 6) ((tb.lly + tb.ury) / 2)
  let b ← winAt (tb.llx + 31) ((tb.lly + tb.ury) / 2)
  let c ← winAt (tb.llx + 56) ((tb.lly + tb.ury) / 2)
  press a; motion b; motion c; release c
  let ftMoved ← firstOf isFt
  let dx := match ft1.map (·.kind), ftMoved.map (·.kind) with
    | some (.freeText _ p _ _), some (.freeText _ q _ _) => q.x - p.x
    | _, _ => 0
  out := out.push s!"moved: {decide (dx > 48 && dx < 52)} {(← st.get).marks.dirty}"
  sendEvent ".c" "<Control-Key-s>"
  let ftSaved ← firstOf isFt
  let dx2 := match ft1.map (·.kind), ftSaved.map (·.kind) with
    | some (.freeText _ p _ _), some (.freeText _ q _ _) => q.x - p.x
    | _, _ => 0
  out := out.push s!"moved-saved: {decide (dx2 > 48 && dx2 < 52)} {(← st.get).marks.dirty} {← fileMarks path}"
  -- 7. Delete each: the text box with Delete, the drawing with its bubble's Delete.
  discard <| run ["after", "600"]
  let some tb2 := ftSaved.bind (·.box) | throw (IO.userError "moved text box lost")
  let t2 ← winAt (tb2.llx + 6) ((tb2.lly + tb2.ury) / 2)
  press t2; release t2
  out := out.push s!"text-selected: {(← st.get).markSel == ftSaved.map (·.id)} {(← st.get).bubble.map (·.1 == .editor)}"
  sendKey "Delete"
  discard <| run ["after", "600"]
  let m2 ← winAt mid.x mid.y
  press m2; release m2
  let bub := (← st.get).bubble
  out := out.push s!"ink-selected: {(← st.get).markSel == ink1.map (·.id)} {bub.map (·.1 == .editor)}"
  if let some (kd, r) := bub then
    if let some (_, x0, x1) := kd.layout.find? (·.1 == .delete) then
      let vx := (View.parseDecimal (← run [".c", "canvasx", "0"])).getD 0
      let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
      let w := (toString (r.x0 + (x0 + x1) / 2 - vx).floor, toString ((r.y0 + r.y1) / 2 - vy).floor)
      press w; release w
      discard <| run ["update"]
  out := out.push s!"deleted: {(← st.get).marks.marks.size} {(← st.get).marks.dirty} {(← st.get).previewing}"
  sendEvent ".c" "<Control-Key-s>"
  out := out.push s!"deleted-saved: {(← st.get).marks.marks.size} {(← st.get).marks.dirty} {← fileMarks path}"
  out := out.push s!"after-delete-pixels: {← inked tb2} {← k.px mid}"
  IO.FS.writeFile (file "editors.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The screenshot set-up of task 9.9 (`SAFEPDF_VIEWER_SMOKE_MODE=editors-shot`): a red text
box and a blue drawing on the page, the Draw mode on with its pop-over open; writes
`ready.txt` and stays up for 20 s (the caller takes the screenshot), then closes. -/
def smokeEditorsShot (st : IO.Ref State) (dir : String) : IO Unit := do
  discard <| run ["update"]
  let winAt (x y : Rat) : IO (String × String) := do
    let some pos ← boxWindowPos st ⟨x, y, x, y⟩ | throw (IO.userError "page not shown")
    return pos
  let ev (w : String) (pat : String) (p : String × String) (more : List String := []) : IO Unit :=
    sendEvent w pat (["-x", p.1, "-y", p.2] ++ more)
  let btn (w : String) : IO Unit := do
    ev w "<ButtonPress-1>" ("16", "16"); ev w "<ButtonRelease-1>" ("16", "16")
  let edAt (x y : Rat) : IO Unit := do
    let p := (toString x.floor, toString y.floor)
    ev ".edbar" "<ButtonPress-1>" p; ev ".edbar" "<ButtonRelease-1>" p
  btn ".bar.text"
  discard <| run ["update"]
  edAt (Bubble.EdPop.swatchX 1) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.fontSize.thumbX 16) (Bubble.EdPop.ctrlY 1)
  let p ← winAt 150 786
  ev ".c" "<ButtonPress-1>" p; ev ".c" "<ButtonRelease-1>" p
  discard <| run [".c.ft", "insert", "end", "Add text: a FreeText box"]
  discard <| run ["update"]
  sendEvent ".c.ft" "<Key-Escape>"
  btn ".bar.draw"
  discard <| run ["update"]
  edAt (Bubble.EdPop.swatchX 2) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.thickness.thumbX 3) (Bubble.EdPop.ctrlY 1)
  let curve (cx cy : Rat) : List (Rat × Rat) :=
    (List.range 25).map fun (i : Nat) =>
      let t : Rat := (i : Rat) / 24
      (cx + 70 * t, cy + 40 * (4 * t * (1 - t)) - 20 * t)
  for (cx, cy) in [((515 : Rat), (520 : Rat)), (515, 495)] do
    let ws ← (curve cx cy).mapM fun (x, y) => winAt x y
    if let some w0 := ws.head? then ev ".c" "<ButtonPress-1>" w0
    for w in ws.drop 1 do ev ".c" "<Motion>" w ["-state", "256"]
    if let some wl := ws.getLast? then ev ".c" "<ButtonRelease-1>" wl
  discard <| run ["update"]
  IO.FS.writeFile ((dir : System.FilePath) / "ready.txt") "ready\n"
  discard <| run ["after", "20000", "destroy ."]

/-! ### The consolidated Phase 9 / M9 smoke run (task 9.6) -/

/-- `R G B` text as numbers. -/
def m9Rgb (s : String) : Option (Nat × Nat × Nat) :=
  match (s.splitOn " ").filterMap String.toNat? with
  | [r, g, b] => some (r, g, b)
  | _ => none

/-- A highlight's or note's yellow (`#FFFF98` multiplied over paper, or the note's fill). -/
def m9Yellow (c : Nat × Nat × Nat) : Bool := c.1 > 200 && c.2.1 > 200 && c.2.2 < 200

/-- The red of the M9 free text (`#D70022`). -/
def m9Red (c : Nat × Nat × Nat) : Bool := c.1 > 150 && c.2.1 < 90 && c.2.2 < 110

/-- The blue of the M9 drawing (`#0000FF`-ish, PDF.js blue). -/
def m9Blue (c : Nat × Nat × Nat) : Bool := c.2.2 > 150 && c.1 < 100

/-- How many of the points `ps` (page space, shown page) have a pixel satisfying `pred`. -/
def m9CountAt (k : SaveKit) (ps : List Pt) (pred : Nat × Nat × Nat → Bool) : IO Nat := do
  let mut n := 0
  for q in ps do
    if let some c := m9Rgb (← k.px q) then
      if pred c then n := n + 1
  return n

/-- A 12 × 6 grid of points inside a box. -/
def m9Grid (b : Box) : List Pt :=
  (List.range 12).flatMap fun (i : Nat) => (List.range 6).map fun (j : Nat) =>
    (⟨b.llx + (b.urx - b.llx) * ((i : Rat) + 1) / 13,
      b.lly + (b.ury - b.lly) * ((j : Rat) + 1) / 7⟩ : Pt)

/-- The coloured pixels of each of the marks `ms` on the shown page, summed per kind:
`hl=… note=… text=… ink=…` (highlights and notes yellow, the free text red, the drawing blue). -/
def m9Pixels (st : IO.Ref State) (ms : List Marks.Mark) : IO String := do
  let k := saveKit st
  let s ← st.get
  let some bx := shownBox s | return "no page"
  let mut hl := 0
  let mut note := 0
  let mut text := 0
  let mut ink := 0
  for m in ms do
    match m.kind with
    | .highlight qs =>
      hl := hl + (← m9CountAt k (qs.flatMap m9Grid) m9Yellow)
    | .note .. =>
      if let some ib := m.iconBox bx then note := note + (← m9CountAt k (m9Grid ib) m9Yellow)
    | .freeText .. =>
      if let some b := m.box then text := text + (← m9CountAt k (m9Grid b) m9Red)
    | .ink ss .. =>
      ink := ink + (← m9CountAt k ss.flatten m9Blue)
  return s!"hl={hl} note={note} text={text} ink={ink}"

/-- A mark as a rounded, order-free description (kind, colour, text, rounded geometry), to
compare marks across save, reopen and an XFDF round trip. -/
def m9Desc (m : Marks.Mark) : String :=
  let r (x : Rat) : String := toString x.floor
  match m.kind with
  | .highlight qs => s!"highlight {m.page} {m.color.name} {qs.length}"
  | .note t _ => s!"note {m.page} {m.color.name} {t}"
  | .freeText t p z c => s!"text {m.page} {t} {r p.x} {r p.y} {z} {Marks.rgbHex c}"
  | .ink ss w o c => s!"ink {m.page} {ss.length} {ss.map List.length} {w} {o} {Marks.rgbHex c}"

/-- Every mark of the store, described (`m9Desc`), sorted, joined by ` | `. -/
def m9Marks (st : IO.Ref State) : IO String := do
  let ds := (← st.get).marks.marks.toList.map m9Desc
  return " | ".intercalate (ds.toArray.qsort (· < ·)).toList

/-- Page-space boxes of the marks for the script's `mutool` check: one `kind llx lly urx ury`
per mark (a note's icon box; a drawing's bounding box). -/
def m9Boxes (st : IO.Ref State) : IO String := do
  let s ← st.get
  let some bx := shownBox s | return ""
  let f (b : Box) : String := s!"{num b.llx} {num b.lly} {num b.urx} {num b.ury}"
  let parts := s.marks.marks.toList.filterMap fun m =>
    match m.kind with
    | .highlight qs => qs.head?.map fun b => s!"hl {f b}"
    | .note .. => (m.iconBox bx).map fun b => s!"note {f b}"
    | .freeText .. => m.box.map fun b => s!"text {f b}"
    | .ink .. => m.box.map fun b => s!"ink {f b}"
  return ";".intercalate parts

/-- Scrolls the whole document from its first page with generated wheel notches only, in the
current view mode, until the view shows the bottom of the last spread (task 9.6, M9 "a paper
reads end to end with the wheel"). Returns a `key: value` line: the 1-based spreads the current
page passed through, the spread count, notches, whether (spread, view top) never went back,
the page field and whether it names a page of the last spread, the final `yview`. -/
def m9WheelThrough (st : IO.Ref State) (label : String) : IO String := do
  sendKey "Home"
  settle st
  let s0 ← st.get
  let n := s0.pageCount
  let sp := s0.spread
  let lastK := View.spreadOf sp (n - 1)
  let top : IO Rat := do return ((viewFracs (← run [".c", "yview"])).map (·.1)).getD 0
  let bottomOk : IO Bool := do return ((viewFracs (← run [".c", "yview"])).map (fun f => decide (f.2 ≥ 1))).getD false
  let mut seen : Array Nat := #[View.spreadOf sp s0.page]
  let mut notches := 0
  let mut monotone := true
  let mut stuck := 0
  let mut k0 := View.spreadOf sp s0.page
  let mut t0 ← top
  for _ in [0:80 * n + 100] do
    if k0 == lastK && (← bottomOk) then break
    sendEvent ".c" "<MouseWheel>" ["-delta", "-120", "-x", "300", "-y", "300"]
    notches := notches + 1
    settle st
    let k1 := View.spreadOf sp (← st.get).page
    let t1 ← top
    if k1 < k0 || (k1 == k0 && t1 < t0) || (s0.scroll == .vertical && t1 < t0) then
      monotone := false
    if k1 == k0 && t1 == t0 then stuck := stuck + 1 else stuck := 0
    if stuck ≥ 3 then break
    if seen.back? != some k1 then seen := seen.push k1
    k0 := k1
    t0 := t1
  let s ← st.get
  let field ← run ["set", "::safepdf::pageText"]
  let fieldOk := field == Toolbar.entryText s.labels s.page &&
    (View.spreadPages sp n lastK).contains s.page
  return s!"wheel-{label}: seen={",".intercalate (seen.toList.map (toString ∘ (· + 1)))} \
    spreads={View.spreadCount sp n} notches={notches} monotone={monotone} field={field} \
    last={fieldOk} bottom={← bottomOk}"

/-- **The consolidated Phase 9 smoke run** (`SAFEPDF_VIEWER_SMOKE_MODE=m9`, task 9.6), on any
document with text on page 1 (the generated fixtures and real corpus papers): the menubar
(every command at its place with its label); the toolbar page box (Enter on the last page,
text reverts, back to 1), its arrows and the zoom drop-down (Page Width, Page Fit, Automatic
Zoom); the wheel alone through the whole document in each of the four view modes (single page,
continuous, facing, continuous facing; `m9WheelThrough`); then, at Page Fit on page 1: a drag
over the first word of five letters or more, the float bubble's Highlight; a note in the top
right corner; an Add text box (red, size 16) and a Draw drawing (blue, thickness 4, two strokes)
near the bottom; Ctrl+S (`FILE-annotated.pdf`, reopened), File → Close, reopened from disk
(`openFile`): the four marks restored equal (`m9Desc`) and drawn by the renderer (`m9Pixels`);
File → Export annotations… (`m9.xfdf`), every mark deleted (no coloured pixels left), the file
imported again (the same four marks). Results in `m9.txt`; the window is closed without saving
the import. -/
def smokeM9 (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let s0 ← st.get
  let n := s0.pageCount
  out := out.push s!"pages: {n}"
  out := out.push s!"outline: {!s0.outline.isEmpty} {s0.outlineShown}"
  -- 1. Menubar: attached, four menus, every command at its place with its label.
  out := out.push s!"menubar: {← run [".", "cget", "-menu"]}"
  let mut menus : Array String := #[]
  let mn := (← run [".menubar", "index", "end"]).toNat?.getD 0
  for i in [0:mn + 1] do menus := menus.push (← run [".menubar", "entrycget", toString i, "-label"])
  out := out.push s!"menus: {",".intercalate menus.toList}"
  let mut bad : Array String := #[]
  for c in Menu.Cmd.all do
    match Menu.locate c with
    | some (m, i) =>
      let l ← try run [m, "entrycget", toString i, "-label"] catch _ => pure "?"
      if l != c.label then bad := bad.push c.label
    | none => bad := bad.push c.label
  out := out.push s!"menu-entries: {Menu.Cmd.all.length} bad={",".intercalate bad.toList}"
  -- 2. Toolbar: page box, arrows, zoom drop-down.
  let page : IO Nat := return (← st.get).page + 1
  let field : IO String := run ["set", "::safepdf::pageText"]
  let enter (txt : String) : IO Unit := do
    sendEvent ".bar.pg.e" "<FocusIn>"
    discard <| run ["set", "::safepdf::pageText", txt]
    sendEvent ".bar.pg.e" "<Key-Return>"
    settle st
  let click (w : String) : IO Unit := do
    sendEvent w "<ButtonPress-1>" ["-x", "16", "-y", "16"]
    sendEvent w "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
    settle st
  enter (Toolbar.entryText s0.labels (n - 1))
  out := out.push s!"pagebox-last: {← page} {← field} {← run [".bar.of", "cget", "-text"]}"
  enter "abc"
  out := out.push s!"pagebox-abc: {← page} {← field}"
  enter (Toolbar.entryText s0.labels 0)
  out := out.push s!"pagebox-first: {← page} {← field}"
  click ".bar.next"
  out := out.push s!"arrow-next: {← page}"
  click ".bar.prev"
  out := out.push s!"arrow-prev: {← page}"
  let zoomNow : IO String := do
    let s ← st.get
    return s!"{← run [".bar.zoom", "itemcget", "label", "-text"]}|{View.zoomPct s.shownZoom s.scaling}"
  let choose (lbl : String) : IO Unit := do
    discard <| run [".zoommenu", "invoke", lbl]
    settle st
  choose "Page Width"
  out := out.push s!"zoom-width: {← zoomNow}"
  choose "Page Fit"
  out := out.push s!"zoom-fit: {← zoomNow}"
  choose "Automatic Zoom"
  out := out.push s!"zoom-auto: {← zoomNow}"
  -- 3. The wheel through the whole document in every view mode (View menu entries).
  let invoke (c : Menu.Cmd) : IO Unit := do
    let some (m, _) := Menu.locate c | return
    discard <| run [m, "invoke", c.label]
    settle st
  invoke .scrollPage; invoke .spreadNone
  out := out.push (← m9WheelThrough st "single")
  invoke .scrollVertical
  out := out.push (← m9WheelThrough st "continuous")
  invoke .scrollPage; invoke .spreadOdd
  out := out.push (← m9WheelThrough st "facing")
  invoke .scrollVertical
  out := out.push (← m9WheelThrough st "cfacing")
  invoke .scrollPage; invoke .spreadNone
  invoke .firstPage
  choose "Page Fit"
  out := out.push s!"back-to-single: {← page} {(← st.get).slots.size}"
  -- 4. Selection bubble → highlight on the first word of five letters or more.
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text on page 1")
  let some bx := shownBox (← st.get) | throw (IO.userError "page 1 not shown")
  let word : Option (Nat × Nat) := Id.run do
    for i in [0:ix.cells.size] do
      let (a, b) := Select.wordAt ix.cells i
      if a == i && b ≥ a + 4 &&
          (ix.cells.extract a (b + 1)).all (fun c => c.text.all Char.isAlpha && c.text.length == 1) then
        return some (a, b)
    return none
  let some (wa, wb) := word | throw (IO.userError "no word of five letters on page 1")
  out := out.push s!"word: {String.join ((ix.cells.extract wa (wb + 1)).toList.map (·.text))}"
  if let (some p0, some p1) := (← cellWindowPos st ix wa, ← cellWindowPos st ix wb) then
    sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
    sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    discard <| run ["update"]
  let bubbleKind : IO String := return match (← st.get).bubble with
    | some (.float, _) => "float"
    | some (.edit, _) => "edit"
    | some (.editor, _) => "editor"
    | none => "none"
  out := out.push s!"bubble: {← bubbleKind} {(← st.get).sel.isSome}"
  if let some (kd, r) := (← st.get).bubble then
    if let some (_, x0, x1) := kd.layout.find? (·.1 == .highlight) then
      let vx := (View.parseDecimal (← run [".c", "canvasx", "0"])).getD 0
      let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
      let w := (toString (r.x0 + (x0 + x1) / 2 - vx).floor, toString ((r.y0 + r.y1) / 2 - vy).floor)
      let t := toString (← IO.monoMsNow)
      sendEvent ".c" "<ButtonPress-1>" ["-x", w.1, "-y", w.2, "-time", t]
      sendEvent ".c" "<ButtonRelease-1>" ["-x", w.1, "-y", w.2, "-time", t]
      discard <| run ["update"]
  out := out.push s!"bubble-highlight: {(← st.get).marks.marks.size} {← bubbleKind}"
  sendKey "Escape"
  -- 5. A note in the top right corner.
  smokeNoteAt st (bx.urx - 45) (bx.ury - 45) "M9 note ✓ [x]"
  discard <| run ["destroy", ".note"]
  out := out.push s!"note: {(← st.get).marks.marks.size}"
  -- 6. Add text (red, 16) near the bottom left; Draw (blue, 4) near the bottom right.
  let winAt (x y : Rat) : IO (String × String) := do
    let some pos ← boxWindowPos st ⟨x, y, x, y⟩ | throw (IO.userError "page not shown")
    return pos
  let edAt (x y : Rat) : IO Unit := do
    sendEvent ".edbar" "<ButtonPress-1>" ["-x", toString x.floor, "-y", toString y.floor]
    sendEvent ".edbar" "<ButtonRelease-1>" ["-x", toString x.floor, "-y", toString y.floor]
  click ".bar.text"
  discard <| run ["update"]
  edAt (Bubble.EdPop.swatchX 1) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.fontSize.thumbX 16) (Bubble.EdPop.ctrlY 1)
  let tp ← winAt (bx.llx + 60) (bx.lly + 60)
  sendEvent ".c" "<ButtonPress-1>" ["-x", tp.1, "-y", tp.2]
  sendEvent ".c" "<ButtonRelease-1>" ["-x", tp.1, "-y", tp.2]
  discard <| run ["update"]
  discard <| run [".c.ft", "insert", "end", "M9 text"]
  discard <| run ["update"]
  sendEvent ".c.ft" "<Key-Escape>"
  out := out.push s!"text: {(← st.get).marks.marks.size} {editorDesc ((← st.get).marks.marks.toList.find? isFt)}"
  click ".bar.draw"
  discard <| run ["update"]
  edAt (Bubble.EdPop.swatchX 2) (Bubble.EdPop.ctrlY 0)
  edAt (Bubble.EdPop.thickness.thumbX 4) (Bubble.EdPop.ctrlY 1)
  for y in [(bx.lly + 70 : Rat), bx.lly + 50] do
    let ws ← [(0 : Rat), 20, 40, 60, 80].mapM fun dx => winAt (bx.urx - 170 + dx) (y + dx / 8)
    if let some w0 := ws.head? then
      sendEvent ".c" "<ButtonPress-1>" ["-x", w0.1, "-y", w0.2]
    for w in ws.drop 1 do sendEvent ".c" "<Motion>" ["-x", w.1, "-y", w.2, "-state", "256"]
    if let some wl := ws.getLast? then
      sendEvent ".c" "<ButtonRelease-1>" ["-x", wl.1, "-y", wl.2, "-state", "256"]
  sendKey "Escape"
  click ".bar.draw"
  out := out.push s!"draw: {(← st.get).marks.marks.size} {editorDesc ((← st.get).marks.marks.toList.find? isInk)} {(← st.get).ui.editor == .none}"
  let before ← m9Marks st
  out := out.push s!"marks-before: {before}"
  -- 7. Save (Ctrl+S), close, reopen from disk.
  let target := (← st.get).path.getD ""
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  discard <| run ["set", "::safepdf::autoAnswer", ""]
  settle st
  out := out.push s!"saved: {(← st.get).path == some target} {(← st.get).marks.dirty} {← fileMarks target}"
  out := out.push s!"saved-status: {← k.status}"
  discard <| run [".menubar.file", "invoke", Menu.Cmd.close.label]
  out := out.push s!"closed: {(← st.get).doc.isNone} {(← st.get).marks.marks.size} {← run ["wm", "title", "."]}"
  openPath st target
  choose "Page Fit"
  let s1 ← st.get
  out := out.push s!"reopened: {s1.path == some target} {s1.marks.marks.size} {s1.marks.saved.length} {s1.marks.dirty} {← k.star}"
  out := out.push s!"marks-reopened: {← m9Marks st}"
  out := out.push s!"canvas-items: {← tagCount "note"} {← tagCount "ft"} {← tagCount "ink"}"
  let saved := s1.marks.marks.toList
  out := out.push s!"pixels-reopened: {← m9Pixels st saved}"
  out := out.push s!"boxes: {← m9Boxes st}"
  out := out.push s!"cropbox: {match shownBox s1 with
    | some b => s!"{num b.llx} {num b.lly} {num b.urx} {num b.ury}" | none => "none"}"
  -- 8. XFDF: export, delete every mark, import.
  discard <| run ["set", "::safepdf::autoPath", file "m9.xfdf"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.exportXfdf.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  out := out.push s!"export: {← k.status}"
  let d0 ← IO.monoMsNow
  for m in saved do deleteMark st m.id
  settle st
  out := out.push s!"removed: {(← st.get).marks.marks.size} {← m9Pixels st saved}"
  -- Task 13.c7: no pixels left can also mean no page at all; what the page shows, and how long
  -- the four deletions (each a new preview, rendered by a fresh preview worker) took.
  out := out.push s!"removed-page: {(← IO.monoMsNow) - d0} ms; page {photoKind (← st.get) (← st.get).page}; \
    previewing {(← st.get).previewing}"
  let i0 ← IO.monoMsNow
  discard <| run ["set", "::safepdf::autoPath", file "m9.xfdf"]
  discard <| run [".menubar.file", "invoke", Menu.Cmd.importXfdf.label]
  discard <| run ["set", "::safepdf::autoPath", ""]
  settle st
  let importMs := (← IO.monoMsNow) - i0
  out := out.push s!"import: {← k.status}"
  out := out.push s!"marks-imported: {← m9Marks st}"
  -- Task 13.c5: the imported highlight is sampled once the page shows it, waited for by
  -- condition (each round settles the renders again and lets Tk run), at most 10 s × the
  -- time scale; the wait and what the page shows are reported.
  let hlOf (r : String) : Nat :=
    ((r.splitOn " ").findSome? (fun t => (t.dropPrefix? "hl=").bind (·.toString.toNat?))).getD 0
  let importedMarks := (← st.get).marks.marks.toList.filter (!·.isNote)
  let imported : IO String := m9Pixels st importedMarks
  let w0 ← IO.monoMsNow
  let wEnd := w0 + 10000 * (← smokeTimeScale)
  let mut hl ← imported
  while hlOf hl < 5 && (← IO.monoMsNow) < wEnd do
    IO.sleep 50
    discard <| run ["update"]
    settle st
    hl ← imported
  out := out.push s!"imported-hl: {hl}"
  out := out.push s!"imported-wait: {(← IO.monoMsNow) - w0} ms; page {photoKind (← st.get) (← st.get).page}; \
    status {← k.status}"
  -- Task 13.c7: which session renders the page, and each session's worker history.
  let sesDesc (o : Option Worker.ClientApp.Session) : IO String := do
    let some x := o | return "none"
    let ss ← x.state.get
    return s!"{ss.spawns} spawns, {ss.timeouts} timeouts, {ss.kills} kills, doc {ss.doc.map (·.1)}"
  out := out.push s!"imported-sessions: import and settle {importMs} ms; previewing \
    {(← st.get).previewing}; document session \
    {← sesDesc (← st.get).worker}; preview session {← sesDesc (← st.get).previewWorker}"
  out := out.push s!"imported-canvas: {← tagCount "note"} {← tagCount "ft"} {← tagCount "ink"}"
  IO.FS.writeFile (file "m9.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The RGB triple at `(x, y)` of a binary PPM (`P6`, maxval 255, single-space/newline
header as ImageMagick writes it). -/
def ppmAt (d : ByteArray) (x y : Nat) : Option (Nat × Nat × Nat) := Id.run do
  -- header: 4 whitespace-separated tokens, then one whitespace byte
  let mut toks : Array String := #[]
  let mut cur := ""
  let mut i := 0
  while toks.size < 4 && i < d.size && i < 64 do
    let c := Char.ofNat (d.get! i).toNat
    if c.isWhitespace then
      if !cur.isEmpty then toks := toks.push cur; cur := ""
    else cur := cur.push c
    i := i + 1
  let (some w, some _) := ((toks[1]?.bind String.toNat?), (toks[2]?.bind String.toNat?)) |
    return none
  if toks[0]? != some "P6" || toks[3]? != some "255" || x ≥ w then return none
  let o := i + 3 * (y * w + x)
  if o + 2 < d.size then some ((d.get! o).toNat, (d.get! (o + 1)).toNat, (d.get! (o + 2)).toNat)
  else none

/-- **What the screen shows** of the free texts `ms` (task 9.r5): an X screenshot of the
canvas (`import -window ID -depth 8 ppm:…`, ImageMagick; without `-depth 8` it writes 16-bit) — the rendered page and the canvas items
together, as the user sees them — and the number of red pixels (`m9Red`) on a grid in each
text box; `none` when `import` is missing or fails. -/
def screenFtRed (st : IO.Ref State) (dir : String) (ms : List Marks.Mark) : IO (Option Nat) := do
  discard <| run ["update"]
  let s ← st.get
  let some bx := shownBox s | return none
  let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
    View.parseDecimal (← run [".c", "canvasy", "0"])) | return none
  let wid ← run ["winfo", "id", ".c"]
  let shot := (dir : System.FilePath) / "screen.ppm"
  let ok ← try
      let r ← IO.Process.output { cmd := "import", args := #["-window", wid, "-depth", "8", s!"ppm:{shot}"] }
      pure (r.exitCode == 0)
    catch _ => pure false
  if !ok then return none
  let d ← IO.FS.readBinFile shot
  let mut n := 0
  for m in ms do
    if let some b := m.box then
      for q in m9Grid b do
        let (x0, y0, _, _) := canvasRect s bx ⟨q.x, q.y, q.x, q.y⟩
        let (px, py) := ((x0 - vx).floor, (y0 - vy).floor)
        if px ≥ 0 && py ≥ 0 then
          if let some c := ppmAt d px.toNat py.toNat then
            if m9Red c then n := n + 1
  return some n

/-- The second half of the M9 run (`SAFEPDF_VIEWER_SMOKE_MODE=m9-reopen`, task 9.6): a fresh
viewer process on the file `smokeM9` saved into (task 9.r2: the opened file) restores the four marks (equal
descriptions) and the renderer draws them (pixels), at Page Fit; the free text is visible on
screen before any click (`screenFtRed`, task 9.r5: `screen-text: N subst=… ft-items=…`).
Results in `m9-reopen.txt`. -/
def smokeM9Reopen (st : IO.Ref State) (dir : String) : IO Unit := do
  discard <| run ["update"]
  discard <| run [".zoommenu", "invoke", "Page Fit"]
  settle st
  let s ← st.get
  let mut out : Array String := #[]
  out := out.push s!"restored: {s.marks.marks.size} {s.marks.saved.length} {s.marks.dirty}"
  out := out.push s!"marks: {← m9Marks st}"
  out := out.push s!"pixels: {← m9Pixels st s.marks.marks.toList}"
  -- task 9.r5: the reopened free text is visible without any click, on screen (page photo
  -- plus canvas items), with or without a substitute Helvetica
  let fts := s.marks.marks.toList.filter (·.isFreeText)
  let red := match ← screenFtRed st dir fts with
    | some n => toString n | none => "skipped"
  out := out.push s!"screen-text: {red} subst={s.paintsHelvetica} ft-items={← tagCount "ft"}"
  -- … and stays visible after a zoom change, a page change and back, a rotation and back,
  -- and in continuous vertical scrolling
  let shot (what : String) : IO String := do
    settle st
    let n := match ← screenFtRed st dir fts with | some n => toString n | none => "skipped"
    let ms := (← st.get).marks.marks.toList
    return s!"{what}={n}/{← m9Pixels st ms}"
  let mut after : Array String := #[]
  discard <| run [".zoommenu", "invoke", "Page Width"]
  after := after.push (← shot "zoom")
  discard <| run [".menubar.go", "invoke", Menu.Cmd.nextPage.label]
  settle st
  discard <| run [".menubar.go", "invoke", Menu.Cmd.prevPage.label]
  after := after.push (← shot "page")
  discard <| run [".zoommenu", "invoke", "Page Fit"]
  rotate st true
  after := after.push (← shot "rot90")
  rotate st false
  after := after.push (← shot "rot0")
  setViewMode st "scroll" "vertical"
  after := after.push (← shot "vertical")
  setViewMode st "scroll" "page"
  after := after.push (← shot "single")
  out := out.push s!"screen-after: {" ".intercalate after.toList}"
  out := out.push s!"status: {← run [".status", "cget", "-text"]}"
  IO.FS.writeFile ((dir : System.FilePath) / "m9-reopen.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- The M9 look-check set-up (`SAFEPDF_VIEWER_SMOKE_MODE=m9-shot`, task 9.10), in the state of
the human's PDF.js reference screenshot (`docs/viewer-reference/pdfjs-firefox.png`): page 1 at
Automatic Zoom with the outline sidebar as opened on load, the toolbar's Highlight pop-over open
(tool on, yellow), the first sentence of the abstract (`SAFEPDF_VIEWER_SHOT_FROM` …
`SAFEPDF_VIEWER_SHOT_TO`, default the first sentence of arxiv-1706.03762's abstract) dragged
over in the tool mode, so it is highlighted in yellow and shows its edit bubble. Writes
`ready.txt` (or `error: …`) and stays up 20 s for the screenshot, then closes. -/
def smokeM9Shot (st : IO.Ref State) (dir : String) : IO Unit := do
  discard <| run ["update"]
  settle st
  let fromQ := (← IO.getEnv "SAFEPDF_VIEWER_SHOT_FROM").getD "The dominant sequence"
  let toQ := (← IO.getEnv "SAFEPDF_VIEWER_SHOT_TO").getD "and a decoder."
  sendEvent ".bar.highlight" "<ButtonPress-1>" ["-x", "16", "-y", "16"]
  sendEvent ".bar.highlight" "<ButtonRelease-1>" ["-x", "16", "-y", "16"]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text on page 1")
  let some (a, _) := (ix.hits (Select.normQuery fromQ))[0]? | throw (IO.userError s!"{fromQ} not found")
  let some (_, b) := (ix.hits (Select.normQuery toQ))[0]? | throw (IO.userError s!"{toQ} not found")
  let (some p0, some p1) := (← cellWindowPos st ix a, ← cellWindowPos st ix b) |
    throw (IO.userError "sentence not shown")
  sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
  sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
  sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
  discard <| run ["update"]
  settle st
  discard <| run ["update"]
  let s ← st.get
  let kind := match s.bubble with
    | some (.float, _) => "float" | some (.edit, _) => "edit" | some (.editor, _) => "editor"
    | none => "none"
  IO.FS.writeFile ((dir : System.FilePath) / "ready.txt")
    s!"ready\nmarks: {s.marks.marks.size}\nbubble: {kind}\npopover: {← run ["winfo", "ismapped", ".hlbar"]}\n\
      field: {← run ["set", "::safepdf::pageText"]} {← run [".bar.of", "cget", "-text"]}\n\
      zoom: {← run [".bar.zoom", "itemcget", "label", "-text"]}\nsidebar: {s.outlineShown}\n"
  discard <| run ["after", "20000", "destroy ."]

/-- Smoke steps of closing a note popup without Save (`SAFEPDF_VIEWER_SMOKE_MODE=noteclose`,
task 9.r12, script case 1t) on the text PDF of `smokeText`. Each line of `noteclose.txt` gives
the notes left (`notes=`), whether a note icon is on the canvas (`icons=`), whether the popup
is open (`popup=`) and the case's note text or state:
`menu-esc` (Edit → Add note…, Escape in the text widget: removed, no icon),
`typed-esc` (context menu, typed text, Escape: kept with the text, shown in view mode since
task 16.4), `saved-clear-esc` (that note made saved, reopened by a click on its icon in view
mode, read-only: the clear does nothing, Escape closes: kept, still saved),
`saved-empty-esc` (an empty saved note, reopened by a click: removed, the title gets `*`),
`comment-esc` (Edit → Add note… on a selected highlight, Escape: the comment goes, the
highlight stays), `selection-blank-esc` (a note on the selection with white space only:
removed), `cancel-empty` / `cancel-typed` (the Cancel button), `wm-empty` / `wm-typed` (the
window's close button, its `WM_DELETE_WINDOW` script), `switch` (Add note… while an empty
note's popup is open removes that note), `deleted-open` (the note deleted while its popup is
open: the popup goes; stale `noteEv` events are ignored). -/
def smokeNoteClose (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let notes : IO (List Marks.Mark) := return (← st.get).marks.marks.toList.filter (·.isNote)
  let popup : IO String := run ["winfo", "exists", ".note"]
  let state (what : String) : IO String := do
    discard <| run ["update"]
    let ns ← notes
    return s!"notes={ns.length} icons={decide ((← tagCount "note") > 0)} popup={← popup} {what}"
  let esc : IO Unit := do
    sendEvent ".note.t" "<Key-Escape>"
    discard <| run ["update"]
  let typeText (t : String) : IO Unit := do
    discard <| run [".note.t", "insert", "end", t]
  let menuNote : IO Unit := do
    discard <| run [".menubar.edit", "invoke", Menu.Cmd.addNote.label]
    discard <| run ["update", "idletasks"]
  let ctxNote (x y : Rat) : IO Unit := do
    let some npos ← boxWindowPos st ⟨x, y, x, y⟩ | return
    sendEvent ".c" "<ButtonPress-3>" ["-x", npos.1, "-y", npos.2]
    discard <| run [Menu.popPath, "invoke", Menu.Cmd.addNote.label]
    discard <| run ["update", "idletasks"]
  let clickNote (id : Nat) : IO Unit := do
    let s ← st.get
    let some bx := shownBox s | return
    let some m := s.marks.find? id | return
    let some ib := m.iconBox bx | return
    let some pos ← boxWindowPos st ib | return
    k.clickAt pos
    discard <| run ["update", "idletasks"]
  let markSaved : IO Unit := do
    st.modify fun s => { s with marks := Marks.Store.load s.marks.marks.toList }
    repaint st
    syncMenus st
  let dragSel (q : String) : IO Unit := do
    let some (wa, wb) := (ix.hits (Select.normQuery q))[0]? | return
    let (some p0, some p1) := (← cellWindowPos st ix wa, ← cellWindowPos st ix (wb - 1)) | return
    sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
    sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    discard <| run ["update"]
  let textOf (id : Option Nat) : IO String := do
    return (((← st.get).marks.find? (id.getD 0)).map (·.text)).getD "<gone>"
  let newest : IO (Option Nat) := return ((← notes).getLast?.map (·.id))
  -- 1. A new note (Edit → Add note…, nothing selected) + Escape in the text widget.
  menuNote
  out := out.push s!"menu-open: {← state ""} focus={← run ["focus"]}"
  esc
  out := out.push s!"menu-esc: {← state ""}"
  -- 2. A new note (context menu) with typed text + Escape: the text is saved.
  ctxNote 300 400
  typeText "typed text"
  esc
  let typed ← newest
  out := out.push s!"typed-esc: {← state (← textOf typed)}"
  -- 3. That note saved in the file; reopened by a click on its icon, cleared, Escape.
  markSaved
  clickNote (typed.getD 0)
  let shown ← try run [".note.t", "get", "1.0", "end - 1 chars"] catch _ => pure "<none>"
  discard <| run [".note.t", "delete", "1.0", "end"]
  esc
  out := out.push s!"saved-clear-esc: {← state (← textOf typed)} shown={shown} dirty={(← st.get).marks.dirty} star={← k.star}"
  -- 4. An empty saved note (Save with no text, then saved in the file), reopened, Escape.
  ctxNote 100 100
  discard <| run [".note.b.save", "invoke"]
  let empty ← newest
  markSaved
  out := out.push s!"saved-empty-before: {← state (← textOf empty)} star={← k.star}"
  clickNote (empty.getD 0)
  out := out.push s!"saved-empty-open: {← popup}"
  esc
  out := out.push s!"saved-empty-esc: {← state (← textOf empty)} dirty={(← st.get).marks.dirty} star={← k.star}"
  -- 5. The comment of a highlight: highlight `world`, Add note… on it, Escape.
  dragSel "world"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  let hl := (← st.get).markSel
  menuNote
  let cmt ← newest
  let anchored := ((← st.get).marks.find? (cmt.getD 0)).map (·.quads) ==
    ((← st.get).marks.find? (hl.getD 0)).map (·.quads)
  out := out.push s!"comment-open: {← popup} anchored={anchored}"
  esc
  out := out.push s!"comment-esc: {← state (← textOf cmt)} highlight={((← st.get).marks.find? (hl.getD 0)).isSome}"
  -- 6. A note on the selection (as the bubble's Add comment) with white space only.
  dragSel "safe"
  menuNote
  let onSel ← newest
  typeText "  \n\t "
  esc
  out := out.push s!"selection-blank-esc: {← state (← textOf onSel)}"
  -- 7. The Cancel button.
  menuNote
  let c1 ← newest
  discard <| run [".note.b.cancel", "invoke"]
  out := out.push s!"cancel-empty: {← state (← textOf c1)}"
  menuNote
  let c2 ← newest
  typeText "via cancel"
  discard <| run [".note.b.cancel", "invoke"]
  out := out.push s!"cancel-typed: {← state (← textOf c2)}"
  -- 8. The window's close button.
  let wmClose : IO Unit := do
    discard <| run ["uplevel", "#0", ← run ["wm", "protocol", ".note", "WM_DELETE_WINDOW"]]
    discard <| run ["update"]
  menuNote
  let w1 ← newest
  wmClose
  out := out.push s!"wm-empty: {← state (← textOf w1)}"
  menuNote
  let w2 ← newest
  typeText "via close"
  wmClose
  out := out.push s!"wm-typed: {← state (← textOf w2)}"
  -- 9. Add note… while an empty note's popup is open: the first note goes.
  ctxNote 200 200
  let a ← newest
  menuNote
  let b ← newest
  out := out.push s!"switch: {← state (← textOf a)} other={a != b} for={(← run ["set", "::safepdf::noteId"]) == toString (b.getD 0)}"
  esc
  out := out.push s!"switch-esc: {← state (← textOf b)}"
  -- 10. The note deleted while its popup is open; then a stale close.
  menuNote
  let d ← newest
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.deleteMark.label]
  out := out.push s!"deleted-open: {← state (← textOf d)}"
  discard <| run ["::safepdf::emit", "noteEv", "escape", ""]
  discard <| run ["::safepdf::emit", "noteEv", "enter", "x"]
  -- A stale open of a note that does not exist, straight into the mode machine: `open` is a
  -- Tcl word the capability monitor refuses (task 17.6), so it never travels as one.
  noteStep st (.openNote 999 "x")
  out := out.push s!"stale-close: {← state ""}"
  out := out.push s!"texts: {(← notes).map (·.text)}"
  out := out.push "done"
  IO.FS.writeFile (file "noteclose.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the dismissal rule (`SAFEPDF_VIEWER_SMOKE_MODE=dismiss`, task 10.6,
`Toolbar.Transient`) on the text PDF of `smokeText`. Each line of `dismiss.txt` gives what is
open after a step (`1`/`0`: the bar or pop-over is packed / placed): the find bar closes on a
drag on the page (and the drag still selects: the click is not consumed) and on Escape with
the focus on the page; Ctrl+F closes the go-to bar; the go-to bar stays on a press inside it
and closes on a press on the status line; the Highlight pop-over stays on a press inside it
and on the page, closes on a press elsewhere (the tool stays on) and on Escape; the Add text
pop-over likewise (the mode stays on); the edit bubble's colour picker closes on a press
outside the page; a note popup with typed text closes on a press on the page (the text is
kept, task 9.r12), an empty new one on Escape in the main window (the note goes). -/
def smokeDismiss (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let upd : IO Unit := discard <| run ["update"]
  let packed (w : String) : IO String := do
    return if (← run ["winfo", "manager", w]).isEmpty then "0" else "1"
  let placed (w : String) : IO String := run ["winfo", "ismapped", w]
  let note : IO String := run ["winfo", "exists", ".note"]
  let press (w : String) (x y : String := "2") : IO Unit := do
    sendEvent w "<ButtonPress-1>" ["-x", x, "-y", y, "-time", toString (← IO.monoMsNow)]
    sendEvent w "<ButtonRelease-1>" ["-x", x, "-y", y, "-time", toString (← IO.monoMsNow)]
    upd
  let btn (w : String) : IO Unit := press w "16" "16"
  let dragSel (q : String) : IO Unit := do
    let some (wa, wb) := (ix.hits (Select.normQuery q))[0]? | return
    let (some p0, some p1) := (← cellWindowPos st ix wa, ← cellWindowPos st ix (wb - 1)) | return
    sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2]
    sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256"]
    upd
  let some blank ← boxWindowPos st ⟨40, 760, 40, 760⟩ | throw (IO.userError "page not shown")
  let pause : IO Unit := discard <| run ["after", "600"]
  -- 1. The find bar: a drag on the page closes it and still selects; Escape closes it.
  sendEvent ".c" "<Control-Key-f>"
  upd
  out := out.push s!"find-open: {← packed ".find"} focus={← run ["focus"]}"
  dragSel "world"
  out := out.push s!"find-drag: {← packed ".find"} sel={(← st.get).sel.isSome} focus={← run ["focus"]}"
  sendEvent ".c" "<Control-Key-f>"
  upd
  sendKey "Escape"
  upd
  out := out.push s!"find-esc: {← packed ".find"}"
  -- 2. The go-to bar: Ctrl+F closes it (rivals); a press inside keeps it, one outside closes it.
  sendEvent ".c" "<Control-Key-g>"
  upd
  out := out.push s!"goto-open: {← packed ".goto"}"
  sendEvent ".c" "<Control-Key-f>"
  upd
  out := out.push s!"goto-rival: goto={← packed ".goto"} find={← packed ".find"}"
  sendEvent ".find.e" "<Key-Escape>"
  sendEvent ".c" "<Control-Key-g>"
  upd
  press ".goto.e"
  out := out.push s!"goto-inside: {← packed ".goto"}"
  press ".status"
  out := out.push s!"goto-away: {← packed ".goto"}"
  -- 3. The Highlight pop-over.
  pause
  btn ".bar.highlight"
  out := out.push s!"hl-open: {← placed ".hlbar"} tool={(← st.get).ui.tool}"
  press ".hlbar"
  out := out.push s!"hl-inside: {← placed ".hlbar"}"
  press ".c" blank.1 blank.2
  out := out.push s!"hl-page: {← placed ".hlbar"}"
  press ".status"
  out := out.push s!"hl-away: {← placed ".hlbar"} tool={(← st.get).ui.tool}"
  pause
  btn ".bar.highlight"
  pause
  btn ".bar.highlight"
  out := out.push s!"hl-reopen: {← placed ".hlbar"} tool={(← st.get).ui.tool}"
  sendKey "Escape"
  upd
  out := out.push s!"hl-esc: {← placed ".hlbar"} tool={(← st.get).ui.tool}"
  pause
  btn ".bar.highlight"
  out := out.push s!"hl-off: {(← st.get).ui.tool}"
  -- 4. The Add text pop-over.
  pause
  btn ".bar.text"
  out := out.push s!"ed-open: {← placed ".edbar"} text={(← st.get).ui.editor == .text}"
  press ".status"
  out := out.push s!"ed-away: {← placed ".edbar"} text={(← st.get).ui.editor == .text}"
  pause
  btn ".bar.text"
  pause
  btn ".bar.text"
  sendKey "Escape"
  upd
  out := out.push s!"ed-esc: {← placed ".edbar"} text={(← st.get).ui.editor == .text}"
  pause
  btn ".bar.text"
  -- 5. The edit bubble's colour picker.
  dragSel "safe"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  upd
  if let some (k, r) := (← st.get).bubble then
    if let some (_, x0, x1) := k.layout.find? (·.1 == .color) then
      let vx := (View.parseDecimal (← run [".c", "canvasx", "0"])).getD 0
      let vy := (View.parseDecimal (← run [".c", "canvasy", "0"])).getD 0
      pause
      press ".c" (toString (r.x0 + (x0 + x1) / 2 - vx).floor) (toString ((r.y0 + r.y1) / 2 - vy).floor)
  out := out.push s!"picker-open: {(← st.get).pickerAt.isSome}"
  press ".status"
  out := out.push s!"picker-away: {(← st.get).pickerAt.isSome} {(← st.get).ui.picker}"
  sendKey "Escape"
  upd
  -- 6. The note popup: a press on the page closes it the 9.r12 way (typed text kept).
  let notes : IO (List Marks.Mark) := return (← st.get).marks.marks.toList.filter (·.isNote)
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.addNote.label]
  upd
  discard <| run [".note.t", "insert", "end", "kept by a click away"]
  press ".note.t"
  out := out.push s!"note-inside: {← note}"
  pause
  press ".c" blank.1 blank.2
  out := out.push s!"note-away: popup={← note} notes={(← notes).length} text={((← notes).getLast?.map (·.text)).getD "<none>"}"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.addNote.label]
  upd
  out := out.push s!"note-open: popup={← note} notes={(← notes).length}"
  sendKey "Escape"
  upd
  out := out.push s!"note-esc: popup={← note} notes={(← notes).length}"
  out := out.push "done"
  IO.FS.writeFile (file "dismiss.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- Smoke steps of the select-text tool and the cursor (task 10.8,
`SAFEPDF_VIEWER_SMOKE_MODE=tools`) on a page with the text `Hello safe world` and a link
annotation over blank paper: Select text is active and pressed at start; the canvas cursor
over the word `safe`, the link and blank paper (`Toolbar.cursorFor`); Draw takes over (Select
text unpressed, crosshair at once and over the text) and its button again gives Select text
back; Highlight takes over, Escape keeps it (task 10.6), the Select text button ends it; Add
text shows the I-beam over the link. Clicks are spaced 2.5 s apart in event time (Aqua counts
closer ones as double clicks). -/
def smokeTools (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let mut out : Array String := #[]
  discard <| run ["update"]
  let upd : IO Unit := discard <| run ["update"]
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let some (wa, _) := (ix.hits (Select.normQuery "safe"))[0]? | throw (IO.userError "no safe")
  let some onText ← cellWindowPos st ix (wa + 1) | throw (IO.userError "page not shown")
  let some l := (← linksOf st 0)[0]? | throw (IO.userError "no link")
  let some onLink ← boxWindowPos st l.box | throw (IO.userError "link not shown")
  let some blank ← boxWindowPos st ⟨40, 760, 40, 760⟩ | throw (IO.userError "page not shown")
  let t ← IO.mkRef ((← IO.monoMsNow) % 1000000000)
  let btn (w : String) : IO Unit := do
    t.modify (· + 2500)
    let tm := toString (← t.get)
    sendEvent w "<ButtonPress-1>" ["-x", "16", "-y", "16", "-time", tm]
    sendEvent w "<ButtonRelease-1>" ["-x", "16", "-y", "16", "-time", tm]
    upd
  let moveTo (pos : String × String) : IO Unit := do
    sendEvent ".c" "<Motion>" ["-x", pos.1, "-y", pos.2]
    upd
  let cursor : IO String := return s!"[{← run [".c", "cget", "-cursor"]}]"
  let modeName : Toolbar.Mode → String
    | .select => "select" | .highlight => "highlight" | .text => "text" | .draw => "draw"
  let tog (w : String) : IO String := run ["set", s!"::safepdf::btn(tog,{w})"]
  let tools : IO String := do
    return s!"{modeName (Toolbar.Mode.of (← st.get).ui)} select={← tog ".bar.select"} \
      highlight={← tog ".bar.highlight"} text={← tog ".bar.text"} draw={← tog ".bar.draw"}"
  out := out.push s!"tool0: {← tools}"
  out := out.push s!"select-state: {← run ["::safepdf::btnState", ".bar.select"]}"
  moveTo onText
  out := out.push s!"cursor-text: {← cursor}"
  moveTo onLink
  out := out.push s!"cursor-link: {← cursor}"
  moveTo blank
  out := out.push s!"cursor-empty: {← cursor}"
  -- Draw: crosshair at once (no motion) and over the text; its button again gives Select back.
  btn ".bar.draw"
  out := out.push s!"draw-on: {← tools}"
  out := out.push s!"cursor-draw-still: {← cursor}"
  moveTo onText
  out := out.push s!"cursor-draw-text: {← cursor}"
  btn ".bar.draw"
  out := out.push s!"draw-off: {← tools}"
  out := out.push s!"cursor-after-draw: {← cursor}"
  -- Highlight: Escape keeps the tool, Select text ends it.
  btn ".bar.highlight"
  out := out.push s!"hl-on: {← tools} popover={(← st.get).ui.popover}"
  sendKey "Escape"
  upd
  out := out.push s!"hl-esc: {← tools} popover={(← st.get).ui.popover}"
  btn ".bar.select"
  out := out.push s!"select-btn: {← tools} popover={(← st.get).ui.popover}"
  btn ".bar.select"
  out := out.push s!"select-again: {← tools}"
  -- Add text: the I-beam also over the link (a click places a text box there).
  btn ".bar.text"
  moveTo onLink
  out := out.push s!"text-on: {← tools}"
  out := out.push s!"cursor-text-link: {← cursor}"
  btn ".bar.select"
  out := out.push s!"cursor-select-link: {← cursor}"
  out := out.push "done"
  IO.FS.writeFile (file "tools.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]

/-- A note editor mode for the smoke output: `closed`, `view`, `edit`. -/
def modeWord : Note.Mode → String
  | .closed => "closed"
  | .view _ => "view"
  | .edit _ => "edit"

/-- Smoke steps of moving notes and of the note editor's modes (`SAFEPDF_VIEWER_SMOKE_MODE=
notemove`, task 16.4, script case 16.4) on a copy of the text PDF of `smokeText` (substitute
fonts off). Each line of `notemove.txt` is `key: value`:

* modes: a new note (context menu) opens in edit (`new`: mode, text state, the packed
  buttons); Return saves and shows view (`enter`); Return in view does nothing
  (`enter-view`); a double click in the text edits (`dblclick`); Ctrl+Return inserts a
  newline without saving (`newline`); Escape in edit discards and shows view (`escape`); Edit,
  typing and Save (`savebtn`); Edit, typing and a press on the page saves and closes
  (`clickaway`); a click on the icon opens in view (`reopen`), a double click on it edits
  (`icon-dblclick`), Escape twice closes (`esc-esc`);
* moving: a press on the icon and a drag of a few pixels is a click (`jitter`: not moved, the
  editor open); a drag of the icon moves the canvas items with the pointer under a move
  cursor (`dragging`) and on release moves the note by the distance dragged in page space
  (`moved`), as one undo step (`move-undo`, `move-redo`);
* a highlight's comment dragged away stays its comment, with a dashed leader line
  (`comment-moved`);
* Save (Overwrite) reads the marks back (`saved`); reopening the file from disk restores the
  note at its new place and the comment's moved icon, still the highlight's comment
  (`reopened`); the saved note, drawn by the renderer, dragged again: a canvas icon follows
  while dragging (`saved-dragging`), the page is rendered from the preview with the icon at
  the new place and paper at the old one (`saved-moved`); saved and reopened again it stays
  there (`saved-reopened`). -/
def smokeNoteMove (st : IO.Ref State) (dir : String) : IO Unit := do
  let file (name : String) : String := ((dir : System.FilePath) / name).toString
  let k := saveKit st
  let mut out : Array String := #[]
  discard <| run ["update"]
  let path := (← st.get).path.getD ""
  let .ok ix ← pageIndex st 0 | throw (IO.userError "no text index")
  let upd : IO Unit := discard <| run ["update"]
  let clock ← IO.mkRef ((← IO.monoMsNow) % 1000000000)
  -- Each click or drag starts 2 s after the previous one (never a double click unless meant).
  let tick : IO Nat := do
    clock.modify (· + 2000)
    clock.get
  let modeNow : IO String := do
    let m ← noteModeNow st
    if !m.isOpen then return "closed"
    return s!"{modeWord m} {← run [".note.t", "cget", "-state"]} [{← run ["pack", "slaves", ".note.b"]}]"
  let widget : IO String := inViewer noteShown
  let stored (id : Nat) : IO String := do
    return (((← st.get).marks.find? id).map (·.text)).getD "<gone>"
  let key (k : String) : IO Unit := do
    sendEvent ".note.t" s!"<{k}>"
    upd
  let iconBoxOf (id : Nat) : IO (Option Box) := do
    let s ← st.get
    let some bx := shownBox s | return none
    return (s.marks.find? id).bind (·.iconBox bx)
  let iconPos (id : Nat) : IO (String × String) := do
    settle st
    let some ib ← iconBoxOf id | throw (IO.userError s!"note {id} has no icon")
    let some p ← boxWindowPos st ib | throw (IO.userError "icon not shown")
    return p
  let clickWin (p : String × String) : IO Unit := do
    let t := toString (← tick)
    sendEvent ".c" "<ButtonPress-1>" ["-x", p.1, "-y", p.2, "-time", t]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p.1, "-y", p.2, "-time", t]
    upd
  let dblWin (p : String × String) : IO Unit := do
    let t ← tick
    for i in [0:2] do
      sendEvent ".c" "<ButtonPress-1>" ["-x", p.1, "-y", p.2, "-time", toString (t + 100 * i)]
      sendEvent ".c" "<ButtonRelease-1>" ["-x", p.1, "-y", p.2, "-time", toString (t + 100 * i + 20)]
    upd
  -- A press at `p`, motion in four steps to `p + (dx, dy)` pixels, and (when `release`) the
  -- release there; returns the end position.
  let dragWin (p : String × String) (dx dy : Int) (release : Bool := true) :
      IO (String × String) := do
    let t ← tick
    let (some x0, some y0) := (p.1.toInt?, p.2.toInt?) | return p
    sendEvent ".c" "<ButtonPress-1>" ["-x", p.1, "-y", p.2, "-time", toString t]
    for i in [1:5] do
      sendEvent ".c" "<Motion>" ["-x", toString (x0 + dx * i / 4), "-y", toString (y0 + dy * i / 4),
        "-state", "256", "-time", toString (t + 50 * i)]
    let e := (toString (x0 + dx), toString (y0 + dy))
    if release then
      sendEvent ".c" "<ButtonRelease-1>" ["-x", e.1, "-y", e.2, "-state", "256",
        "-time", toString (t + 300)]
    upd
    return e
  let releaseWin (p : String × String) : IO Unit := do
    let t ← tick
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p.1, "-y", p.2, "-state", "256", "-time", toString t]
    upd
  let pointOf (id : Nat) : IO (Option Pt) := do
    let some m := (← st.get).marks.find? id | return none
    match m.kind with
    | .note _ (.point p) => return some p
    | .note _ (.quads _ i) => return i
    | _ => return none
  let near (a b : Rat) : Bool := a - b ≤ 1 && b - a ≤ 1
  let zoom : IO Rat := return (← st.get).shownZoom
  -- A note fill pixel of the page image (renderer) inside icon box `ib`: below the text lines.
  let fillPx (ib : Box) : IO String := k.px ⟨ib.llx + 6, ib.lly + 5 / 2⟩
  let yellowish (px : String) : Bool :=
    match (px.splitOn " ").filterMap String.toNat? with
    | [r, g, b] => r > 200 && g > 200 && b < 200
    | _ => false
  let whiteish (px : String) : Bool :=
    match (px.splitOn " ").filterMap String.toNat? with
    | [r, g, b] => r > 240 && g > 240 && b > 240
    | _ => false
  let dragSel (q : String) : IO Unit := do
    let some (wa, wb) := (ix.hits (Select.normQuery q))[0]? | return
    let (some p0, some p1) := (← cellWindowPos st ix wa, ← cellWindowPos st ix (wb - 1)) | return
    let t ← tick
    sendEvent ".c" "<ButtonPress-1>" ["-x", p0.1, "-y", p0.2, "-time", toString t]
    sendEvent ".c" "<Motion>" ["-x", p1.1, "-y", p1.2, "-state", "256", "-time", toString (t + 50)]
    sendEvent ".c" "<ButtonRelease-1>" ["-x", p1.1, "-y", p1.2, "-state", "256",
      "-time", toString (t + 100)]
    upd
  -- 1. A new note at (300, 400): edit mode, Return saves and shows view.
  let some npos ← boxWindowPos st ⟨300, 400, 300, 400⟩ | throw (IO.userError "no page")
  sendEvent ".c" "<ButtonPress-3>" ["-x", npos.1, "-y", npos.2]
  discard <| run [Menu.popPath, "invoke", Menu.Cmd.addNote.label]
  upd
  let some nid := ((← st.get).marks.marks.toList.find? (·.isNote)).map (·.id)
    | throw (IO.userError "no note")
  out := out.push s!"new: {← modeNow}"
  discard <| run [".note.t", "insert", "end", "line one"]
  key "Key-Return"
  out := out.push s!"enter: {← modeNow} {← stored nid}"
  key "Key-Return"
  out := out.push s!"enter-view: {← modeNow} {← widget}"
  -- 2. A double click in the text edits; Ctrl+Return inserts a newline (nothing saved).
  let t ← tick
  for i in [0:2] do
    sendEvent ".note.t" "<ButtonPress-1>" ["-x", "30", "-y", "10", "-time", toString (t + 100 * i)]
    sendEvent ".note.t" "<ButtonRelease-1>" ["-x", "30", "-y", "10", "-time", toString (t + 100 * i + 20)]
  upd
  out := out.push s!"dblclick: {← modeNow}"
  discard <| run [".note.t", "mark", "set", "insert", "end"]
  key "Control-Key-Return"
  out := out.push s!"newline: {← modeNow} {((← widget).splitOn "\n").length} {← stored nid}"
  -- 3. Escape in edit discards the edits and shows view.
  key "Key-Escape"
  out := out.push s!"escape: {← modeNow} {← widget}"
  -- 4. Edit, typing, Save.
  discard <| run [".note.b.edit", "invoke"]
  discard <| run [".note.t", "insert", "end", " more"]
  discard <| run [".note.b.save", "invoke"]
  upd
  out := out.push s!"savebtn: {← modeNow} {← stored nid}"
  -- 5. Edit, typing, a press on the page (a click-away): saved and closed.
  discard <| run [".note.b.edit", "invoke"]
  discard <| run [".note.t", "insert", "end", "!"]
  let some away ← boxWindowPos st ⟨100, 300, 100, 300⟩ | throw (IO.userError "no page")
  clickWin away
  out := out.push s!"clickaway: {← modeNow} {← stored nid}"
  -- 6. A click on the icon opens view; a double click on it edits; Escape twice closes.
  clickWin (← iconPos nid)
  out := out.push s!"reopen: {← modeNow} {← widget}"
  discard <| run ["::safepdf::noteEv", "escape"]
  upd
  dblWin (← iconPos nid)
  out := out.push s!"icon-dblclick: {← modeNow}"
  key "Key-Escape"
  let m1 ← modeNow
  key "Key-Escape"
  out := out.push s!"esc-esc: {m1} {← modeNow}"
  -- 7. A press on the icon and 2 px of movement: a click (opens), nothing moved.
  let some pt0 ← pointOf nid | throw (IO.userError "no point")
  let hist0 := (← st.get).markHist.past.length
  let ip ← iconPos nid
  discard <| dragWin ip 1 1
  out := out.push s!"jitter: {(← pointOf nid) == some pt0} {← modeNow} {(← st.get).markHist.past.length == hist0}"
  discard <| run ["::safepdf::noteEv", "escape"]
  upd
  -- 8. A drag of 60 px right and 40 px down moves the note (one undo step).
  let ip ← iconPos nid
  let before ← run [".c", "bbox", s!"m{nid}"]
  let e ← dragWin ip 60 40 (release := false)
  let during ← run [".c", "bbox", s!"m{nid}"]
  let movedItems := match (before.splitOn " ").filterMap String.toInt?,
      (during.splitOn " ").filterMap String.toInt? with
    | [a, b, _, _], [c, d, _, _] => (c - a - 60).natAbs ≤ 3 && (d - b - 40).natAbs ≤ 3
    | _, _ => false
  out := out.push s!"dragging: {movedItems} {← run [".c", "cget", "-cursor"]} {(← pointOf nid) == some pt0}"
  releaseWin e
  let z ← zoom
  let some pt1 ← pointOf nid | throw (IO.userError "no point")
  out := out.push s!"moved: {near (pt1.x - pt0.x) (60 / z)} {near (pt1.y - pt0.y) (-40 / z)} {(← st.get).markHist.past.length - hist0} {(← st.get).markSel == some nid} {← modeNow} {(← k.status).startsWith "note moved"}"
  undoRedo st true
  out := out.push s!"move-undo: {(← pointOf nid) == some pt0}"
  undoRedo st false
  out := out.push s!"move-redo: {(← pointOf nid) == some pt1}"
  -- 9. A highlight's comment: dragged away it stays the comment, with a leader line.
  dragSel "world"
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.highlight.label]
  upd
  let some hid := (← st.get).markSel | throw (IO.userError "no highlight")
  discard <| run [".menubar.edit", "invoke", Menu.Cmd.addNote.label]
  upd
  let some cid := (← noteModeNow st).id? | throw (IO.userError "no comment")
  discard <| run [".note.t", "insert", "end", "On world"]
  key "Key-Return"
  key "Key-Escape"
  let commentOf : IO (Option Nat) := do
    let s ← st.get
    return ((s.marks.find? hid).bind s.marks.commentOf).map (·.id)
  let leaders0 ← tagCount "leader"
  discard <| dragWin (← iconPos cid) 80 (-50)
  let cm := (← st.get).marks.find? cid
  out := out.push s!"comment-moved: {(← commentOf) == some cid} {(cm.map (·.iconMoved)) == some true} {leaders0} {← tagCount "leader"} {(← k.status).startsWith "comment moved"}"
  let cIcon ← pointOf cid
  -- 10. Save (Overwrite): read back; reopen from disk.
  discard <| run ["set", "::safepdf::autoAnswer", "overwrite"]
  sendEvent ".c" "<Control-Key-s>"
  upd
  let placeOk (id : Nat) (p : Option Pt) : IO Bool := do
    let q ← pointOf id
    return match q, p with
      | some a, some b => Marks.nearPt a b || (near a.x b.x && near a.y b.y)
      | _, _ => false
  out := out.push s!"saved: {(← st.get).marks.dirty} {← placeOk nid (some pt1)} {← placeOk cid cIcon} {(← commentOf) == some cid}"
  openPath st path
  settle st
  let s ← st.get
  let notes := s.marks.marks.toList.filter (·.isNote)
  let plain := notes.find? fun m => !s.marks.isComment m
  let cmt := notes.find? fun m => s.marks.isComment m
  let hl := s.marks.marks.toList.find? (·.isHighlight)
  let nid2 := (plain.map (·.id)).getD 0
  let cid2 := (cmt.map (·.id)).getD 0
  out := out.push s!"reopened: {notes.length} {← placeOk nid2 (some pt1)} {← placeOk cid2 cIcon} {(cmt.map (·.iconMoved)) == some true} {((hl.bind s.marks.commentOf).map (·.id)) == cmt.map (·.id)} {s.marks.isSaved nid2}"
  -- 11. The saved note (drawn by the renderer) dragged 50 px down: a canvas icon follows;
  -- the preview renders it at its new place.
  let some ib0 ← iconBoxOf nid2 | throw (IO.userError "no saved icon")
  let items0 ← tagCount s!"m{nid2}"
  let px0 ← fillPx ib0
  let e ← dragWin (← iconPos nid2) 0 50 (release := false)
  out := out.push s!"saved-dragging: {items0} {decide ((← tagCount s!"m{nid2}") > 0)} {yellowish px0}"
  releaseWin e
  settle st
  let some ib1 ← iconBoxOf nid2 | throw (IO.userError "no saved icon")
  let z ← zoom
  let s ← st.get
  out := out.push s!"saved-moved: {near (ib0.lly - ib1.lly) (50 / z)} {s.marks.dirty} {s.previewing} {yellowish (← fillPx ib1)} {whiteish (← fillPx ib0)} {← tagCount s!"m{nid2}"}"
  let pt2 ← pointOf nid2
  sendEvent ".c" "<Control-Key-s>"
  upd
  openPath st path
  settle st
  let s ← st.get
  let plain := s.marks.marks.toList.find? fun m => m.isNote && !s.marks.isComment m
  let nid3 := (plain.map (·.id)).getD 0
  let ib3 ← iconBoxOf nid3
  let fill3 ← match ib3 with
    | some b => pure (yellowish (← fillPx b))
    | none => pure false
  out := out.push s!"saved-reopened: {← placeOk nid3 pt2} {fill3} {(← st.get).marks.dirty}"
  out := out.push "done"
  IO.FS.writeFile (file "notemove.txt") ("\n".intercalate out.toList ++ "\n")
  discard <| run ["destroy", "."]


end SafePdf.Shell.App.Viewer.Smoke
