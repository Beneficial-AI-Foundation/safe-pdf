import SafePdf.Core.Raster.Clip
import SafePdf.Core.Content.Interp
import SafePdf.Core.Raster.Glyph
import Tests.CFFText

/-!
# Clipping and path rendering suite (task 7.2c)

Plan.md §6 Phase 7 (clipping, anti-aliasing, compositing of path items), ISO 32000-2 §8.5.4.
The coverage bounds, buffer shape and work bound are theorems in
`SafePdf.Core.Raster.Clip`; this suite checks behaviour by evaluation:

* a rectangle clipped by a smaller rectangle paints exactly the smaller one;
* an even-odd clip with a hole leaves the hole unpainted (nonzero fills it);
* nested clips paint only the intersection;
* colours: gray 0.5 → 128 ± 1, RGB, naive CMYK, constant alpha 0.5 → half-way to white;
* the clip cache is hit by items sharing a clip list (and by a nested clip's parent);
* `Mask.inter` coverage ≤ both operands on overlapping circles (anti-aliased edges);
* a content stream run through the interpreter (`Content.interpBytes`) renders to the expected
  small image (y flip of the view transform; hairline placeholder stroke);
* `renderPaths` on a page with `/Rotate 90` swaps width and height;
* timing of 1000 filled rectangles under one shared clip on a 612 × 792 page (printed);
* the render work allowance (task 13.4b): 2,000 stacked clips stop inside the clip-mask
  recursion within the allowance plus one clip level and paint nothing; full-page fills stop
  after the item that spends the allowance, that item's fill is not rasterized when its own work
  exceeds what is left (13.36, as a clip level) and the later items are not painted; an allowance
  that covers the work changes nothing (same pixels, same steps as no limit); a stopped page of
  `Glyph.renderPageR` is marked `exceeded` and keeps its `4 · w · h` bytes, its open group
  composited.
* stroked text (task 13.51, `long-stroked-text`): one `1 Tr` run of 16,000 glyphs (`tiny.ttf`
  `A`, embedded, 700 pt, all on one spot) stops with the page marked `exceeded`, in seconds
  (printed; at most 4 s × `SAFEPDF_TIME_SCALE`), because the fill of its stroke outline is
  charged to the render work allowance; one stroked glyph and a 100-glyph run (modes 1 and 2)
  render complete and identical under the default allowance and a 10⁶ times larger one.
* outlines built against the room (task 13.54): a stroked zig-zag of 20,000 segments checked
  with no limit (`Stroke.strokeDPathC`) runs to the end with exactly `strokeDPath`'s edges, and
  with a room of 10⁶ it stops holding at most `room / S + 3·polyCap` edges; a `1 Tr` run of
  64,000 glyphs and a `0 Tr` run of 64,000 glyphs (its fill group cut by
  `Fill.fillEdgesCountedR`) stop with the page marked `exceeded` within 2 s ×
  `SAFEPDF_TIME_SCALE` (printed).

Set `SAFEPDF_PPM_DIR=<dir>` to also write the rendered test pages as PPM files there.
-/

namespace SafePdf.Tests.RasterClip

open SafePdf.Core
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Fill
open SafePdf.Core.Raster.Clip
open SafePdf.Core.Content (FillRule Clip ClipPath Color Comp DisplayItem DisplayList Path)

/-- A page-space point from integers. -/
def pt (x y : Int) : Content.Point := ⟨Content.Fixed.ofInt x, Content.Fixed.ofInt y⟩

/-- A closed polygon (one subpath). -/
def polySegs (pts : List (Int × Int)) : Array Content.Segment :=
  match pts with
  | [] => #[]
  | (x, y) :: rest =>
    (#[Content.Segment.moveTo (pt x y)] ++
      (rest.map fun (a, b) => Content.Segment.lineTo (pt a b)).toArray).push .closePath

/-- Rectangle `[x0, x1] × [y0, y1]`. -/
def rectP (x0 y0 x1 y1 : Int) : Path := ⟨polySegs [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]⟩

/-- A component `n / 100`. -/
def comp (n : Nat) : Comp :=
  Comp.ofFixed (Content.Fixed.div (Content.Fixed.ofInt n) (Content.Fixed.ofInt 100))

/-- Opaque fill item. -/
def fillI (p : Path) (c : Color) (clip : Clip := []) (rule : FillRule := .nonzero) :
    DisplayItem :=
  .fillPath p rule { color := c, alpha := Comp.one } clip

/-- Black. -/
def black : Color := .gray Comp.zero

/-- RGB of pixel `(x, y)`. -/
def px (img : Image) (x y : Nat) : Nat × Nat × Nat :=
  let i := 4 * (y * img.w + x)
  (getB img.data i, getB img.data (i + 1), getB img.data (i + 2))

/-- Number of pixels that are not pure white. -/
def inked (img : Image) : Nat := Id.run do
  let mut n := 0
  for y in [0:img.h] do
    for x in [0:img.w] do
      if px img x y != (255, 255, 255) then n := n + 1
  return n

/-- Write an RGBA image as a binary PPM (alpha dropped). -/
def writePpm (path : System.FilePath) (img : Image) : IO Unit := do
  let mut rgb := ByteArray.empty
  for i in [0:img.w * img.h] do
    rgb := rgb.push (UInt8.ofNat (getB img.data (4 * i)))
    rgb := rgb.push (UInt8.ofNat (getB img.data (4 * i + 1)))
    rgb := rgb.push (UInt8.ofNat (getB img.data (4 * i + 2)))
  IO.FS.writeBinFile path (s!"P6\n{img.w} {img.h}\n255\n".toUTF8 ++ rgb)

/-- A circle of radius `r` around `(cx, cy)` from 4 cubics. -/
def circleP (cx cy r : Int) : Path :=
  let k : Int := r * 5523 / 10000
  ⟨#[.moveTo (pt (cx + r) cy),
    .curveTo (pt (cx + r) (cy + k)) (pt (cx + k) (cy + r)) (pt cx (cy + r)),
    .curveTo (pt (cx - k) (cy + r)) (pt (cx - r) (cy + k)) (pt (cx - r) cy),
    .curveTo (pt (cx - r) (cy - k)) (pt (cx - k) (cy - r)) (pt cx (cy - r)),
    .curveTo (pt (cx + k) (cy - r)) (pt (cx + r) (cy - k)) (pt (cx + r) cy),
    .closePath]⟩

/-- A page with box `[0 0 w h]` and the given rotation. -/
def mkPage (w h : Nat) (rot : Doc.Rotation) : Doc.Page :=
  let r := Doc.Rect.ofCorners ⟨0, 0⟩ ⟨0, 0⟩ ⟨w, 0⟩ ⟨h, 0⟩
  { num := 1, gen := 0, mediaBox := r, mediaBoxDefaulted := false, cropBox := r, rotate := rot,
    resources := none, contents := none, cropBox_sub := Doc.Rect.sub_refl r }

/-- The adversarial page of task 13.51 (`long-stroked-text`): a Letter page showing one run of
`n` glyphs `A` of `tiny.ttf` (embedded `/FontFile2`), 700 pt, `Tc -420` (zero advance: every
glyph on the same spot) in render mode `mode`, stroked blue with a 2-unit line. -/
def longStrokedText (ttf : ByteArray) (n : Nat) (mode : Nat := 1) : ByteArray :=
  let c := s!"BT /F1 700 Tf -420 Tc {mode} Tr 2 w 0 0 1 RG 1 0 0 rg 100 100 Td (" ++
    String.ofList (List.replicate n 'A') ++ ") Tj ET"
  SafePdf.Tests.CFFText.doc
    "<< /Type /Font /Subtype /TrueType /BaseFont /SafePdfTiny /FirstChar 65 /LastChar 65 /Widths [600] /Encoding /WinAnsiEncoding /FontDescriptor 6 0 R >>"
    c [ "<< /Type /FontDescriptor /FontName /SafePdfTiny /Flags 32 /FontFile2 7 0 R >>",
        SafePdf.Tests.CFFText.strmObj "/Filter /ASCIIHexDecode" (SafePdf.Tests.CFFText.hex ttf) ]

/-- Page 1 of `b` rendered at zoom 1 with `limits` (`Glyph.renderDocPagePartial`). -/
def renderPartial (limits : Limits) (b : ByteArray) : Option Raster.Glyph.PageRender :=
  match Doc.openDoc limits b with
  | .ok d =>
    match d.pages.toList with
    | p :: _ =>
      match (Raster.Glyph.renderDocPagePartial limits d p 1 .r0 (Filter.Budget.init limits)).1 with
      | .ok r => some r
      | .error _ => none
    | [] => none
  | .error _ => none

/-- Multiplier for the wall-clock bound: `SAFEPDF_TIME_SCALE` (a whole number, default 1). -/
def timeScale : IO Nat := do
  match (← IO.getEnv "SAFEPDF_TIME_SCALE") with
  | some s => pure ((s.toNat?.getD 1).max 1)
  | none => pure 1

/-- Run the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut failures := 0
  let report := fun (msg : String) => IO.println s!"  FAIL raster-clip: {msg}"
  let idm := Aff.id
  let mut dumps : Array (String × Image) := #[]
  -- 1. Rectangle [2,18]² clipped by [5,10]²: exactly 25 black pixels.
  let i1 := renderItems {} idm 20 20 #[fillI (rectP 2 2 18 18) black [⟨rectP 5 5 10 10, .nonzero⟩]]
  dumps := dumps.push ("clip-rect", i1)
  if inked i1 != 25 || px i1 5 5 != (0, 0, 0) || px i1 9 9 != (0, 0, 0) then
    failures := failures + 1; report s!"clipped rectangle: {inked i1} inked"
  -- 2. Even-odd clip with a hole: outer [2,18]², inner [7,13]² in one path.
  let ring : Path := ⟨polySegs [(2, 2), (18, 2), (18, 18), (2, 18)] ++
    polySegs [(7, 7), (13, 7), (13, 13), (7, 13)]⟩
  let i2e := renderItems {} idm 20 20 #[fillI (rectP 0 0 20 20) black [⟨ring, .evenOdd⟩]]
  let i2n := renderItems {} idm 20 20 #[fillI (rectP 0 0 20 20) black [⟨ring, .nonzero⟩]]
  dumps := dumps.push ("clip-evenodd", i2e)
  if px i2e 10 10 != (255, 255, 255) || px i2e 4 4 != (0, 0, 0) || inked i2e != 256 - 36 then
    failures := failures + 1; report s!"even-odd hole: centre {px i2e 10 10}, inked {inked i2e}"
  if px i2n 10 10 != (0, 0, 0) || inked i2n != 256 then
    failures := failures + 1; report s!"nonzero ring: centre {px i2n 10 10}, inked {inked i2n}"
  -- 3. Nested clips: [0,12]² then [8,20]² → only [8,12]² (16 px).
  let nested : Clip := [⟨rectP 8 8 20 20, .nonzero⟩, ⟨rectP 0 0 12 12, .nonzero⟩]
  let i3 := renderItems {} idm 20 20 #[fillI (rectP 0 0 20 20) black nested]
  if inked i3 != 16 || px i3 8 8 != (0, 0, 0) || px i3 7 8 != (255, 255, 255) then
    failures := failures + 1; report s!"nested clips: {inked i3} inked"
  -- 4. Colours.
  let col := fun (c : Color) (a : Comp) =>
    px (renderItems {} idm 2 2 #[.fillPath (rectP 0 0 2 2) .nonzero { color := c, alpha := a } []]) 1 1
  let g := col (.gray (comp 50)) Comp.one
  if g.1 < 127 || g.1 > 129 || g.1 != g.2.1 || g.1 != g.2.2 then
    failures := failures + 1; report s!"gray 0.5 → {g}"
  if col (.rgb Comp.one Comp.zero Comp.zero) Comp.one != (255, 0, 0) then
    failures := failures + 1; report "rgb red"
  if col (.cmyk Comp.zero Comp.zero Comp.zero Comp.one) Comp.one != (0, 0, 0) ||
      col (.cmyk Comp.one Comp.zero Comp.zero Comp.zero) Comp.one != (0, 255, 255) then
    failures := failures + 1; report "cmyk"
  let a := col black (comp 50)
  if a.1 < 127 || a.1 > 129 then
    failures := failures + 1; report s!"alpha 0.5 black on white → {a}"
  if col (.pattern (Name.ofString "P0")) Comp.one != (128, 128, 128) then
    failures := failures + 1; report "pattern placeholder"
  -- 5. Cache: 3 items share a clip (2 hits); a nested clip reuses its parent (1 more hit).
  let c1 : Clip := [⟨rectP 1 1 15 15, .nonzero⟩]
  let c2 : Clip := ⟨rectP 3 3 9 9, .evenOdd⟩ :: c1
  let st := renderItemsCounted {} idm 20 20
    #[fillI (rectP 0 0 20 20) black c1, fillI (rectP 0 0 20 20) black c1,
      fillI (rectP 0 0 20 20) black c1, fillI (rectP 0 0 20 20) (.gray (comp 50)) c2]
  if st.cache.hits != 3 || st.cache.entries.length != 2 then
    failures := failures + 1
    report s!"cache: hits {st.cache.hits}, entries {st.cache.entries.length}"
  -- 6. Mask intersection ≤ operands on two overlapping circles (anti-aliased edges).
  let ma := (fillCounted {} idm (circleP 20 20 15) .nonzero ⟨0, 0, 50, 50⟩).1
  let mb := (fillCounted {} idm (circleP 30 25 15) .nonzero ⟨0, 0, 50, 50⟩).1
  let mi := ma.inter mb
  let mut bad := 0
  for y in [0:50] do
    for x in [0:50] do
      let v := (mi.get x y).toNat
      if v > (ma.get x y).toNat || v > (mb.get x y).toNat then bad := bad + 1
  if bad != 0 || mi.data.size != mi.w * mi.h || mi.total == 0 then
    failures := failures + 1; report s!"mask intersection: {bad} bad pixels"
  -- 7. Interpreter → display list → image. Page [0 0 8 8] at zoom 1: page y is flipped.
  -- Clip to the lower-left 4×4 page square, fill all red: device rows 4…7, cols 0…3.
  -- Then a blue hairline along page y = 1.5 (device row 6, whole width).
  let content := "q 0 0 4 4 re W n 1 0 0 rg 0 0 8 8 re f Q 0 0 1 RG 0 1.5 m 8 1.5 l S"
  let r := Content.interpBytes {} content.toUTF8
  let i7 := renderPaths (mkPage 8 8 .r0) 1 .r0 r.items
  dumps := dumps.push ("interp", i7)
  let W : Nat × Nat × Nat := (255, 255, 255)
  let R : Nat × Nat × Nat := (255, 0, 0)
  let B : Nat × Nat × Nat := (0, 0, 255)
  let expected : List (List (Nat × Nat × Nat)) :=
    [[W, W, W, W, W, W, W, W], [W, W, W, W, W, W, W, W], [W, W, W, W, W, W, W, W],
     [W, W, W, W, W, W, W, W], [R, R, R, R, W, W, W, W], [R, R, R, R, W, W, W, W],
     [B, B, B, B, B, B, B, B], [R, R, R, R, W, W, W, W]]
  let got := (List.range 8).map fun y => (List.range 8).map fun x => px i7 x y
  if i7.w != 8 || i7.h != 8 || got != expected then
    failures := failures + 1; report s!"interpreted page: {got}"
  -- 8. Rotation: a 30 × 10 page at /Rotate 90 renders 10 × 30, zoom 2 → 20 × 60.
  let i8 := renderPaths (mkPage 30 10 .r90) 2 .r0 #[fillI (rectP 0 0 5 5) black]
  if i8.w != 20 || i8.h != 60 || i8.data.size != 4 * 20 * 60 || inked i8 != 100 then
    failures := failures + 1; report s!"rotated page {i8.w}×{i8.h}, inked {inked i8}"
  -- 9. Timing: 1000 filled 10 × 10 rectangles under one shared clip, 612 × 792 page.
  let clip9 : Clip := [⟨circleP 306 396 280, .nonzero⟩]
  let items9 : DisplayList := (Array.range 1000).map fun k =>
    let x : Int := (k % 50 : Nat) * 12
    let y : Int := (k / 50 : Nat) * 39
    fillI (rectP x y (x + 10) (y + 10)) (.rgb (comp (k % 100)) (comp 30) (comp 60)) clip9
  let t0 ← IO.monoMsNow
  let st9 := renderItemsCounted {} (viewMatrix 1 .r0 ⟨0, 0, 612, 792⟩) 612 792 items9
  let n9 := st9.buf.size
  let t1 ← IO.monoMsNow
  IO.println s!"  raster-clip: 1000 rects under 1 clip on 612×792: {t1 - t0} ms (buffer {n9} bytes, cache hits {st9.cache.hits}, steps {st9.steps})"
  dumps := dumps.push ("rects1000", ⟨612, 792, st9.buf⟩)
  if st9.cache.hits != 999 then
    failures := failures + 1; report s!"timing page: cache hits {st9.cache.hits}"
  -- 10. Render work allowance (task 13.4b). 2,000 stacked identical clips on a 100 × 100 page,
  -- default allowance `max 2²⁰ (128 · 100 · 100)` = 1,280,000 steps: the clip-mask recursion stops inside the clip (work at most the
  -- allowance plus one clip level, `clipMaskC_steps_le_room`), the fill is not painted.
  let rc : Clip := (List.range 2000).map fun _ => ⟨rectP 0 0 100 100, .nonzero⟩
  let item10 := fillI (rectP 0 0 100 100) black rc
  let cfg10 : Config := {}
  let L10 := cfg10.renderAllowance 100 100
  let U10 := pathCost cfg10 100 100 (rectP 0 0 100 100)
  let st10 := renderItemsCounted cfg10 idm 100 100 #[item10]
  if L10 != 1280000 || !st10.over || st10.steps > L10 + U10 || st10.steps ≤ L10 ||
      st10.buf != (whiteBuf 100 100) then
    failures := failures + 1
    report s!"clip stack: steps {st10.steps}, allowance {L10}, unit {U10}, over {st10.over}"
  -- The same 2,000 clips under an allowance that covers them: painted, not over.
  let cost10 := (itemCost cfg10 100 100 item10)
  let st10b := renderItemsCountedAt (cost10 + 5) cfg10 idm 100 100 #[item10]
  let st10c := renderItemsCountedAt noLimit cfg10 idm 100 100 #[item10]
  if st10b.over || st10b.buf == whiteBuf 100 100 || st10b.buf != st10c.buf ||
      st10b.steps != st10c.steps then
    failures := failures + 1
    report s!"clip stack under a covering allowance: steps {st10b.steps} vs {st10c.steps}"
  -- 10 full-page fills of 50 × 50 (gray 1, …, 10): each costs `F` steps. With allowance `3 F + 1`
  -- the loop paints items 1-3; the fourth starts at `3 F ≤ L` with 1 step left, so its fill is
  -- counted (`F`, ending at `4 F > L`) but not rasterized (task 13.36: `Fill.fillEdgesCountedR`,
  -- the rule a clip level already followed); the loop stops there: the page shows the third
  -- gray, steps = 4 F ≤ L + F.
  let fills10 : DisplayList := (Array.range 10).map fun k =>
    fillI (rectP 0 0 50 50) (.gray (comp (10 * (k + 1)))) []
  let F10 := (renderItemsCountedAt noLimit cfg10 idm 50 50 #[fills10[0]!]).steps
  let stF := renderItemsCountedAt (3 * F10 + 1) cfg10 idm 50 50 fills10
  let stFall := renderItemsCountedAt noLimit cfg10 idm 50 50 fills10
  let imgF : Image := ⟨50, 50, stF.buf⟩
  let imgAll : Image := ⟨50, 50, stFall.buf⟩
  if !stF.over || stF.steps != 4 * F10 || px imgF 10 10 != (compByte (comp 30), compByte (comp 30), compByte (comp 30)) ||
      px imgAll 10 10 != (compByte (comp 100), compByte (comp 100), compByte (comp 100)) ||
      stFall.over || imgF.data.size != 4 * 50 * 50 then
    failures := failures + 1
    report s!"full-page fills: steps {stF.steps} (unit {F10}), over {stF.over}, px {px imgF 10 10}"
  -- 11. `Glyph.renderPageR` on a tiny page: an allowance of 0 stops after the first item (whose
  -- fill, with no room left, is counted but not rasterized: task 13.36); the open group is
  -- composited (the image keeps `4 · w · h` bytes, still white) and the page is `exceeded`;
  -- the default allowance renders the same items completely.
  let items11 : DisplayList := #[.groupBegin {}, fillI (rectP 0 0 8 8) black [], fillI (rectP 0 0 8 8) black [],
    .groupEnd]
  let pf11 : Raster.Glyph.PageFonts := { fonts := [], sources := [] }
  let r11a := Raster.Glyph.renderPageR (mkPage 8 8 .r0) 1 .r0 pf11 items11
  let r11b := Raster.Glyph.renderPageR (mkPage 8 8 .r0) 1 .r0 pf11 items11 { renderStepFloor := 0, renderStepFactor := 0 }
  if r11a.exceeded || r11b.exceeded != true || r11b.image.data.size != 4 * 8 * 8 ||
      px r11a.image 3 3 != (0, 0, 0) || px r11b.image 3 3 != (255, 255, 255) then
    failures := failures + 1
    report s!"renderPageR: exceeded {r11a.exceeded}/{r11b.exceeded}, px {px r11a.image 3 3}/{px r11b.image 3 3}"
  -- The work of a soft mask's items is charged to the page (task 13.4b): 2,000 stacked clips
  -- inside a soft mask spend the allowance (they are drawn into scratch buffers and discarded).
  let items12 : DisplayList := #[.softMask 0 { kind := .alpha } #[item10], fillI (rectP 0 0 100 100) black []]
  let r12 := Raster.Glyph.renderPageR (mkPage 100 100 .r0) 1 .r0 pf11 items12
  let r12b := Raster.Glyph.renderPageR (mkPage 100 100 .r0) 1 .r0 pf11
    (#[.softMask 0 { kind := .alpha } #[fillI (rectP 0 0 10 10) black []]])
  if r12.exceeded != true || r12b.exceeded || r12.image.data.size != 4 * 100 * 100 then
    failures := failures + 1
    report s!"soft mask work: exceeded {r12.exceeded} (stacked), {r12b.exceeded} (small)"
  -- 13. Stacked clips (task 13.4c). `clipEq` is `decide (a = b)` on equal, different and
  -- shared-tail lists; an equal list rebuilt cell by cell is a hit; a different clip of the same
  -- length is a miss.
  let sq : Nat → ClipPath := fun k => ⟨rectP (k % 5) 0 64 64, .nonzero⟩
  let shared : Clip := [sq 3, sq 2, sq 1]
  let copyOf : Clip → Clip := fun l => l.map fun cp => ⟨⟨cp.path.segs.map id⟩, cp.rule⟩
  if (clipEq shared shared).1 != true ||
      (clipEq (sq 4 :: shared) (sq 4 :: copyOf shared)).1 != true ||
      (clipEq (sq 4 :: shared) (sq 0 :: shared)).1 != false ||
      (clipEq shared shared.tail).1 != false || (clipEq [] []).1 != true ||
      (clipEq shared (sq 3 :: (copyOf shared).tail.reverse)).1 != false then
    failures := failures + 1; report "clipEq"
  let pg := 64
  let stackItems : Nat → Bool → DisplayList := fun n fresh => Id.run do
    let mut cl : Clip := []
    let mut out : DisplayList := #[]
    for k in [0:n] do
      cl := sq k :: (if fresh then copyOf cl else cl)
      out := out.push (fillI (rectP 0 0 4 4) black cl)
    return out
  let runS := fun (n : Nat) (fresh : Bool) =>
    renderItemsCountedAt noLimit {} idm pg pg (stackItems n fresh)
  let sA := runS 100 false
  let sF := runS 100 true
  -- sharing the tails or not: the same pixels, steps and hits
  if sA.buf != sF.buf || sA.steps != sF.steps || sA.cache.hits != sF.cache.hits || sA.cache.hits != 99 then
    failures := failures + 1
    report s!"stacked clips shared/fresh: steps {sA.steps}/{sF.steps}, hits {sA.cache.hits}/{sF.cache.hits}"
  -- the counted work is linear in the depth (the mask of cp :: rest is built from rest's)
  let steps := fun n => (runS n false).steps
  let (s1, s2, s4, s8) := (steps 100, steps 200, steps 400, steps 800)
  IO.println s!"  raster-clip: stacked clips with a fill each: steps n=100/200/400/800: {s1}/{s2}/{s4}/{s8}"
  if s2 * 10 > s1 * 21 || s4 * 10 > s2 * 21 || s8 * 10 > s4 * 21 then
    failures := failures + 1; report s!"stacked clips: steps not linear {s1}/{s2}/{s4}/{s8}"
  -- a stack of 2,000 clips and a second stack of the same depth, the same cells except the
  -- bottom one (an empty intersection), built apart (no shared cells): never confused
  let deep : Clip := (List.range 2000).foldl (fun cl k => sq k :: cl) []
  let deepB : Clip := deep.dropLast ++ [⟨rectP 0 0 3 3, .nonzero⟩]
  let big := rectP 0 0 64 64
  let da := renderItemsCountedAt noLimit {} idm pg pg #[fillI big black deep]
  let db := renderItemsCountedAt noLimit {} idm pg pg #[fillI big black deepB]
  let dd := renderItemsCountedAt noLimit {} idm pg pg #[fillI big black deep, fillI big black deepB]
  if da.buf == whiteBuf pg pg || db.buf != whiteBuf pg pg || dd.buf != da.buf ||
      dd.cache.hits != 0 || deep.length != deepB.length then
    failures := failures + 1
    report s!"deep stacks: hits {dd.cache.hits}, steps {da.steps}/{db.steps}/{dd.steps}"
  -- 14. Stroked text (task 13.51). Small runs render complete, the same under a 10⁶ times
  -- larger allowance (so the stroke is painted as before); the stroke is visible (blue pixels).
  let ttf ← IO.FS.readBinFile "Tests/fonts/tiny.ttf"
  let big : Limits := { renderStepFactor := 128000000 }
  for (n, mode) in [(1, 1), (100, 1), (100, 2)] do
    let b := longStrokedText ttf n mode
    match renderPartial {} b, renderPartial big b with
    | some r, some rb =>
      let blue := Id.run do
        let mut k := 0
        for y in [0:r.image.h] do
          for x in [0:r.image.w] do
            let (pr, _, pb) := px r.image x y
            if pr < 128 && pb > 200 then k := k + 1
        return k
      if r.exceeded || rb.exceeded || r.image.data != rb.image.data || blue == 0 then
        failures := failures + 1
        report s!"stroked text n={n} mode={mode}: exceeded {r.exceeded}/{rb.exceeded}, same {r.image.data == rb.image.data}, blue {blue}"
    | _, _ => failures := failures + 1; report s!"stroked text n={n} mode={mode}: no render"
  -- `long-stroked-text`: 16,000 stroked glyphs on one spot stop on the allowance (before task 13.51
  -- the page rendered `ok` in about 4.3 s at 72 dpi).
  let scale ← timeScale
  let bL := longStrokedText ttf 16000
  let t0 ← IO.monoMsNow
  let rL := renderPartial {} bL
  let ok := match rL with
    | some r => r.exceeded && r.image.data.size == 4 * 612 * 792
    | none => false
  let t1 ← IO.monoMsNow
  IO.println s!"  raster-clip: long-stroked-text (16,000 glyphs, 1 Tr) at 72 dpi: {t1 - t0} ms, exceeded {ok}"
  if !ok || t1 - t0 > 4000 * scale then
    failures := failures + 1
    report s!"long-stroked-text: exceeded {ok}, {t1 - t0} ms (bound {4000 * scale} ms)"
  -- 15. Outlines built against the room (task 13.54).
  let zz : DPath := (Array.range 20000).foldl (fun (d : DPath) j =>
      d.push (.lineTo ⟨256 * (6 + (j * 37 % 600 : Nat) : Int), 256 * (6 + (j * 53 % 780 : Nat) : Int)⟩))
    #[.moveTo ⟨256 * 6, 256 * 6⟩]
  let scfg : Config := {}
  let geo := Raster.Stroke.Geo.make (Raster.Stroke.userToSub Aff.id Content.Matrix.identity) 1 scfg
  let sline : Content.LineStyle := {}
  let swin : IRect := ⟨0, 0, 612, 792⟩
  let sfull := Raster.Stroke.strokeDPath scfg geo sline zz
  let sbig := Raster.Stroke.strokeDPathC scfg (.ofWin scfg noLimit swin) geo sline zz
  let ssmall := Raster.Stroke.strokeDPathC scfg (.ofWin scfg 1000000 swin) geo sline zz
  let held := 1000000 / scfg.samples + 3 * geo.pen.polyCap
  IO.println s!"  raster-clip: checked stroke of 20,000 segments: {sfull.size} edges; room 10⁶: stop {ssmall.stop}, {ssmall.es.size} held (bound {held})"
  if sbig.stop || sbig.es != sfull || !ssmall.stop || ssmall.es.size > held ||
      ssmall.es.size ≥ sfull.size then
    failures := failures + 1
    report s!"checked stroke: big stop {sbig.stop} same {sbig.es == sfull}, small stop {ssmall.stop} held {ssmall.es.size}"
  for (n, mode, label) in [(64000, 1, "1 Tr"), (64000, 0, "0 Tr")] do
    let bT := longStrokedText ttf n mode
    let t2 ← IO.monoMsNow
    let okT := match renderPartial {} bT with
      | some r => r.exceeded && r.image.data.size == 4 * 612 * 792
      | none => false
    let t3 ← IO.monoMsNow
    IO.println s!"  raster-clip: {n} glyphs ({label}) at 72 dpi: {t3 - t2} ms, exceeded {okT}"
    if !okT || t3 - t2 > 2000 * scale then
      failures := failures + 1
      report s!"{n} glyphs ({label}): exceeded {okT}, {t3 - t2} ms (bound {2000 * scale} ms)"
  if let some dir ← IO.getEnv "SAFEPDF_PPM_DIR" then
    IO.FS.createDirAll dir
    for (name, img) in dumps do
      writePpm (System.FilePath.mk dir / s!"{name}.ppm") img
  return failures

end SafePdf.Tests.RasterClip
