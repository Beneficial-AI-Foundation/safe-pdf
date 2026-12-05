import SafePdf.Core.Raster.Transparency

/-!
# Fast transparency vs. the 7.3c reference (task 7.2g)

Plan.md §6 Phase 7 (transparency; M7 speed criterion). Task 7.2g restricts every layer's
combine pass to its dirty rectangle (the union of the bounds of what was painted into it,
`Painter.bound`, `Clip.itemBound`), gives item layers a reused, partially initialised scratch
buffer, and rewrites the per-pixel loops (`combineFast`, `lumLoop`, `alphaLoop`, `fillBuf`,
`solidBuf`). The 7.3c driver is kept as `Transparency.renderTxSpec`. This suite checks, on
pseudo-random inputs (fixed seed), that the bytes are identical:

* `combineFast` vs `combine`: random buffers (backdrop and layer equal on about half of the
  pixels), rectangles (also empty or off-page), alphas (also 0, 255 and > 255), all 16 blend
  modes, masks (also short) — 3000 cases;
* `renderTx` (with `Clip.itemBound` bounds, and without bounds) vs `renderTxSpec` on random
  scenes of 1–24 × 1–24 pixel pages: opaque and translucent fills with anti-aliased edges and
  clips, strokes, all blend modes, soft-mask references, groups (alpha, blend, soft mask;
  nested up to 11 deep, beyond `maxLayerDepth`; sometimes unbalanced; a third of them knockout
  groups, task 7.3i), soft-mask definitions (luminosity with a backdrop colour, alpha; nested)
  — 1500 scenes;
* task 7.9: every pixel of 1500 random strokes (widths 0–12 px, skewed CTMs, caps, joins,
  miter limits 1–30, dashes, curves) lies inside `Clip.strokeBound`; 1000 strokes through a
  stroke geometry table built from a translated copy of their style (`Stroke.strokePathT`)
  give `Stroke.strokePath`'s mask; `renderTx` vs
  `renderTxSpec` on 300 scenes of knockout groups with wide strokes on pages of up to 96 × 96
  pixels (lazy knockout frames `Transparency.knockL`, item bounds smaller than the page).
* task 13.19: the 64-bit fixed-point paths against the exact definitions (section below);
* task 13.20: `Geom.qmulW`/`qaddW` against `Rat.mul`/`Rat.add` (100,000 pairs at the `small31`
  edges), `Aff.mul` (compiled as `Aff.mulW`) against the product spelled out in `Rat` (100,000),
  `Stroke.rdiv36f` against `roundDivI` (100,000 operand triples at the guard edges, ties
  included), and 20,000 plot-like chords `mkSeg` vs `mkSegExact` and `mkSegSpec`.
-/

namespace SafePdf.Tests.RasterTxFast

open SafePdf.Core
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Fill
open SafePdf.Core.Raster.Clip
open SafePdf.Core.Raster.Transparency
open SafePdf.Core.Raster.Stroke (Geo SegG mkSeg mkSegW mkSegExact mkSegSpec rdiv36f rfitf sgnI)
open SafePdf.Core.Content (FillRule Clip Color Comp DisplayItem Path BlendMode GroupInfo
  SoftMaskInfo FillStyle StrokeStyle)

/-- Linear congruential generator step (Knuth's MMIX constants, 64 bits). -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A pseudo-random number in `[0, n)` and the next state. -/
def rand (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let s := next s
  (if n = 0 then 0 else (s >>> 33).toNat % n, s)

/-- A pseudo-random integer in `[lo, hi]`. -/
def randI (s : UInt64) (lo hi : Int) : Int × UInt64 :=
  let (k, s) := rand s (hi - lo + 1).toNat
  (lo + k, s)

/-- `n` random bytes. -/
def randBytes (n : Nat) (s : UInt64) : ByteArray × UInt64 := Id.run do
  let mut s := s
  let mut out := ByteArray.empty
  for _ in [0:n] do
    let (b, s') := rand s 256
    s := s'
    out := out.push b.toUInt8
  return (out, s)

/-- All blend modes. -/
def modes : Array BlendMode :=
  #[.normal, .multiply, .screen, .overlay, .darken, .lighten, .colorDodge, .colorBurn,
    .hardLight, .softLight, .difference, .exclusion, .hue, .saturation, .color, .luminosity]

/-- A random blend mode (half of the time `Normal`). -/
def randMode (s : UInt64) : BlendMode × UInt64 :=
  let (k, s) := rand s 2
  if k = 0 then (.normal, s) else
  let (i, s) := rand s modes.size
  (modes[i]?.getD .normal, s)

/-! ## `combineFast` vs `combine` -/

/-- One `combine` comparison: `none` if equal, else a description. -/
def combineCase (s : UInt64) : Option String × UInt64 := Id.run do
  let (W, s) := rand s 16; let W := W + 1
  let (H, s) := rand s 16; let H := H + 1
  let (back, s) := randBytes (4 * W * H) s
  let (cur0, s) := randBytes (4 * W * H) s
  -- the layer equals the backdrop on about half of the pixels
  let mut cur := cur0
  let mut st := s
  for i in [0:W * H] do
    let (k, s') := rand st 2
    st := s'
    if k = 0 then
      for c in [0:4] do
        cur := setB cur (4 * i + c) (back[4 * i + c]?.getD 0)
  let s := st
  let (x0, s) := randI s (-3) (W + 2)
  let (y0, s) := randI s (-3) (H + 2)
  let (x1, s) := randI s (-3) (W + 3)
  let (y1, s) := randI s (-3) (H + 3)
  let (ak, s) := rand s 5
  let (av, s) := rand s 256
  let alpha := if ak = 0 then 0 else if ak = 1 then 255 else if ak = 2 then 300 else av
  let (m, s) := randMode s
  let (mk, s) := rand s 3
  let (short, s) := rand s 4
  let (mbytes, s) := randBytes (if short = 0 then W * H / 2 else W * H) s
  let fx : Fx := { alpha, blend := m, mask := if mk = 0 then none else some mbytes }
  let r : IRect := ⟨x0, y0, x1, y1⟩
  if combineFast W H r back cur fx == combine W H r back cur fx then (none, s)
  else (some s!"combine W={W} H={H} rect={repr r} alpha={alpha} mode={repr m}", s)

/-! ## Driver: `renderTx` vs `renderTxSpec` -/

/-- Renderer state. -/
structure TS where
  /-- Path renderer state. -/
  rs : Raster.Clip.RState
  /-- Transparency state. -/
  tx : TxState := {}

/-- The painter (page coordinates are device pixels); with `Clip.itemBound` bounds when
`bounded`. -/
def painter (W H : Nat) (bounded : Bool) : Painter TS where
  buf := (·.rs.buf)
  setBuf := fun s b => { s with rs := { s.rs with buf := b } }
  tx := (·.tx)
  setTx := fun s t => { s with tx := t }
  paint := fun s it => { s with rs := renderItem {} Aff.id W H defaultStroke s.rs it }
  bound := fun it => if bounded then some (itemBound {} Aff.id W H it) else none

/-- The page through the fast driver. -/
def renderFast (W H : Nat) (bounded : Bool) (items : Array DisplayItem) : ByteArray :=
  (items.foldl (renderTx (painter W H bounded) W H maxMaskDepth)
    { rs := { buf := whiteBuf W H } }).rs.buf

/-- The page through the reference driver. -/
def renderSpec (W H : Nat) (items : Array DisplayItem) : ByteArray :=
  (items.foldl (renderTxSpec (painter W H false) W H maxMaskDepth)
    { rs := { buf := whiteBuf W H } }).rs.buf

/-- A page-space point from thousandths of a pixel. -/
def ptm (x y : Int) : Content.Point := ⟨Content.Fixed.clamp (x * 1000), Content.Fixed.clamp (y * 1000)⟩

/-- A component `n / 100`. -/
def comp (n : Nat) : Comp :=
  Comp.ofFixed (Content.Fixed.div (Content.Fixed.ofInt n) (Content.Fixed.ofInt 100))

/-- A random polygon (rectangle or triangle, fractional coordinates) around a `W × H` page. -/
def randPath (W H : Nat) (s : UInt64) : Path × UInt64 :=
  let (x0, s) := randI s (-3000) (W * 1000 + 2000)
  let (y0, s) := randI s (-3000) (H * 1000 + 2000)
  let (w, s) := rand s (W * 700 + 2000)
  let (h, s) := rand s (H * 700 + 2000)
  let (tri, s) := rand s 3
  if tri = 0 then
    (⟨#[.moveTo (ptm x0 y0), .lineTo (ptm (x0 + w) (y0 + h / 3)), .lineTo (ptm (x0 + w / 2) (y0 + h)),
      .closePath]⟩, s)
  else
    (⟨#[.moveTo (ptm x0 y0), .lineTo (ptm (x0 + w) y0), .lineTo (ptm (x0 + w) (y0 + h)),
      .lineTo (ptm x0 (y0 + h)), .closePath]⟩, s)

/-- A random colour. -/
def randColor (s : UInt64) : Color × UInt64 :=
  let (k, s) := rand s 3
  let (r, s) := rand s 101
  let (g, s) := rand s 101
  let (b, s) := rand s 101
  if k = 0 then (.gray (comp r), s) else (.rgb (comp r) (comp g) (comp b), s)

/-- A random opacity: 1 (half of the time), 0.5, or random. -/
def randAlpha (s : UInt64) : Comp × UInt64 :=
  let (k, s) := rand s 4
  let (v, s) := rand s 101
  if k ≤ 1 then (Comp.one, s) else if k = 2 then (comp 50, s) else (comp v, s)

/-- A random soft-mask reference (mostly none). -/
def randSmask (s : UInt64) : Option Nat × UInt64 :=
  let (k, s) := rand s 5
  let (id, s) := rand s 4
  (if k = 0 then some id else none, s)

/-- A random painting item: fill (mostly) or stroke, sometimes clipped. -/
def randPaint (W H : Nat) (s : UInt64) : DisplayItem × UInt64 :=
  let (p, s) := randPath W H s
  let (color, s) := randColor s
  let (alpha, s) := randAlpha s
  let (blend, s) := randMode s
  let (smask, s) := randSmask s
  let (ck, s) := rand s 4
  let (cp, s) := randPath W H s
  let clip : Clip := if ck = 0 then [⟨cp, .nonzero⟩] else []
  let (k, s) := rand s 6
  if k = 0 then
    let lw : Content.Fixed := Content.Fixed.clamp 1500000
    let st : StrokeStyle :=
      { color := color, alpha := alpha, blend := blend, smask := smask, line := { width := lw },
        ctm := Content.Matrix.identity }
    (.strokePath p st clip, s)
  else (.fillPath p .nonzero { color, alpha, blend, smask } clip, s)

/-- A random scene of about `n` items; `fuel` bounds soft-mask nesting. -/
partial def randScene (W H : Nat) (fuel n : Nat) (s : UInt64) : Array DisplayItem × UInt64 := Id.run do
  let mut s := s
  let mut out : Array DisplayItem := #[]
  let mut depth := 0
  for _ in [0:n] do
    let (k, s1) := rand s 12
    s := s1
    if k ≤ 1 && depth < 11 then
      let (alpha, s1) := randAlpha s
      let (blend, s1) := randMode s1
      let (smask, s1) := randSmask s1
      let (ko, s1) := rand s1 3
      s := s1
      out := out.push (.groupBegin { alpha, blend, smask, knockout := ko = 0 })
      depth := depth + 1
    else if k = 2 then
      if depth > 0 then
        out := out.push .groupEnd
        depth := depth - 1
      else
        let (u, s1) := rand s 5
        s := s1
        if u = 0 then out := out.push .groupEnd
    else if k = 3 && fuel > 0 then
      let (id, s1) := rand s 4
      let (kind, s1) := rand s1 2
      let (bc, s1) := randColor s1
      let (m, s1) := rand s1 6
      let (items, s1) := randScene W H (fuel - 1) (m + 1) s1
      s := s1
      let info : SoftMaskInfo := { kind := if kind = 0 then .luminosity else .alpha, backdrop := bc }
      out := out.push (.softMask id info items)
    else
      let (it, s1) := randPaint W H s
      s := s1
      out := out.push it
  -- close the open groups (usually)
  let (u, s1) := rand s 4
  s := s1
  if u ≠ 0 then
    for _ in [0:depth] do out := out.push .groupEnd
  return (out, s)

/-- One scene comparison: `none` if equal, else a description; and whether the scene paints
inside a layer. -/
def sceneCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (W, s) := rand s 24; let W := W + 1
  let (H, s) := rand s 24; let H := H + 1
  let (n, s) := rand s 14
  let (items, s) := randScene W H 2 (n + 1) s
  let spec := renderSpec W H items
  let fast := renderFast W H true items
  let slow := renderFast W H false items
  let layered := items.any fun it => match it with
    | .groupBegin _ | .softMask .. => true
    | .fillPath _ _ st _ => st.blend != .normal || st.smask.isSome
    | _ => false
  if fast == spec && slow == spec then (none, layered, s)
  else (some s!"scene W={W} H={H} items={items.size} bounded-equal={fast == spec} unbounded-equal={slow == spec}",
    layered, s)

/-! ## Stroke bounds and lazy knockout frames (task 7.9) -/

/-- A random open or closed polyline (2–7 points, any turn, sometimes a curve) over a `W × H`
page. -/
def randLine (W H : Nat) (s : UInt64) : Path × UInt64 := Id.run do
  let (n, s1) := rand s 6
  let (x, s1) := randI s1 0 (W * 1000)
  let (y, s1) := randI s1 0 (H * 1000)
  let mut s := s1
  let mut segs : Array Content.Segment := #[.moveTo (ptm x y)]
  for _ in [0:n + 1] do
    let (k, s1) := rand s 5
    let (x, s1) := randI s1 0 (W * 1000)
    let (y, s1) := randI s1 0 (H * 1000)
    let (cx, s1) := randI s1 0 (W * 1000)
    let (cy, s1) := randI s1 0 (H * 1000)
    s := s1
    segs := segs.push (if k = 0 then .curveTo (ptm cx cy) (ptm x y) (ptm x y) else .lineTo (ptm x y))
  let (c, s1) := rand s 3
  s := s1
  if c = 0 then segs := segs.push .closePath
  return (⟨segs⟩, s)

/-- A random stroke style: width 0–12 px, CTM scaled 0.2–3 and skewed (its translation never
matters), caps, joins, miter limits 1–30, sometimes dashed. -/
def randLineStyle (s : UInt64) : StrokeStyle × UInt64 :=
  let (w, s) := rand s 12001
  let (a, s) := randI s 200 3000
  let (d, s) := randI s 200 3000
  let (b, s) := randI s (-1500) 1500
  let (c, s) := randI s (-1500) 1500
  let (cap, s) := rand s 3
  let (join, s) := rand s 3
  let (ml, s) := randI s 1000 30000
  let (dk, s) := rand s 4
  let (dl, s) := randI s 500 6000
  let (color, s) := randColor s
  let (alpha, s) := randAlpha s
  let fx := fun (v : Int) => Content.Fixed.clamp (v * 1000)
  let line : Content.LineStyle :=
    { width := fx w, miterLimit := fx ml,
      cap := if cap = 0 then .butt else if cap = 1 then .round else .square,
      join := if join = 0 then .miter else if join = 1 then .round else .bevel,
      dash := if dk = 0 then { array := [fx dl, fx (dl / 2)] } else {} }
  ({ color, alpha, line, ctm := ⟨fx a, fx b, fx c, fx d, fx 17, fx (-5)⟩ }, s)

/-- One stroke: every pixel the stroker covers lies inside `Clip.strokeBound`. -/
def strokeBoundCase (s : UInt64) : Option String × UInt64 :=
  let W := 120
  let H := 100
  let (p, s) := randLine W H s
  let (st, s) := randLineStyle s
  let mk := Raster.Stroke.strokePath Aff.id p st (pageRect W H) {}
  let b := strokeBound {} Aff.id p st
  let out := (List.range mk.h).any fun j => (List.range mk.w).any fun i =>
    let x : Int := mk.x0 + i
    let y : Int := mk.y0 + j
    mk.get x y ≠ 0 && !(b.x0 ≤ x && x < b.x1 && b.y0 ≤ y && y < b.y1)
  if out then (some s!"stroke outside its bound: {repr st.line} bound {repr b}", s) else (none, s)

/-- A random scene for the lazy knockout frames: knockout groups (some translucent, some
nested, some unbalanced) of translucent and opaque wide strokes and fills on a page of up to
96 × 96 pixels, so that item bounds are much smaller than the page. -/
def randKScene (W H : Nat) (n : Nat) (s : UInt64) : Array DisplayItem × UInt64 := Id.run do
  let mut s := s
  let mut out : Array DisplayItem := #[]
  let mut depth := 0
  for _ in [0:n] do
    let (k, s1) := rand s 10
    s := s1
    if k ≤ 1 && depth < 6 then
      let (alpha, s1) := randAlpha s
      let (ko, s1) := rand s1 4
      s := s1
      out := out.push (.groupBegin { alpha, knockout := ko ≠ 0 })
      depth := depth + 1
    else if k = 2 && depth > 0 then
      out := out.push .groupEnd
      depth := depth - 1
    else if k ≤ 5 then
      let (p, s1) := randLine W H s
      let (st, s1) := randLineStyle s1
      let (ck, s1) := rand s1 4
      let (cp, s1) := randPath W H s1
      s := s1
      out := out.push (.strokePath p st (if ck = 0 then [⟨cp, .nonzero⟩] else []))
    else
      let (it, s1) := randPaint W H s
      s := s1
      out := out.push it
  for _ in [0:depth] do out := out.push .groupEnd
  return (out, s)

/-- One lazy-knockout scene: the fast driver (with bounds) equals the reference driver. -/
def kSceneCase (s : UInt64) : Option String × UInt64 :=
  let (W, s) := rand s 72; let W := W + 25
  let (H, s) := rand s 72; let H := H + 25
  let (n, s) := rand s 40
  let (items, s) := randKScene W H (n + 1) s
  if renderFast W H true items == renderSpec W H items then (none, s)
  else (some s!"knockout scene W={W} H={H} items={items.size}", s)

/-- Masks with the same rectangle and bytes. -/
def sameMask (a b : Mask) : Bool := a.x0 == b.x0 && a.y0 == b.y0 && a.w == b.w && a.h == b.h && a.data == b.data

/-- One stroke through a geometry table (`Stroke.strokePathT`) made from a translated copy of
its style and another style: the mask of `Stroke.strokePath`. -/
def geoTableCase (s : UInt64) : Option String × UInt64 :=
  let (p, s) := randLine 120 100 s
  let (st, s) := randLineStyle s
  let (other, s) := randLineStyle s
  let (dx, s) := randI s (-50000) 50000
  let moved : StrokeStyle :=
    { st with ctm := { st.ctm with e := Content.Fixed.clamp (dx * 1000), f := Content.Fixed.clamp (-dx * 300) } }
  let t : Raster.Stroke.GeoTable := ((({ view := Aff.id, cfg := {} } : Raster.Stroke.GeoTable).add other).add moved)
  let a := Raster.Stroke.strokePathT t Aff.id p st (pageRect 120 100) {}
  let b := Raster.Stroke.strokePath Aff.id p st (pageRect 120 100) {}
  if sameMask a b then (none, s) else (some s!"geometry table: {repr st.line}", s)

/-! ## Task 13.19: 64-bit fixed-point paths vs the exact definitions

The `@[csimp]` lemmas of task 13.19 make compiled code call `Fixed.mulW`, `Fixed.divW`, `Matrix.applyW`,
`Matrix.mulW`, `Fixed.clampW`, `Fixed.ofDecimalW`, `IAff.ofAffW?`, `toSubW`, `bezAtW` and
`cubicFDW`. Their equalities are proved
(`SafePdf.Spec.FixedFast.compiled_eq_exact`); this section checks the compiled code against
references spelled out with the exact operations (`roundDiv`, `roundDivI`, `bezNum`, `Nat ^`,
`Nat.lcm`, `Int` products, which no `csimp` lemma touches; the saturation in `ofScaled2` runs
as `clampW`, itself checked against `max`/`min`) on random operands concentrated at the guard
edges (`|raw| = 2³¹ − 1`, just outside, the `Fixed` bound `10¹⁸`, zero). -/

/-- A random raw `Fixed` value, concentrated at the edges of the 64-bit guards. -/
def randRaw (s : UInt64) : Int × UInt64 :=
  let (k, s) := rand s 8
  let (sg, s) := rand s 2
  let neg := fun (v : Int) => if sg = 0 then v else -v
  match k with
  | 0 => randI s (-2147483647) 2147483647
  | 1 => let (d, s) := rand s 1000; (neg (2147483647 - d), s)
  | 2 => let (d, s) := rand s 1000; (neg (2147483648 + d), s)
  | 3 => randI s (-10000000) 10000000
  | 4 =>
    let (hi, s) := rand s 1000000000
    let (lo, s) := rand s 1000000000
    (neg (Int.ofNat (hi * 1000000000 + lo)), s)
  | 5 => let (d, s) := rand s 1000; (neg (1000000000000000000 - d), s)
  | 6 => let (d, s) := rand s 5; (neg d, s)
  | _ => randI s (-800000000) 800000000

/-- A random `Fixed` (`randRaw`, saturated). -/
def randFixed (s : UInt64) : Content.Fixed × UInt64 :=
  let (r, s) := randRaw s
  (Content.Fixed.clamp r, s)

/-- A random `Content.Matrix`. -/
def randMatrix (s : UInt64) : Content.Matrix × UInt64 :=
  let (a, s) := randFixed s
  let (b, s) := randFixed s
  let (c, s) := randFixed s
  let (d, s) := randFixed s
  let (e, s) := randFixed s
  let (f, s) := randFixed s
  (⟨a, b, c, d, e, f⟩, s)

/-- Reference for `Matrix.apply`: the exact formula. -/
def applyRef (m : Content.Matrix) (p : Content.Point) : Content.Point :=
  ⟨Content.Fixed.ofScaled2 (p.x.raw * m.a.raw + p.y.raw * m.c.raw + m.e.raw * Content.fixedScale),
    Content.Fixed.ofScaled2 (p.x.raw * m.b.raw + p.y.raw * m.d.raw + m.f.raw * Content.fixedScale)⟩

/-- Reference for `Matrix.mul`: the exact formula. -/
def mulRef (m n : Content.Matrix) : Content.Matrix :=
  ⟨Content.Fixed.ofScaled2 (m.a.raw * n.a.raw + m.b.raw * n.c.raw),
    Content.Fixed.ofScaled2 (m.a.raw * n.b.raw + m.b.raw * n.d.raw),
    Content.Fixed.ofScaled2 (m.c.raw * n.a.raw + m.d.raw * n.c.raw),
    Content.Fixed.ofScaled2 (m.c.raw * n.b.raw + m.d.raw * n.d.raw),
    Content.Fixed.ofScaled2 (m.e.raw * n.a.raw + m.f.raw * n.c.raw + n.e.raw * Content.fixedScale),
    Content.Fixed.ofScaled2 (m.e.raw * n.b.raw + m.f.raw * n.d.raw + n.f.raw * Content.fixedScale)⟩

/-- Reference for `Fixed.div`: the exact formula. -/
def divRef (x y : Content.Fixed) : Content.Fixed :=
  if y.raw = 0 then Content.Fixed.zero
  else if 0 < y.raw then Content.Fixed.clamp (Content.roundDiv (x.raw * Content.fixedScale) y.raw)
  else Content.Fixed.clamp (Content.roundDiv (-(x.raw * Content.fixedScale)) (-y.raw))

/-- One `Fixed.mul` / `Fixed.div` / `Matrix.apply` / `Matrix.mul` comparison; also reports whether
`Fixed.mul` took the 64-bit branch. -/
def fixedCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (x, s) := randFixed s
  let (y, s) := randFixed s
  let (m, s) := randMatrix s
  let (n, s) := randMatrix s
  let p : Content.Point := ⟨x, y⟩
  let fast := Content.fits31 x.raw && Content.fits31 y.raw
  if Content.Fixed.mul x y != Content.Fixed.ofScaled2 (x.raw * y.raw) then
    (some s!"Fixed.mul {x.raw} {y.raw}", fast, s)
  else if Content.Fixed.mulW x y != Content.Fixed.ofScaled2 (x.raw * y.raw) then
    (some s!"Fixed.mulW {x.raw} {y.raw}", fast, s)
  else if Content.Fixed.div x y != divRef x y then
    (some s!"Fixed.div {x.raw} {y.raw}", fast, s)
  else if Content.Fixed.div x n.a != divRef x n.a then
    (some s!"Fixed.div {x.raw} {n.a.raw}", fast, s)
  else if Content.Matrix.apply m p != applyRef m p then
    (some s!"Matrix.apply {repr m} {repr p}", fast, s)
  else if Content.Matrix.mul m n != mulRef m n then
    (some s!"Matrix.mul {repr m} {repr n}", fast, s)
  else (none, fast, s)

/-- Reference for `Fixed.clamp` (raw value): saturation to `±10¹⁸`. -/
def clampRef (r : Int) : Int := max (-Content.fixedMaxRaw) (min Content.fixedMaxRaw r)

/-- One `Fixed.clamp` / `Fixed.ofDecimal` comparison (references with `Nat ^` and `max`/`min`). -/
def decCase (s : UInt64) : Option String × UInt64 :=
  let (r, s) := randRaw s
  let (big, s) := rand s 4
  let r := if big = 0 then r * 1000003 else r
  let (scale, s) := rand s 10
  let d : Decimal := ⟨r, scale⟩
  let v : Int := if scale ≤ 6 then r * ((10 ^ (6 - scale) : Nat) : Int)
    else Content.roundDiv r ((10 ^ (scale - 6) : Nat) : Int)
  if (Content.Fixed.clamp r).raw != clampRef r then (some s!"clamp {r}", s)
  else if (Content.Fixed.ofDecimal d).raw != clampRef v then (some s!"ofDecimal {repr d}", s)
  else (none, s)

/-- A random matrix whose raws all pass `fits31` (so `applyW`/`mulW` take the 64-bit branch),
two thirds of them at the edge `±(2³¹ − 1)`. -/
def randSmallMatrix (s : UInt64) : Content.Matrix × UInt64 :=
  let g := fun (s : UInt64) =>
    let (k, s) := rand s 3
    let (v, s) := if k = 0 then (let (d, s) := rand s 1000; (2147483647 - (d : Int), s))
      else if k = 1 then (let (d, s) := rand s 1000; (-2147483647 + (d : Int), s))
      else randI s (-2147483647) 2147483647
    (Content.Fixed.clamp v, s)
  let (a, s) := g s
  let (b, s) := g s
  let (c, s) := g s
  let (d, s) := g s
  let (e, s) := g s
  let (f, s) := g s
  (⟨a, b, c, d, e, f⟩, s)

/-- `Matrix.apply`/`Matrix.mul` with every operand inside the guard, mostly at its edge. -/
def fixedEdgeCase (s : UInt64) : Option String × UInt64 :=
  let (m, s) := randSmallMatrix s
  let (n, s) := randSmallMatrix s
  let p : Content.Point := ⟨n.a, n.b⟩
  if Content.Matrix.apply m p != applyRef m p then (some s!"edge apply {repr m} {repr p}", s)
  else if Content.Matrix.mul m n != mulRef m n then (some s!"edge mul {repr m} {repr n}", s)
  else (none, s)

/-- Reference for `IAff.ofAff?`: the exact definition, spelled out (`Nat.lcm`, `Int` products),
as the list of fields. -/
def ofAffRef (m : Aff) : Option (List Int64) :=
  let dm : Nat := Nat.lcm m.a.den (Nat.lcm m.b.den (Nat.lcm m.c.den (Nat.lcm m.d.den
    (Nat.lcm m.e.den m.f.den))))
  let sc := fun (q : Rat) => q.num * ((dm / q.den : Nat) : Int)
  let a := sc m.a
  let b := sc m.b
  let c := sc m.c
  let d := sc m.d
  let e := sc m.e
  let f := sc m.f
  if 0 < dm && dm ≤ 1048576 && absLe a 1048576 && absLe b 1048576 && absLe c 1048576 &&
      absLe d 1048576 && absLe e 1073741824 && absLe f 1073741824 then
    some [a.toInt64, b.toInt64, c.toInt64, d.toInt64, (e * 1000000).toInt64,
      (f * 1000000).toInt64, ((dm : Int) * 1000000).toInt64]
  else none

/-- `IAff` as the list of its fields. -/
def iaffList (i : IAff) : List Int64 := [i.a, i.b, i.c, i.d, i.e, i.f, i.den]

/-- A random rational with a denominator near the `ofAff?` / `lcmW` limits. -/
def randRat (s : UInt64) : Rat × UInt64 :=
  let (k, s) := rand s 7
  let (den, s) : Nat × UInt64 := match k with
    | 0 => (1, s)
    | 1 => let (d, s) := rand s 64; (d + 1, s)
    | 2 => let (d, s) := rand s 4; ([1000, 1024, 72, 1048576][d]?.getD 1, s)
    | 3 => let (d, s) := rand s 1048576; (d + 1, s)
    | 4 => let (d, s) := rand s 100; (4294967295 - d, s)
    | 5 => let (d, s) := rand s 1000; (4294967296 + d, s)
    | _ => (1, s)
  let (num, s) := if k = 6 then randI s (-1073741824) 1073741824 else
    (let (v, s) := randI s (-1100) 1100; (v, s))
  (mkRat num den, s)

/-- One `IAff.ofAff?` comparison; also reports whether the reference is `some`. -/
def ofAffCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (a, s) := randRat s
  let (b, s) := randRat s
  let (c, s) := randRat s
  let (d, s) := randRat s
  let (e, s) := randRat s
  let (f, s) := randRat s
  let (simple, s) := rand s 2
  -- half of the cases: denominators dividing 2²⁰ or 1000·2⁶ and numerators near the
  -- `absLe` limits, so that both `some` and the limit checks occur
  let (kd, s) := rand s 6
  let D : Nat := [1, 2, 8, 72, 1000, 1048576][kd]?.getD 1
  let small := fun (s : UInt64) (lim : Int) =>
    let (k, s) := rand s 2
    let den : Nat := if k = 0 then D else 1
    let (num, s) := randI s (-(lim * den / D)) (lim * den / D)
    (mkRat num den, s)
  let (a', s) := small s 1100000
  let (b', s) := small s 1100000
  let (c', s) := small s 1100000
  let (d', s) := small s 1100000
  let (e', s) := small s 1080000000
  let (f', s) := small s 1080000000
  let m : Aff := if simple = 0 then ⟨a', b', c', d', e', f'⟩ else ⟨a, b, c, d, e, f⟩
  let got := (IAff.ofAff? m).map iaffList
  let ref := ofAffRef m
  (if got == ref then none else some s!"ofAff? {repr m}", ref.isSome, s)

/-- One `toSub` comparison (reference: `roundDivI` of the exact numerator). -/
def toSubCase (s : UInt64) : Option String × UInt64 :=
  let (k, s) := rand s 3
  let (num, s) := randRaw s
  let (den, s) : Nat × UInt64 := if k = 0 then (let (d, s) := rand s 1000; (2147483647 - d, s))
    else if k = 1 then (let (d, s) := rand s 1000; (2147483648 + d, s))
    else (let (d, s) := rand s 100000; (d + 1, s))
  let q := mkRat num den
  if toSub q != roundDivI (q.num * subUnit) (q.den : Int) then (some s!"toSub {q}", s)
  else (none, s)

/-- A random device point, often near the `bezOk` edges (`±2³⁰`, just inside and outside). -/
def randFPt (s : UInt64) : FPt × UInt64 :=
  let g := fun (s : UInt64) =>
    let (k, s) := rand s 4
    if k = 0 then (let (d, s) := rand s 100; let (sg, s) := rand s 2
      ((if sg = 0 then 1 else -1) * (1073741824 - (d : Int) + 50), s))
    else if k = 1 then randI s (-1073741824) 1073741824
    else randI s (-300000) 300000
  let (x, s) := g s
  let (y, s) := g s
  (⟨x, y⟩, s)

/-- Reference for `bezAt`: the exact formula. -/
def bezAtRef (n k : Nat) (p0 p1 p2 p3 : FPt) : FPt :=
  let d : Int := (n : Int) * n * n
  ⟨roundDivI (bezNum n k p0.x p1.x p2.x p3.x) d, roundDivI (bezNum n k p0.y p1.y p2.y p3.y) d⟩

/-- Reference for `cubicFD`: `cubicLoop` spelled out with `bezAtRef` vertices. -/
def cubicRef (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) : Array Edge := Id.run do
  let mut es := es
  let mut prev := p0
  for k in [1:n + 1] do
    let q := if k = n then p3 else bezAtRef n k p0 p1 p2 p3
    es := pushLine es prev q
    prev := q
  return es

/-- One `bezAt` comparison (`cubic`: also the whole forward-difference flattener). -/
def bezCase (cubic : Bool) (s : UInt64) : Option String × UInt64 :=
  let (p0, s) := randFPt s
  let (p1, s) := randFPt s
  let (p2, s) := randFPt s
  let (p3, s) := randFPt s
  let (kn, s) := rand s 4
  let (n, s) := if kn = 0 then (let (d, s) := rand s 4; (510 + d, s)) else rand s 64
  let (k, s) := rand s (n + 3)
  if bezAt n k p0 p1 p2 p3 != bezAtRef n k p0 p1 p2 p3 then
    (some s!"bezAt {n} {k} {repr p0} {repr p1} {repr p2} {repr p3}", s)
  else if cubic && cubicFD n p0 p1 p2 p3 #[] != cubicRef n p0 p1 p2 p3 #[] then
    (some s!"cubicFD {n} {repr p0} {repr p1} {repr p2} {repr p3}", s)
  else (none, s)

/-- The task 13.19 cases; returns the number of failures. -/
def fastFixedRun (s0 : UInt64) : IO Nat := do
  let mut failures := 0
  let mut s := s0
  let mut fast := 0
  let mut msgs : Array String := #[]
  for _ in [0:100000] do
    let (res, f, s') := fixedCase s
    s := s'
    if f then fast := fast + 1
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for _ in [0:20000] do
    let (res, s') := fixedEdgeCase s
    s := s'
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for _ in [0:100000] do
    let (res, s') := decCase s
    s := s'
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  let mut affSome := 0
  for _ in [0:20000] do
    let (res, some?, s') := ofAffCase s
    s := s'
    if some? then affSome := affSome + 1
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for _ in [0:100000] do
    let (res, s') := toSubCase s
    s := s'
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for i in [0:100000] do
    let (res, s') := bezCase (i % 20 == 0) s
    s := s'
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for msg in msgs.extract 0 10 do
    IO.println s!"  FAIL raster-tx-fast (13.19): {msg}"
  -- the samples must exercise both branches
  if 4 * fast < 100000 || 4 * fast > 300000 then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast (13.19): {fast} of 100000 Fixed.mul cases took the 64-bit branch"
  if 10 * affSome < 20000 then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast (13.19): only {affSome} of 20000 ofAff? cases give some"
  IO.println s!"  raster-tx-fast (13.19): 100000 Fixed.mul/div/Matrix.apply/Matrix.mul cases ({fast} with Fixed.mul in the 64-bit branch), 20000 guard-edge matrices, 100000 clamp/ofDecimal, 20000 ofAff? ({affSome} some), 100000 toSub, 100000 bezAt (5000 whole cubics), {failures} mismatches"
  return failures

/-! ## Task 13.20: 64-bit rationals in `Aff.mul`, rounded division by a product in `mkSegW`

`Geom.Aff.mul` runs as `Aff.mulW` (`@[csimp] Aff.mul_eq_mulW`) through `qmulW`/`qaddW`;
`Stroke.mkSegW` divides by `S · f` with `rdiv36f`. The references are core's `Rat.mul`/`Rat.add`
(compiled in core, untouched by the project's `csimp` lemmas), `Aff` products spelled out entry by
entry with them, `roundDivI` on `Int`/`Nat` products, and `mkSegExact`/`mkSegSpec`. Operands
are concentrated at the guard edges (`2³¹ − 1` and just above for `small31`; `A / S` at `2²⁶`,
`f` at `2⁶²`, `S` at the chunk thresholds of the long division and at powers of two, where
rounding ties occur). -/

/-- A random rational with numerator and denominator concentrated at the `small31` edges. -/
def randQ (s : UInt64) : Rat × UInt64 :=
  let (k, s) := rand s 8
  let (den, s) : Nat × UInt64 := match k with
    | 0 => (1, s)
    | 1 => let (d, s) := rand s 1000; (2147483647 - d, s)
    | 2 => let (d, s) := rand s 1000; (2147483648 + d, s)
    | 3 => let (d, s) := rand s 5; ([1000000, 72, 1000, 500000, 7894][d]?.getD 1, s)
    | 4 => let (d, s) := rand s 100000; (d + 1, s)
    | _ => let (d, s) := rand s 2147483647; (d + 1, s)
  let (kn, s) := rand s 6
  let (sg, s) := rand s 2
  let neg := fun (v : Int) => if sg = 0 then v else -v
  let (num, s) : Int × UInt64 := match kn with
    | 0 => let (d, s) := rand s 1000; (neg (2147483647 - d), s)
    | 1 => let (d, s) := rand s 1000; (neg (2147483648 + d), s)
    | 2 => let (d, s) := rand s 5; (neg d, s)
    | 3 => randI s (-1000000) 1000000
    | _ => randI s (-2147483647) 2147483647
  (mkRat num den, s)

/-- One `qmulW`/`qaddW` comparison with `Rat.mul`/`Rat.add`; also whether the 64-bit branch
applied. -/
def qCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (a, s) := randQ s
  let (b, s) := randQ s
  let fast := small31 a && small31 b
  if qmulW a b != a * b then (some s!"qmulW {a} {b}", fast, s)
  else if qaddW a b != a + b then (some s!"qaddW {a} {b}", fast, s)
  else (none, fast, s)

/-- A random `Aff` with `randQ` entries (a third of them with small entries such as glyph
matrices have). -/
def randAffQ (s : UInt64) : Aff × UInt64 :=
  let (k, s) := rand s 3
  let g := fun (s : UInt64) => if k = 0 then
      (let (n, s) := randI s (-5000) 5000; let (d, s) := rand s 4
       (mkRat n ([1, 4, 1000, 72][d]?.getD 1), s))
    else randQ s
  let (a, s) := g s
  let (b, s) := g s
  let (c, s) := g s
  let (d, s) := g s
  let (e, s) := g s
  let (f, s) := g s
  (⟨a, b, c, d, e, f⟩, s)

/-- One `Aff.mul` comparison (compiled as `Aff.mulW`) with the product spelled out in `Rat`. -/
def affCase (s : UInt64) : Option String × UInt64 :=
  let (m, s) := randAffQ s
  let (n, s) := randAffQ s
  let ref : Aff := ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c,
    m.c * n.b + m.d * n.d, m.e * n.a + m.f * n.c + n.e, m.e * n.b + m.f * n.d + n.f⟩
  if m * n != ref then (some s!"Aff.mul {repr m} {repr n}", s) else (none, s)

/-- A random 62-bit natural number (`rand` draws 31 bits at a time). -/
def rand62 (s : UInt64) : Nat × UInt64 :=
  let (a, s) := rand s 2147483648
  let (b, s) := rand s 2147483648
  (a * 2147483648 + b, s)

/-- One `rdiv36f` comparison with `roundDivI (±A·2³⁶) (S·f)` (when `rfitf A S f`); also whether
the guard held. -/
def rdivfCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (kS, s) := rand s 5
  let (S, s) : Nat × UInt64 := match kS with
    | 0 => let (d, s) := rand s 268435456; (d + 1, s)
    | 1 =>
      let (j, s) := rand s 8
      let (d, s) := rand s 3
      ([268435456, 70368744177664, 4503599627370496, 36028797018963968, 288230376151711744,
        1152921504606846976, 2305843009213693952, 4611686018427387904][j]?.getD 1 + d - 1, s)
    | 2 => let (j, s) := rand s 63; (2 ^ j, s)
    | 3 => let (v, s) := rand62 s; (v % 2305843009213693952 + 1, s)
    | _ => let (v, s) := rand62 s; (v % 70368744177664 + 1, s)
  let (kf, s) := rand s 6
  let (f, s) : Nat × UInt64 := match kf with
    | 0 => (1, s)
    | 1 => let (d, s) := rand s 10; (d + 1, s)
    | 2 => let (j, s) := rand s 63; (2 ^ j, s)
    | 3 => let (d, s) := rand s 3; (4611686018427387904 - 1 + d, s)
    | 4 => let (d, s) := rand s 5; ([500000, 2000000, 1000, 15625, 7894][d]?.getD 1, s)
    | _ => let (d, s) := rand s 2147483647; (d + 1, s)
  let (kq, s) := rand s 4
  let (q, s) : Nat × UInt64 := match kq with
    | 0 => let (d, s) := rand s 1000; (67108863 - d, s)
    | 1 => let (d, s) := rand s 3; (67108864 + d, s)
    | 2 => rand s 1000
    | _ => rand s 67108864
  let (r, s) := rand62 s
  let A := (q * S + r % S) % 18446744073709551616
  let (nk, s) := rand s 2
  let neg : Bool := nk == 0
  let ok := rfitf A.toUInt64 S.toUInt64 f.toUInt64
  if !ok then (none, false, s) else
  let got := (rdiv36f neg A.toUInt64 S.toUInt64 f.toUInt64).toInt
  let ref := roundDivI (sgnI neg (A * 2 ^ 36)) ((S * f : Nat) : Int)
  if got != ref then (some s!"rdiv36f {neg} {A} {S} {f}: {got} vs {ref}", true, s)
  else (none, true, s)

/-- `SegG` equality on every field. -/
def segSame (a b : SegG) : Bool :=
  a.p == b.p && a.q == b.q && a.d.x == b.d.x && a.d.y == b.d.y && a.len == b.len &&
    a.ax == b.ax && a.ay == b.ay && a.nx == b.nx && a.ny == b.ny && a.tx == b.tx &&
    a.ty == b.ty && a.smooth == b.smooth && a.lim == b.lim && a.small == b.small

/-- One plot-like chord (the case 13.20 measured: CTM scales of four significant digits
(`0.0001` to `99.99`, as matplotlib's `0.3947`), sometimes rotated or sheared, any `Fixed` line
width (denominators up to `10⁶`), zooms 72–300 dpi with the y flip, chords of up to 16 px,
sometimes long or at the `2³⁰` guard):
`mkSeg` vs `mkSegExact` and `mkSegSpec`; also whether `mkSegW` applied. -/
def plotSegCase (s : UInt64) : Option String × Bool × UInt64 :=
  let (sa, s) := randI s 1 9999
  let (se, s) := rand s 3
  let sc := sa * 10 ^ (se + 1)
  let (sk, s) := rand s 3
  let (sh, s) := randI s (-200) 200
  let sh := sh * 1000
  let (wr, s) := randI s 0 3000000
  let (di, s) := rand s 6
  let dpi : Int := [72, 96, 125, 144, 150, 300][di]?.getD 72
  let fx := fun (n : Int) => (n : Rat) / 1000000
  let ctm : Aff := match sk with
    | 0 => ⟨fx sc, 0, 0, fx sc, 0, 0⟩
    | 1 => ⟨fx sc, 0, fx sh, fx (sc + sh), 0, 0⟩
    | _ => ⟨0, fx sc, -fx sc, 0, 0, 0⟩
  let z : Rat := (dpi : Rat) / 72
  let geo := Geo.make (ctm * Aff.scale z (-z) * Aff.scale subUnit subUnit) (fx wr) {}
  let (px, s) := randI s 0 200000
  let (py, s) := randI s 0 200000
  let (lk, s) := rand s 10
  let (dx, s) := randI s (-4096) 4096
  let (dy, s) := randI s (-4096) 4096
  let (e, s) := randI s (-2) 2
  let (dx, dy) : Int × Int := if lk = 0 then (dx * 1000, dy * 100)
    else if lk = 1 then (1073741824 + e, dy) else (dx, dy)
  let p : FPt := ⟨px, py⟩
  let q : FPt := ⟨px + dx, py + dy⟩
  if p = q then (none, false, s) else
  let fast := (mkSegW geo.pen geo.metric p q false).isSome
  let a := mkSeg geo.pen geo.metric p q false
  let b := mkSegExact geo.pen geo.metric p q false
  let c := mkSegSpec geo.pen geo.metric p q false
  if segSame a b && segSame a c then (none, fast, s)
  else (some s!"plot chord ({p.x},{p.y})→({q.x},{q.y}) scale {sc} kind {sk} w {wr} dpi {dpi} fast={fast}", fast, s)

/-- The task 13.20 cases; returns the number of failures. -/
def fastRatRun (s0 : UInt64) : IO Nat := do
  let mut failures := 0
  let mut s := s0
  let mut msgs : Array String := #[]
  let mut qFast := 0
  for _ in [0:100000] do
    let (res, f, s') := qCase s
    s := s'
    if f then qFast := qFast + 1
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for _ in [0:100000] do
    let (res, s') := affCase s
    s := s'
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  let mut dOk := 0
  for _ in [0:100000] do
    let (res, ok, s') := rdivfCase s
    s := s'
    if ok then dOk := dOk + 1
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  let mut segFast := 0
  for _ in [0:20000] do
    let (res, f, s') := plotSegCase s
    s := s'
    if f then segFast := segFast + 1
    if let some msg := res then failures := failures + 1; msgs := msgs.push msg
  for msg in msgs.extract 0 10 do
    IO.println s!"  FAIL raster-tx-fast (13.20): {msg}"
  -- both branches of every guard must be exercised
  if 10 * qFast < 100000 || 10 * qFast > 900000 then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast (13.20): {qFast} of 100000 qmulW/qaddW cases took the 64-bit branch"
  if 10 * dOk < 100000 || 10 * dOk > 900000 then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast (13.20): rfitf held in {dOk} of 100000 rdiv36f cases"
  if 4 * segFast < 20000 || segFast ≥ 20000 then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast (13.20): {segFast} of 20000 plot chords took mkSegW (expected 5000–19999: both paths)"
  IO.println s!"  raster-tx-fast (13.20): 100000 qmulW/qaddW ({qFast} in 64 bits), 100000 Aff.mul, 100000 rdiv36f ({dOk} within rfitf), 20000 plot chords ({segFast} on mkSegW), {failures} mismatches"
  return failures

/-- Run the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut failures := 0
  let mut s : UInt64 := 0x72e7
  for _ in [0:3000] do
    let (res, s') := combineCase s
    s := s'
    if let some msg := res then
      failures := failures + 1
      if failures ≤ 5 then IO.println s!"  FAIL raster-tx-fast: {msg}"
  let mut layered := 0
  let n := 1500
  for _ in [0:n] do
    let (res, l, s') := sceneCase s
    s := s'
    if l then layered := layered + 1
    if let some msg := res then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"  FAIL raster-tx-fast: {msg}"
  -- The scenes must exercise layers.
  if 2 * layered < n then
    failures := failures + 1
    IO.println s!"  FAIL raster-tx-fast: only {layered} of {n} scenes use layers"
  -- task 7.9: stroke bounds, lazy knockout frames on larger pages
  for _ in [0:1500] do
    let (res, s') := strokeBoundCase s
    s := s'
    if let some msg := res then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"  FAIL raster-tx-fast: {msg}"
  for _ in [0:1000] do
    let (res, s') := geoTableCase s
    s := s'
    if let some msg := res then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"  FAIL raster-tx-fast: {msg}"
  for _ in [0:300] do
    let s0 := s
    let (res, s') := kSceneCase s
    s := s'
    if let some msg := res then
      failures := failures + 1
      if failures ≤ 10 then IO.println s!"  FAIL raster-tx-fast: {msg} seed={s0}"
  failures := failures + (← fastFixedRun 0x1319)
  failures := failures + (← fastRatRun 0x1320)
  IO.println s!"  raster-tx-fast: 3000 combine cases, {n} scenes ({layered} with layers), 1500 stroke bounds, 1000 geometry-table strokes, 300 knockout scenes, {failures} mismatches"
  return failures

end SafePdf.Tests.RasterTxFast
