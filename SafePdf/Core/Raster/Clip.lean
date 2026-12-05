import SafePdf.Core.Raster.Fill
import SafePdf.Core.Raster.Stroke
import SafePdf.Core.Content.DisplayList

/-!
# Clipping and page-level path rendering (task 7.2c)

Plan.md §6 Phase 7 ("scanline fill …, stroking, clipping, anti-aliasing"; "Proven: totality,
resource bounds (S3: work ≤ f(area, display-list size))"), §4 **S3**. ISO 32000-2 §8.5.4
(clipping path operators: the clip region is the intersection of the current clip with the
inside of the new path under its rule), §8.6.4 / §10.4.2 (device colour spaces; the naive
CMYK → RGB conversion), §11.3.7.2 (constant alpha `CA`/`ca`).

## Design

* **Clip masks.** A `Content.Clip` is a list of `ClipPath`s, newest first; the region is the
  intersection of all of them (`[]` = unclipped, represented by `none`). Each clip path is
  filled with its own rule by the 7.2a rasterizer (`Fill.fillEdgesCounted`) into a coverage
  `Fill.Mask`. The newest path is filled only over the rectangle of the intersection of the
  older ones (outside it the result is 0 anyway), so nested clips get cheaper as they nest.
* **Intersection = coverage product** (`mul255 a b = round(a·b / 255)`), as MuPDF composes
  clip masks (each clip is a mask multiplied into the next). It treats the two coverages as
  independent area fractions, which is right for unrelated edges; on interior pixels
  (`255`) and exterior pixels (`0`) it agrees with `min` exactly (`mul255_255_left`,
  `mul255_zero_left`), so the only difference is along anti-aliased edges that coincide,
  where the product is slightly lighter-weighted. Choosing MuPDF's rule keeps the pixel
  differential (M7) tight. Both bounds that matter hold: the product is `≤` each factor
  (`mul255_le_left`, `mul255_le_right`).
* **Clip cache.** Display items of one page usually share a few clip lists (the persistent
  list of the interpreter). `ClipCache` keeps at most `Config.clipCacheSize`
  (`Limits.clipCacheSize`, 16) entries (clip list, its length, mask), most recently used first
  (a hit moves to the front, task 7.9; the least recently used is evicted). A miss on
  `cp :: rest` looks up `rest` first (recursively), so a nested clip reuses the mask of its
  parent: a stack of `n` clips costs `n` levels, each built from the one below and charged as
  built. **Lookup cost (task 13.4c).** The key is the list itself, compared with `clipEq`: only
  entries of the same length are compared, and the comparison stops at the first cell the two
  lists share (`withPtrEq`, the core's transparent pointer shortcut: logically `decide (a = b)`,
  see `clipEq_eq`; the interpreter conses a clip onto the enclosing list, so consecutive items
  share everything but the newest cell). The length is computed once per `clipMaskC` call and
  carried down. No hash of the (attacker-controlled) paths is used; nothing is trusted: a hit is
  an equality check. A lookup costs the unshared cells compared per same-length entry, and the
  same-length entries compared while descending are charged against levels that are built (a
  descent below a miss builds at least one counted level per cell it walks).
* **Applying a clip** to a fill or stroke mask is the same product, evaluated per pixel at
  compositing time (`covAt`): `covAt_le_mask`, `covAt_le_clip`. Fill masks are computed over
  the clip's rectangle only (`itemWindow`).
* **Compositing.** The page buffer is RGBA8, row-major, **opaque white** to start; every pixel
  stays opaque (alpha byte 255), so straight and premultiplied source-over coincide:
  `out = round((src·a + dst·(255 − a)) / 255)` per channel with `a = cov · alpha / 255`
  (`blend`). `alpha` is the item's constant alpha (`ca` for fills, `CA` for strokes, carried
  by `FillStyle.alpha` / `StrokeStyle.alpha`). Colours (`deviceRGB`): Gray `g ↦ (g, g, g)`;
  RGB as is; CMYK naive `r = 1 − min(1, c + k)` (and likewise `g`, `b`), as ISO 32000-2
  §10.4.2.4 describes and MuPDF does without ICC; a **pattern** colour → mid grey `(128, 128,
  128)` (the same placeholder as the SVG view, until patterns are rendered). Colours of
  `Indexed`/`Separation`/`DeviceN`/`Lab` spaces already arrive as their alternate's device
  colour (`Content.GState` module doc). Components are rounded to bytes with
  `round(raw · 255 / 10⁶)` (`compByte`: gray 0.5 → 128).
* **Compositing speed (task 7.2e).** `composite` is a row-by-row loop over the paintable
  rectangle (`paintRect`: item rectangle ∩ mask ∩ clip ∩ page) with incremental byte offsets,
  `UInt32` arithmetic, zero-coverage pixels skipped and opaque pixels written directly; the
  7.2c per-pixel loop (`compositeSpec`, coverage closure `covAt`, `Int` coordinates and a
  division per pixel, ≈ 150 ns/px compiled) is kept as its specification. They agree byte
  for byte (tested on 5000 pseudo-random cases, `Tests/RasterComposite.lean`; not proved).
  `scripts/bench-raster.sh`: full-page fill 69 → 6 ms.
* **Byte clamp (task 7.2g).** `blend` (hence `blendPx`) and `Mask.inter` clamp with `u8`
  (`u8_eq`, `blend_eq`: equal to `UInt8.ofNatClamp`, ≈ 30 ns → ≈ 1 ns per call compiled).
* **Item bounds (task 7.2g).** `itemBound` bounds, before painting, the pixels an item can
  change (path / unit-square device boxes ∩ clip boxes ∩ page); the transparency driver
  combines layers only over these bounds (`Transparency.Painter.bound`).
* **The page.** `renderPaths page zoom rot items` uses the CropBox and the rotation
  `Geom.rotAdd page.rotate rot` (page `/Rotate` + user rotation), the view matrix
  `Geom.viewMatrix` (C2, task 7.1; y flipped, origin top-left) and a pixel size of
  `⌈screenSize⌉`, each side capped at `Config.maxPageSide` (`Limits.maxPageSide`, 16384: the
  pixel count stays `≤ 2²⁸`, as `Limits.maxImagePixels`; a larger page is cropped, never an
  error).
  Only `fillPath` and `strokePath` items paint here; `clip` items are informational (every
  item carries its clip); glyph runs, images and shadings are 7.3's.
* **Strokes are a parameter** (`StrokeFn`, given the render `Config`): the stroker returns the
  outline polygon edges of the stroke; the default `defaultStroke` is 7.2b's stroker;
  `hairlineStroke` is a simpler placeholder that draws every segment (curves as their chord) as
  a 1-pixel-wide band. The outline is filled here (`strokeFill`, task 13.46) with the nonzero
  rule over the item's window, counted and checked against the render work allowance like a
  path fill; an outline with more edges than the 7.2b bound allows (`strokeEdgeCap`; never
  for `defaultStroke`) paints nothing, so the work stays bounded whatever the stroker returns.

## What is proven

* `mul255_le_left`/`_right`/`_le_255`, `mul255_255_left`, `mul255_zero_left`: the coverage
  product never exceeds either factor nor 255, and is exact on 0 and 255.
* `Mask.tabulate_size`, `Mask.tabulate_get`, `Mask.inter_get_le_left`/`_right`: an intersected
  clip mask has `w · h` bytes and its coverage is pointwise `≤` both operands.
* `covAt_le_mask`, `covAt_le_clip`, `covAt_le_255`: clipped coverage `≤` unclipped coverage,
  `≤` clip coverage, `≤ 255`.
* `renderItems_size`, `renderPaths_size`: the output buffer has exactly `4 · w · h` bytes
  (`composite_size`, `compositeSpec_size`: compositing preserves the buffer size).
* **S3**: `clipMaskC_steps_le` (a clip list costs at most `Σ pathCost` over its paths, cache
  hits cost 0), `renderItemsCounted_steps_le` (the counted work of a page is at most
  `Σ itemCost` over the items, where
  `pathCost = H · (S · (segCap · #segments + 1) + W + 1) + W·H` (`segCap` from
  `Limits.curveSegCap`)
  bounds flattening + scanline + compositing of one path on a `W × H` page). A stroke counts
  the scanline fill of its outline and its compositing (task 13.46, `strokeCost =
  H · (S · strokeEdgeCap + W + 1) + W·H`, `strokeEdgeCap` the 7.2b bound on the outline's edges
  `3 · polyCap · (max 2 segCap · n + maxDashSteps + n + 1)`); the construction of the outline
  itself is 7.2b's theorem and not counted. The derived `DecidableEq` key comparison of the
  cache and the crossing sort of 7.2a are not counted.
* **Render work allowance** (task 13.4b, `Limits.renderStepFactor`/`renderStepFloor`): the
  page's counted steps are limited to `RState.limit`; `clipMaskC` is given the remaining `room`
  and stops building a clip whose work exceeds it (empty mask: nothing is painted through it),
  `renderItemL` skips the remaining items once `steps > limit`. `clipMaskC_steps_le_room`,
  `renderItem_steps_le_room`, `renderItemsCountedAt_steps_le_limit`: the counted work is at most
  the allowance plus **one inner unit** (one clip level, one fill's `pathCost` or one stroke's
  `strokeCost`), not one item's; `clipMaskC_room_eq`, `renderItemsCountedAt_eq_of_le`: when the work stays within the
  allowance the render is the unbounded one (same pixels, same steps).
  Each fill (an item's own path and every clip level) is also given what is left of the
  allowance (task 13.36, `fillCountedR`, `Fill.fillEdgesCountedR`): a fill whose counted work
  alone exceeds it is not rasterized (all-zero mask, the same count), so one huge path no longer
  runs its whole rasterization before the page notices it is over; the counted steps, the bounds
  above and the within-allowance equalities are unchanged (`fillCountedR_steps_le`,
  `fillCountedR_eq`, `level_cost_leR`, `fillCountedR_eq_of_pathCost`). The outline of a stroke
  gets the same treatment (task 13.46, `strokeFill`, `strokeMask`: `strokeFill_steps_le`,
  `strokeFill_room_eq`, `strokeFill_default_eq` — with enough room the default stroker's mask
  is `Stroke.strokePath`'s, as before). `strokeFillN` is the same fill with an explicit edge cap
  (`strokeEdgeCapN` of a segment count): glyph-run strokes use it (task 13.51,
  `Glyph.runStroke`). Glyph runs are not painted by `renderItem`, so the glyph-run arms of
  `itemCost` (0) and `ItemUnit` (`True`) stay as they are.
  Since task 13.54 a stroker also builds its outline within the room (`StrokeFn.edgesR`;
  `defaultStroke`/`tableStroke`: `Stroke.strokeEdgesR`/`strokeDPathR`, which stop once the charge
  of the edges built so far exceeds the room and hold at most `room / S + 3·polyCap` edges,
  `Stroke.strokeDPathC_held_le'`), and `strokeMask` uses it (`strokeFillR`): a stopped
  construction paints nothing and counts `room + 1`. It may stop only below the fill's bound
  (`StrokeFn.edgesR_none`) and returns the outline itself otherwise (`edgesR_some`), so
  `strokeFillR_steps_le` and `strokeFillR_eq_of_le` keep the statements of
  `strokeMask_steps_le` and `strokeMask_room_eq`. Pattern strokes (`Shading`, `Tiling`) still
  apply the stroker as a function (the whole outline, then `strokeFill`).
-/

namespace SafePdf.Core.Raster.Clip

open SafePdf.Core
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Fill
open SafePdf.Core.Content (FillRule Clip ClipPath Color Comp FillStyle StrokeStyle DisplayItem
  DisplayList Path)

/-! ## 1. Coverage arithmetic -/

/-- Product of two coverages in `0 … 255`, rounded: `round(a · b / 255)`. -/
def mul255 (a b : Nat) : Nat := (a * b + 127) / 255

/-- The product does not exceed the left factor. -/
theorem mul255_le_left (a b : Nat) (hb : b ≤ 255) : mul255 a b ≤ a := by
  unfold mul255
  have : a * b ≤ a * 255 := Nat.mul_le_mul_left a hb
  generalize a * b = p at this
  omega

/-- The product does not exceed the right factor. -/
theorem mul255_le_right (a b : Nat) (ha : a ≤ 255) : mul255 a b ≤ b := by
  unfold mul255
  have : a * b ≤ 255 * b := Nat.mul_le_mul_right b ha
  generalize a * b = p at this
  omega

/-- The product of coverages is a coverage. -/
theorem mul255_le_255 (a b : Nat) (ha : a ≤ 255) (hb : b ≤ 255) : mul255 a b ≤ 255 :=
  Nat.le_trans (mul255_le_left a b hb) ha

/-- Full coverage is the unit of the product. -/
theorem mul255_255_left (b : Nat) : mul255 255 b = b := by
  unfold mul255; omega

/-- Zero coverage absorbs. -/
theorem mul255_zero_left (b : Nat) : mul255 0 b = 0 := by
  unfold mul255; simp

/-- A natural number as a byte, clamped to 255. Equal to `UInt8.ofNatClamp` (`u8_eq`), which
compiles to a `BitVec` computation with `2 ^ 8` evaluated per call (≈ 30 ns compiled; this is
≈ 1 ns). The same definition as `Image.u8` (task 7.3e), which `Image` could reuse (`Image`
imports `Clip`, not the other way round). -/
@[inline] def u8 (n : Nat) : UInt8 := if n < 256 then UInt8.ofNat n else 255

/-- `u8` is `UInt8.ofNatClamp`. -/
theorem u8_eq (n : Nat) : u8 n = UInt8.ofNatClamp n := by
  unfold u8 UInt8.ofNatClamp BitVec.ofNatClamp
  by_cases h : n < 256
  · simp only [h, ite_true, dite_true]
    apply UInt8.toNat_inj.mp
    simp [Nat.mod_eq_of_lt h]
  · simp only [h, ite_false, dite_false]; rfl

/-- A `UInt8` read as a coverage is at most 255. -/
theorem toNat_le_255 (u : UInt8) : u.toNat ≤ 255 := by
  have := u.toNat_lt; simp at this; omega

/-! ## 2. Rectangles and masks -/

/-- Intersection of two pixel rectangles (possibly empty). -/
def _root_.SafePdf.Core.Raster.Fill.IRect.inter (a b : IRect) : IRect :=
  ⟨max a.x0 b.x0, max a.y0 b.y0, min a.x1 b.x1, min a.y1 b.y1⟩

/-- Width in pixels (0 for an empty rectangle). -/
def _root_.SafePdf.Core.Raster.Fill.IRect.width (r : IRect) : Nat := (r.x1 - r.x0).toNat

/-- Height in pixels (0 for an empty rectangle). -/
def _root_.SafePdf.Core.Raster.Fill.IRect.height (r : IRect) : Nat := (r.y1 - r.y0).toNat

/-- The intersection is no wider than the left operand. -/
theorem _root_.SafePdf.Core.Raster.Fill.IRect.inter_width_le_left (a b : IRect) : (a.inter b).width ≤ a.width := by
  simp only [IRect.inter, IRect.width]; omega

/-- The intersection is no taller than the left operand. -/
theorem _root_.SafePdf.Core.Raster.Fill.IRect.inter_height_le_left (a b : IRect) : (a.inter b).height ≤ a.height := by
  simp only [IRect.inter, IRect.height]; omega

/-- The intersection is no wider than the right operand. -/
theorem _root_.SafePdf.Core.Raster.Fill.IRect.inter_width_le_right (a b : IRect) : (a.inter b).width ≤ b.width := by
  simp only [IRect.inter, IRect.width]; omega

/-- The intersection is no taller than the right operand. -/
theorem _root_.SafePdf.Core.Raster.Fill.IRect.inter_height_le_right (a b : IRect) : (a.inter b).height ≤ b.height := by
  simp only [IRect.inter, IRect.height]; omega

/-- The pixel rectangle a mask covers. -/
def _root_.SafePdf.Core.Raster.Fill.Mask.rect (m : Mask) : IRect := ⟨m.x0, m.y0, m.x0 + m.w, m.y0 + m.h⟩

/-- A mask over the rectangle `r` whose pixel `(x, y)` is `f x y`. -/
def _root_.SafePdf.Core.Raster.Fill.Mask.tabulate (r : IRect) (f : Int → Int → UInt8) : Mask :=
  let w := r.width
  let h := r.height
  { x0 := r.x0, y0 := r.y0, w := w, h := h,
    data := ByteArray.mk (Array.ofFn (n := w * h) fun i =>
      f (r.x0 + ((i.val % w : Nat) : Int)) (r.y0 + ((i.val / w : Nat) : Int))) }

/-- Indexing a `ByteArray` built from an array. -/
theorem byteArray_mk_getElem? (a : Array UInt8) (i : Nat) : (ByteArray.mk a)[i]? = a[i]? := by
  show decidableGetElem? (ByteArray.mk a) i = _
  unfold decidableGetElem?
  by_cases h : i < a.size
  · have h' : i < (ByteArray.mk a).size := h
    simp only [h', Array.getElem?_eq_getElem h]; rfl
  · have h' : ¬ i < (ByteArray.mk a).size := h
    simp only [h', Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

/-- **Buffer shape.** A tabulated mask has exactly `w · h` bytes. -/
theorem _root_.SafePdf.Core.Raster.Fill.Mask.tabulate_size (r : IRect) (f : Int → Int → UInt8) :
    (Mask.tabulate r f).data.size = (Mask.tabulate r f).w * (Mask.tabulate r f).h := by
  simp [Mask.tabulate, ByteArray.size]

/-- A tabulated mask reads back `f` inside its rectangle and `0` outside. -/
theorem _root_.SafePdf.Core.Raster.Fill.Mask.tabulate_get (r : IRect) (f : Int → Int → UInt8) (x y : Int) :
    (Mask.tabulate r f).get x y =
      if r.x0 ≤ x ∧ x < r.x0 + r.width ∧ r.y0 ≤ y ∧ y < r.y0 + r.height then f x y else 0 := by
  simp only [Mask.get, Mask.tabulate]
  split
  · rename_i hin
    simp only [hin, and_self, ite_true]
    obtain ⟨h1, h2, h3, h4⟩ := hin
    generalize hw : r.width = w at *
    generalize hh : r.height = h at *
    obtain ⟨i, hi⟩ : ∃ i : Nat, (i : Int) = x - r.x0 := ⟨(x - r.x0).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : Nat, (j : Int) = y - r.y0 := ⟨(y - r.y0).toNat, by omega⟩
    have hiw : i < w := by omega
    have hjh : j < h := by omega
    have hk : ((y - r.y0) * (w : Int) + (x - r.x0)).toNat = j * w + i := by
      rw [← hi, ← hj]; omega
    have hlt : j * w + i < w * h := by
      have : (j + 1) * w ≤ h * w := Nat.mul_le_mul_right w hjh
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm w h]; omega
    rw [hk, byteArray_mk_getElem?, Array.getElem?_ofFn]
    simp only [hlt, dite_true, Option.getD_some]
    have hw0 : 0 < w := by omega
    have hm : (j * w + i) % w = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hiw
    have hd : (j * w + i) / w = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt hiw]; omega
    rw [hm, hd, hi, hj]
    congr 1 <;> omega
  · rename_i hout
    have : ¬ (r.x0 ≤ x ∧ x < r.x0 + r.width ∧ r.y0 ≤ y ∧ y < r.y0 + r.height) := hout
    simp only [this, ite_false]

/-- Pointwise product of two masks over the intersection of their rectangles. -/
def _root_.SafePdf.Core.Raster.Fill.Mask.inter (a b : Mask) : Mask :=
  Mask.tabulate (a.rect.inter b.rect)
    (fun x y => u8 (mul255 (a.get x y).toNat (b.get x y).toNat))

/-- Reading a clamped byte of a value `≤ 255` gives the value back. -/
theorem toNat_ofNatClamp_le (n : Nat) (h : n ≤ 255) : (UInt8.ofNatClamp n).toNat = n :=
  UInt8.toNat_ofNatClamp_of_lt (by simp [UInt8.size]; omega)

/-- Reading a `u8` byte of a value `≤ 255` gives the value back. -/
theorem toNat_u8_le (n : Nat) (h : n ≤ 255) : (u8 n).toNat = n := by
  rw [u8_eq]; exact toNat_ofNatClamp_le n h

/-- The intersection's coverage is the product, or 0. -/
theorem _root_.SafePdf.Core.Raster.Fill.Mask.inter_get (a b : Mask) (x y : Int) :
    ((a.inter b).get x y).toNat = 0 ∨
      ((a.inter b).get x y).toNat = mul255 (a.get x y).toNat (b.get x y).toNat := by
  simp only [Mask.inter, Mask.tabulate_get]
  split
  · right
    exact toNat_u8_le _
      (mul255_le_255 _ _ (toNat_le_255 _) (toNat_le_255 _))
  · left; rfl

/-- **Intersection ≤ left operand**, pointwise. -/
theorem _root_.SafePdf.Core.Raster.Fill.Mask.inter_get_le_left (a b : Mask) (x y : Int) :
    ((a.inter b).get x y).toNat ≤ (a.get x y).toNat := by
  rcases Mask.inter_get a b x y with h | h <;> rw [h]
  · exact Nat.zero_le _
  · exact mul255_le_left _ _ (toNat_le_255 _)

/-- **Intersection ≤ right operand**, pointwise. -/
theorem _root_.SafePdf.Core.Raster.Fill.Mask.inter_get_le_right (a b : Mask) (x y : Int) :
    ((a.inter b).get x y).toNat ≤ (b.get x y).toNat := by
  rcases Mask.inter_get a b x y with h | h <;> rw [h]
  · exact Nat.zero_le _
  · exact mul255_le_right _ _ (toNat_le_255 _)

/-- The area (pixel count) of a mask's rectangle. -/
def _root_.SafePdf.Core.Raster.Fill.Mask.area (m : Mask) : Nat := m.w * m.h

/-! ## 3. Counted fill bounds (from 7.2a) -/

/-- The mask of `fillEdgesCounted` is no wider than its window. -/
theorem fillEdgesCounted_w_le (es : Array Edge) (rule : FillRule) (win : IRect) (cfg : Config) :
    (fillEdgesCounted es rule win cfg).1.w ≤ win.width := by
  have := (maskRect_le es win).1
  simp only [fillEdgesCounted, IRect.width]; omega

/-- The mask of `fillEdgesCounted` is no taller than its window. -/
theorem fillEdgesCounted_h_le (es : Array Edge) (rule : FillRule) (win : IRect) (cfg : Config) :
    (fillEdgesCounted es rule win cfg).1.h ≤ win.height := by
  have := (maskRect_le es win).2
  simp only [fillEdgesCounted, IRect.height]; omega

/-- Fill a page-space path through `m` over `win`, with the counted rasterizer work. -/
def fillCounted (cfg : Config) (m : Aff) (p : Path) (rule : FillRule) (win : IRect) :
    Mask × Nat :=
  fillEdgesCounted (flatten cfg win (ofContentPath m p cfg)) rule win cfg

/-- Work bound of one path fill in terms of the window and the segment count. -/
theorem fillCounted_steps_le (cfg : Config) (m : Aff) (p : Path) (rule : FillRule)
    (win : IRect) :
    (fillCounted cfg m p rule win).2 ≤
      win.height * (cfg.samples * (cfg.segCap * p.segs.size + 1) + win.width + 1) := by
  simp only [fillCounted]
  have h1 := fillEdgesCounted_steps_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h2 := fillEdgesCounted_w_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h3 := fillEdgesCounted_h_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h4 := flatten_size_le cfg win (ofContentPath m p cfg)
  have h5 : (ofContentPath m p cfg).size = p.segs.size := by simp [ofContentPath]
  rw [h5] at h4
  refine Nat.le_trans h1 (Nat.mul_le_mul h3 ?_)
  have := Nat.mul_le_mul_left cfg.samples h4
  omega

/-- The fill mask lies in a rectangle no wider than the window. -/
theorem fillCounted_w_le (cfg : Config) (m : Aff) (p : Path) (rule : FillRule) (win : IRect) :
    (fillCounted cfg m p rule win).1.w ≤ win.width :=
  fillEdgesCounted_w_le _ _ _ _

/-- The fill mask lies in a rectangle no taller than the window. -/
theorem fillCounted_h_le (cfg : Config) (m : Aff) (p : Path) (rule : FillRule) (win : IRect) :
    (fillCounted cfg m p rule win).1.h ≤ win.height :=
  fillEdgesCounted_h_le _ _ _ _

/-- `fillCounted` within the work allowance `room` (task 13.36, `Fill.fillEdgesCountedR`): a
fill whose counted work exceeds `room` is not rasterized (all-zero mask, the same count). -/
def fillCountedR (cfg : Config) (m : Aff) (room : Nat) (p : Path) (rule : FillRule)
    (win : IRect) : Mask × Nat :=
  fillEdgesCountedR room (flatten cfg win (ofContentPath m p cfg)) rule win cfg

/-- `fillCountedR` covers the same rectangle as `fillCounted`. -/
theorem fillCountedR_rect (cfg : Config) (m : Aff) (room : Nat) (p : Path) (rule : FillRule)
    (win : IRect) :
    (fillCountedR cfg m room p rule win).1.w = (fillCounted cfg m p rule win).1.w ∧
      (fillCountedR cfg m room p rule win).1.h = (fillCounted cfg m p rule win).1.h :=
  fillEdgesCountedR_rect _ _ _ _ _

/-- Work bound of one path fill within an allowance: `fillCounted_steps_le`'s. -/
theorem fillCountedR_steps_le (cfg : Config) (m : Aff) (room : Nat) (p : Path)
    (rule : FillRule) (win : IRect) :
    (fillCountedR cfg m room p rule win).2 ≤
      win.height * (cfg.samples * (cfg.segCap * p.segs.size + 1) + win.width + 1) := by
  simp only [fillCountedR]
  have h1 := fillEdgesCountedR_steps_le room (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have hr := fillEdgesCountedR_rect room (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h2 := fillEdgesCounted_w_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h3 := fillEdgesCounted_h_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  rw [← hr.1] at h2
  rw [← hr.2] at h3
  have h4 := flatten_size_le cfg win (ofContentPath m p cfg)
  have h5 : (ofContentPath m p cfg).size = p.segs.size := by simp [ofContentPath]
  rw [h5] at h4
  refine Nat.le_trans h1 (Nat.mul_le_mul h3 ?_)
  have := Nat.mul_le_mul_left cfg.samples h4
  omega

/-- The fill mask within an allowance is no wider than the window. -/
theorem fillCountedR_w_le (cfg : Config) (m : Aff) (room : Nat) (p : Path) (rule : FillRule)
    (win : IRect) : (fillCountedR cfg m room p rule win).1.w ≤ win.width := by
  rw [(fillCountedR_rect cfg m room p rule win).1]; exact fillCounted_w_le _ _ _ _ _

/-- The fill mask within an allowance is no taller than the window. -/
theorem fillCountedR_h_le (cfg : Config) (m : Aff) (room : Nat) (p : Path) (rule : FillRule)
    (win : IRect) : (fillCountedR cfg m room p rule win).1.h ≤ win.height := by
  rw [(fillCountedR_rect cfg m room p rule win).2]; exact fillCounted_h_le _ _ _ _ _

/-- With `room` covering the fill's bound, `fillCountedR` is `fillCounted`. -/
theorem fillCountedR_eq (cfg : Config) (m : Aff) (room : Nat) (p : Path) (rule : FillRule)
    (win : IRect)
    (h : win.height * (cfg.samples * (cfg.segCap * p.segs.size + 1) + win.width + 1) ≤ room) :
    fillCountedR cfg m room p rule win = fillCounted cfg m p rule win := by
  simp only [fillCountedR, fillCounted]
  apply fillEdgesCountedR_eq
  have h2 := fillEdgesCounted_w_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h3 := fillEdgesCounted_h_le (flatten cfg win (ofContentPath m p cfg)) rule win cfg
  have h4 := flatten_size_le cfg win (ofContentPath m p cfg)
  have h5 : (ofContentPath m p cfg).size = p.segs.size := by simp [ofContentPath]
  rw [h5] at h4
  refine Nat.le_trans (Nat.mul_le_mul h3 ?_) h
  have := Nat.mul_le_mul_left cfg.samples h4
  omega

/-! ## 4. Clip masks with a bounded cache -/

/-- Structural equality of two clip lists, with a pointer-equality shortcut at every cell
(task 13.4c). The value is `decide (a = b)` (the subtype says so, and `clipEq_eq` extracts it);
`withPtrEq` is the core's logically transparent primitive: it returns `k ()` and, at run time,
answers `true` at once when both tails are the same object, which `k` must then agree with
(`a = b → k () = true`, discharged below). So the proofs see plain `decide (a = b)` and the
compiled code skips the shared tails of persistent clip lists (the interpreter conses a new clip
onto the list of the enclosing state, so consecutive items share all but their newest cells):
comparing a clip with the cached clip of its parent costs one cell, not its depth. -/
def clipEq : (a b : Clip) → { r : Bool // r = decide (a = b) }
  | [], [] => ⟨true, by simp⟩
  | [], _ :: _ => ⟨false, by simp⟩
  | _ :: _, [] => ⟨false, by simp⟩
  | x :: xs, y :: ys =>
    ⟨decide (x = y) &&
        withPtrEq xs ys (fun _ => (clipEq xs ys).1)
          (by intro h; subst h; rw [(clipEq xs xs).2]; simp),
      by
        simp only [withPtrEq]
        rw [(clipEq xs ys).2]
        by_cases h1 : x = y <;> by_cases h2 : xs = ys <;> simp [h1, h2]⟩

/-- `clipEq` is decidable equality. -/
theorem clipEq_eq (a b : Clip) : (clipEq a b).1 = decide (a = b) := (clipEq a b).2

/-- One cached clip mask: the clip list, its length (`depth`, a cheap filter: two clips of
different length are different) and its mask. -/
structure CEntry where
  /-- Length of `clip`. -/
  depth : Nat
  /-- The clip list (newest first), the cache key. -/
  clip : Clip
  /-- Its mask. -/
  mask : Mask
  deriving Inhabited

/-- Cached clip masks, most recently used first, at most `Config.clipCacheSize` entries
(`Limits.clipCacheSize`). -/
structure ClipCache where
  /-- Entries, most recently used first. -/
  entries : List CEntry := []
  /-- Number of hits (for tests and statistics). -/
  hits : Nat := 0
  deriving Inhabited

/-- Look `c` (of length `depth`) up in the cache (task 13.4c). Only an entry of the same length is
compared, and `clipEq` stops at the first cell the two lists share, so a lookup costs a
comparison of the unshared newest cells per entry of that length, not of the whole list. A
hit moves the entry to the front, keyed by `c` itself (so the next lookup of the same list is
one pointer check; task 7.9: the least recently *used* is evicted first). No hash is involved:
the key is the list, compared for equality, so nothing about it is trusted. -/
def ClipCache.hit (cc : ClipCache) (depth : Nat) (c : Clip) : Option (Mask × ClipCache) :=
  match cc.entries.findIdx? (fun e => e.depth == depth && (clipEq e.clip c).1) with
  | none => none
  | some i =>
    (cc.entries[i]?).map fun e =>
      (e.mask, { entries := ⟨depth, c, e.mask⟩ :: cc.entries.eraseIdx i, hits := cc.hits + 1 })

/-- Insert an entry, evicting the oldest beyond `cap` entries (`Config.clipCacheSize`). -/
def ClipCache.insert (cc : ClipCache) (cap : Nat) (depth : Nat) (c : Clip) (m : Mask) : ClipCache :=
  { cc with entries := (⟨depth, c, m⟩ :: cc.entries).take cap }

/-- The cache never holds more than `cap` entries after an insertion. -/
theorem ClipCache.insert_length_le (cc : ClipCache) (cap : Nat) (depth : Nat) (c : Clip)
    (m : Mask) : (cc.insert cap depth c m).entries.length ≤ cap := by
  simp only [ClipCache.insert, List.length_take]; exact Nat.min_le_left _ _

/-- Cost bound for one path on a page of `W × H` pixels: flattening + scanline (7.2a's bound
with the window at most the page) + one pass over at most `W · H` pixels. -/
def pathCost (cfg : Config) (W H : Nat) (p : Path) : Nat :=
  H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) + W * H

/-- Cost bound for a clip list: the sum over its paths. -/
def clipCost (cfg : Config) (W H : Nat) : Clip → Nat
  | [] => 0
  | cp :: rest => pathCost cfg W H cp.path + clipCost cfg W H rest

/-- The page rectangle `[0, W) × [0, H)`. -/
def pageRect (W H : Nat) : IRect := ⟨0, 0, W, H⟩

/-- Window of the newest clip path: the older clips' rectangle (or the page). -/
def clipWindow (W H : Nat) : Option Mask → IRect
  | none => pageRect W H
  | some t => t.rect.inter (pageRect W H)

/-- The clip window is inside the page: width. -/
theorem clipWindow_width_le (W H : Nat) (t : Option Mask) : (clipWindow W H t).width ≤ W := by
  cases t with
  | none => simp [clipWindow, pageRect, IRect.width]
  | some t =>
    have := IRect.inter_width_le_right t.rect (pageRect W H)
    simp only [clipWindow]; simp [pageRect, IRect.width] at this ⊢; omega

/-- The clip window is inside the page: height. -/
theorem clipWindow_height_le (W H : Nat) (t : Option Mask) :
    (clipWindow W H t).height ≤ H := by
  cases t with
  | none => simp [clipWindow, pageRect, IRect.height]
  | some t =>
    have := IRect.inter_height_le_right t.rect (pageRect W H)
    simp only [clipWindow]; simp [pageRect, IRect.height] at this ⊢; omega

/-- Combine the newest clip path's mask with the older clips' mask. -/
def combine (hm : Mask) : Option Mask → Mask
  | none => hm
  | some t => hm.inter t

/-- The combined mask is no larger than the head mask's rectangle. -/
theorem combine_area_le (hm : Mask) (t : Option Mask) : (combine hm t).area ≤ hm.w * hm.h := by
  cases t with
  | none => simp [combine, Mask.area]
  | some t =>
    simp only [combine, Mask.inter, Mask.area, Mask.tabulate]
    have h1 := IRect.inter_width_le_left hm.rect t.rect
    have h2 := IRect.inter_height_le_left hm.rect t.rect
    have : hm.rect.width = hm.w := by simp only [Mask.rect, IRect.width]; omega
    have : hm.rect.height = hm.h := by simp only [Mask.rect, IRect.height]; omega
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **No render work allowance** (task 13.4b): the limit of a state that charges work but never
stops (the default of `RState.limit`: tiling cells, tests). A named constant: a literal
`≥ 2³²` in a function body would compile to `lean_cstr_to_nat` (ledger gotcha 13.18). -/
@[noinline] def noLimit : Nat := 4611686018427387904

/-- The empty clip mask (task 13.4b): what `clipMaskC` returns when the render work allowance
is spent. A zero-area rectangle, so everything painted through it paints nothing and costs
nothing (`emptyMask_window_height`). -/
def emptyMask : Mask := {}

/-- The window of an item clipped by `emptyMask` is empty: height 0. -/
theorem emptyMask_window_height (W H : Nat) : (clipWindow W H (some emptyMask)).height = 0 := by
  have := IRect.inter_height_le_left emptyMask.rect (pageRect W H)
  simp only [clipWindow]
  have h0 : emptyMask.rect.height = 0 := by simp [emptyMask, Mask.rect, IRect.height]
  omega

/-- The window of an item clipped by `emptyMask` is empty: width 0. -/
theorem emptyMask_window_width (W H : Nat) : (clipWindow W H (some emptyMask)).width = 0 := by
  have := IRect.inter_width_le_left emptyMask.rect (pageRect W H)
  simp only [clipWindow]
  have h0 : emptyMask.rect.width = 0 := by simp [emptyMask, Mask.rect, IRect.width]
  omega

/-- **Clip mask** of a clip list `c` of length `d` on a `W × H` page through the page → device matrix
`m` (`none` = unclipped), with the updated cache and the counted work. The mask of `cp :: rest` is
built from the mask of `rest` (a cache hit, or this function recursively), one level per call:
`O(depth)` levels, each charged as built (task 13.4c). `d` is only the cache's length filter; the
result never depends on it being right (a hit is verified by `clipEq`), so every theorem is for
all `d`.

**Render work allowance** (task 13.4b): `room` is what is left of the page's allowance when the
clip is asked for (`RState.room`). The recursion builds the levels innermost first and stops as
soon as the work of the clip exceeds `room`: a level whose inner levels already cost more than
`room` does nothing (no fill), and a level that pushes the total over `room` is not kept (not
cached). Either way the result is `some emptyMask` (everything painted through it paints
nothing) and the returned work, which the caller charges, exceeds `room`
(`clipMaskC_empty_of_over`): the page is over its allowance. The work is at most `room` plus one
level's `pathCost` (`clipMaskC_steps_le_room`); with `clipCost ≤ room` nothing is ever cut
(`clipMaskC_room_eq`). -/
def clipMaskK (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) :
    Nat → ClipCache → Clip → Option Mask × ClipCache × Nat
  | _, cc, [] => (none, cc, 0)
  | d, cc, c@(cp :: rest) =>
    match cc.hit d c with
    | some (mk, cc') => (some mk, cc', 0)
    | none =>
      let r1 := clipMaskK cfg m W H room (d - 1) cc rest
      if room < r1.2.2 then (some emptyMask, r1.2.1, r1.2.2) else
      let win := clipWindow W H r1.1
      let f := fillCountedR cfg m (room - r1.2.2) cp.path cp.rule win
      let res := combine f.1 r1.1
      let tot := r1.2.2 + f.2 + res.area
      if room < tot then (some emptyMask, r1.2.1, tot) else
      (some res, r1.2.1.insert cfg.clipCacheSize d c res, tot)

/-- **Clip mask** of a clip list (see `clipMaskK`; the length is computed once, here, and the
recursion carries it down: `O(depth)` pointer steps, no comparison). -/
def clipMaskC (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) (cc : ClipCache) (c : Clip) :
    Option Mask × ClipCache × Nat :=
  clipMaskK cfg m W H room c.length cc c

/-- One clip level costs at most `pathCost`: the rasterizer's work plus the combined mask. -/
theorem level_cost_le (cfg : Config) (m : Aff) (W H : Nat) (p : Path) (rule : FillRule)
    (t : Option Mask) :
    (fillCounted cfg m p rule (clipWindow W H t)).2 +
      (combine (fillCounted cfg m p rule (clipWindow W H t)).1 t).area ≤ pathCost cfg W H p := by
  simp only [pathCost]
  have h1 := fillCounted_steps_le cfg m p rule (clipWindow W H t)
  have hw := clipWindow_width_le W H t
  have hh := clipWindow_height_le W H t
  have h2 := combine_area_le (fillCounted cfg m p rule (clipWindow W H t)).1 t
  have h3 := fillCounted_w_le cfg m p rule (clipWindow W H t)
  have h4 := fillCounted_h_le cfg m p rule (clipWindow W H t)
  generalize (fillCounted cfg m p rule (clipWindow W H t)) = f at *
  generalize hcw : (clipWindow W H t).width = cw at *
  generalize hch : (clipWindow W H t).height = ch at *
  have e1 : ch * (cfg.samples * (cfg.segCap * p.segs.size + 1) + cw + 1) ≤
      H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) :=
    Nat.mul_le_mul hh (by omega)
  have e2 : f.1.w * f.1.h ≤ W * H := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- One clip level within an allowance (`fillCountedR`, task 13.36) costs at most `pathCost`. -/
theorem level_cost_leR (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) (p : Path)
    (rule : FillRule) (t : Option Mask) :
    (fillCountedR cfg m room p rule (clipWindow W H t)).2 +
      (combine (fillCountedR cfg m room p rule (clipWindow W H t)).1 t).area ≤
        pathCost cfg W H p := by
  simp only [pathCost]
  have h1 := fillCountedR_steps_le cfg m room p rule (clipWindow W H t)
  have hw := clipWindow_width_le W H t
  have hh := clipWindow_height_le W H t
  have h2 := combine_area_le (fillCountedR cfg m room p rule (clipWindow W H t)).1 t
  have h3 := fillCountedR_w_le cfg m room p rule (clipWindow W H t)
  have h4 := fillCountedR_h_le cfg m room p rule (clipWindow W H t)
  generalize (fillCountedR cfg m room p rule (clipWindow W H t)) = f at *
  generalize hcw : (clipWindow W H t).width = cw at *
  generalize hch : (clipWindow W H t).height = ch at *
  have e1 : ch * (cfg.samples * (cfg.segCap * p.segs.size + 1) + cw + 1) ≤
      H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) :=
    Nat.mul_le_mul hh (by omega)
  have e2 : f.1.w * f.1.h ≤ W * H := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- A fill through a clip window whose `pathCost` is within `room` is not cut:
`fillCountedR` is `fillCounted` there (task 13.36). -/
theorem fillCountedR_eq_of_pathCost (cfg : Config) (m : Aff) (W H : Nat) (room : Nat)
    (p : Path) (rule : FillRule) (t : Option Mask) (h : pathCost cfg W H p ≤ room) :
    fillCountedR cfg m room p rule (clipWindow W H t) = fillCounted cfg m p rule (clipWindow W H t) := by
  apply fillCountedR_eq
  have hw := clipWindow_width_le W H t
  have hh := clipWindow_height_le W H t
  simp only [pathCost] at h
  generalize (clipWindow W H t).width = cw at *
  generalize (clipWindow W H t).height = ch at *
  have e1 : ch * (cfg.samples * (cfg.segCap * p.segs.size + 1) + cw + 1) ≤
      H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) :=
    Nat.mul_le_mul hh (by omega)
  omega

/-- **S3 for clips.** Computing a clip list's mask costs at most `clipCost` (cache hits cost
nothing), whatever the allowance `room` and the length filter `d`. -/
theorem clipMaskK_steps_le (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) (c : Clip) :
    ∀ (d : Nat) (cc : ClipCache), (clipMaskK cfg m W H room d cc c).2.2 ≤ clipCost cfg W H c := by
  induction c with
  | nil => intro d cc; simp [clipMaskK]
  | cons cp rest ih =>
    intro d cc
    simp only [clipMaskK]
    split
    · exact Nat.zero_le _
    · simp only [clipCost]
      have h0 := ih (d - 1) cc
      have h1 := level_cost_leR cfg m W H (room - (clipMaskK cfg m W H room (d - 1) cc rest).2.2)
        cp.path cp.rule (clipMaskK cfg m W H room (d - 1) cc rest).1
      generalize (clipMaskK cfg m W H room (d - 1) cc rest) = r1 at *
      split
      · simp only; omega
      · split
        · simp only; omega
        · simp only; omega

/-- **S3 for clips.** Computing a clip list's mask costs at most `clipCost` (cache hits cost
nothing), whatever the allowance `room`. -/
theorem clipMaskC_steps_le (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) (cc : ClipCache)
    (c : Clip) : (clipMaskC cfg m W H room cc c).2.2 ≤ clipCost cfg W H c :=
  clipMaskK_steps_le cfg m W H room c _ cc

/-- **The allowance bound for clips** (task 13.4b). If every path of the clip costs at most
`U` (`pathCost`), the clip's work is at most `room + U`: the levels are built innermost first and
a level is only built while the work so far is within `room`, so the last level built adds at
most `U` to at most `room`. -/
theorem clipMaskK_steps_le_room (cfg : Config) (m : Aff) (W H : Nat) (room U : Nat)
    (c : Clip) (hU : ∀ cp ∈ c, pathCost cfg W H cp.path ≤ U) :
    ∀ (d : Nat) (cc : ClipCache), (clipMaskK cfg m W H room d cc c).2.2 ≤ room + U := by
  induction c with
  | nil => intro d cc; simp [clipMaskK]
  | cons cp rest ih =>
    intro d cc
    have hcp : pathCost cfg W H cp.path ≤ U := hU cp (by simp)
    have h0 := ih (fun x hx => hU x (by simp [hx])) (d - 1) cc
    simp only [clipMaskK]
    split
    · exact Nat.zero_le _
    · have h1 := level_cost_leR cfg m W H (room - (clipMaskK cfg m W H room (d - 1) cc rest).2.2)
        cp.path cp.rule (clipMaskK cfg m W H room (d - 1) cc rest).1
      generalize (clipMaskK cfg m W H room (d - 1) cc rest) = r1 at *
      split
      · simp only; omega
      · split
        · simp only; omega
        · simp only; omega

/-- **The allowance bound for clips** (task 13.4b). If every path of the clip costs at most
`U` (`pathCost`), the clip's work is at most `room + U`. -/
theorem clipMaskC_steps_le_room (cfg : Config) (m : Aff) (W H : Nat) (room U : Nat)
    (cc : ClipCache) (c : Clip) (hU : ∀ cp ∈ c, pathCost cfg W H cp.path ≤ U) :
    (clipMaskC cfg m W H room cc c).2.2 ≤ room + U :=
  clipMaskK_steps_le_room cfg m W H room U c hU _ cc

/-- A clip whose work exceeds the allowance is the empty mask (the converse of the allowance
check: `emptyMask` is only returned when the clip's work is over `room`). -/
theorem clipMaskK_empty_of_over (cfg : Config) (m : Aff) (W H : Nat) (room : Nat) (c : Clip) :
    ∀ (d : Nat) (cc : ClipCache), room < (clipMaskK cfg m W H room d cc c).2.2 →
    (clipMaskK cfg m W H room d cc c).1 = some emptyMask := by
  intro d cc h
  cases c with
  | nil => simp [clipMaskK] at h
  | cons cp rest =>
    rcases hf : cc.hit d (cp :: rest) with _ | ⟨mk, cc'⟩
    · simp only [clipMaskK, hf] at h ⊢
      generalize (clipMaskK cfg m W H room (d - 1) cc rest) = r1 at h ⊢
      by_cases h1 : room < r1.2.2
      · simp only [h1, ite_true]
      · simp only [h1, ite_false] at h ⊢
        by_cases h2 : room < r1.2.2 +
            (fillCountedR cfg m (room - r1.2.2) cp.path cp.rule (clipWindow W H r1.1)).2 +
            (combine (fillCountedR cfg m (room - r1.2.2) cp.path cp.rule
              (clipWindow W H r1.1)).1 r1.1).area
        · simp only [h2, ite_true]
        · (simp only [h2, ite_false] at h) <;> omega
    · simp [clipMaskK, hf] at h

/-- A clip whose work exceeds the allowance is the empty mask. -/
theorem clipMaskC_empty_of_over (cfg : Config) (m : Aff) (W H : Nat) (room : Nat)
    (cc : ClipCache) (c : Clip) (h : room < (clipMaskC cfg m W H room cc c).2.2) :
    (clipMaskC cfg m W H room cc c).1 = some emptyMask :=
  clipMaskK_empty_of_over cfg m W H room c _ cc h

/-- **No behaviour change when the allowance is not exceeded** (clips): if the allowance covers
`clipCost`, `clipMaskK` is the same function whatever the allowance. -/
theorem clipMaskK_room_eq (cfg : Config) (m : Aff) (W H : Nat) (room1 room2 : Nat) (c : Clip)
    (h1 : clipCost cfg W H c ≤ room1) (h2 : clipCost cfg W H c ≤ room2) :
    ∀ (d : Nat) (cc : ClipCache),
    clipMaskK cfg m W H room1 d cc c = clipMaskK cfg m W H room2 d cc c := by
  induction c generalizing room1 room2 with
  | nil => intro d cc; simp [clipMaskK]
  | cons cp rest ih =>
    intro d cc
    simp only [clipCost] at h1 h2
    have e := ih (room1 := room1) (room2 := room2) (by omega) (by omega) (d - 1) cc
    have b1 := clipMaskK_steps_le cfg m W H room2 rest (d - 1) cc
    have lv := level_cost_le cfg m W H cp.path cp.rule
      (clipMaskK cfg m W H room2 (d - 1) cc rest).1
    rcases hf : cc.hit d (cp :: rest) with _ | ⟨mk, cc'⟩
    · simp only [clipMaskK, hf, e]
      generalize (clipMaskK cfg m W H room2 (d - 1) cc rest) = r1 at *
      have c1 : ¬ room1 < r1.2.2 := by omega
      have c2 : ¬ room2 < r1.2.2 := by omega
      simp only [c1, c2, ite_false]
      rw [fillCountedR_eq_of_pathCost cfg m W H (room1 - r1.2.2) cp.path cp.rule r1.1 (by omega),
        fillCountedR_eq_of_pathCost cfg m W H (room2 - r1.2.2) cp.path cp.rule r1.1 (by omega)]
      split <;> split <;> first | rfl | omega
    · simp [clipMaskK, hf]

/-- **No behaviour change when the allowance is not exceeded** (clips): if the allowance covers
`clipCost`, `clipMaskC` is the same function whatever the allowance. -/
theorem clipMaskC_room_eq (cfg : Config) (m : Aff) (W H : Nat) (room1 room2 : Nat)
    (cc : ClipCache) (c : Clip) (h1 : clipCost cfg W H c ≤ room1)
    (h2 : clipCost cfg W H c ≤ room2) :
    clipMaskC cfg m W H room1 cc c = clipMaskC cfg m W H room2 cc c :=
  clipMaskK_room_eq cfg m W H room1 room2 c h1 h2 _ cc

/-! ## 5. Colours and compositing -/

/-- A colour component as a byte: `round(raw · 255 / 10⁶)`. -/
def compByte (c : Comp) : Nat := (c.raw.toNat * 255 + 500000) / 1000000

/-- A component byte is at most 255. -/
theorem compByte_le (c : Comp) : compByte c ≤ 255 := by
  have := c.hi
  unfold compByte; unfold Content.fixedScale at this; omega

/-- Device colour → RGB bytes (naive CMYK conversion; patterns → mid grey). -/
def deviceRGB : Color → Nat × Nat × Nat
  | .gray g => (compByte g, compByte g, compByte g)
  | .rgb r g b => (compByte r, compByte g, compByte b)
  | .cmyk c m y k =>
    (255 - min 255 (compByte c + compByte k), 255 - min 255 (compByte m + compByte k),
      255 - min 255 (compByte y + compByte k))
  | .pattern _ => (128, 128, 128)

/-- Source-over of `s` onto `d` with opacity `a` (all bytes): `round((s·a + d·(255 − a))/255)`,
clamped to a byte with `u8` (task 7.2g; `blend_eq`: the same as through `UInt8.ofNatClamp`). -/
def blend (s d a : Nat) : UInt8 := u8 ((s * a + d * (255 - a) + 127) / 255)

/-- `blend` is the 7.2c definition through `UInt8.ofNatClamp`. -/
theorem blend_eq (s d a : Nat) :
    blend s d a = UInt8.ofNatClamp ((s * a + d * (255 - a) + 127) / 255) := u8_eq _

/-- Read a byte (`0` out of range). -/
def getB (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- Write a byte (ignored out of range). -/
def setB (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

/-- Writing a byte preserves the size. -/
theorem setB_size (b : ByteArray) (i : Nat) (v : UInt8) : (setB b i v).size = b.size := by
  unfold setB; split
  · cases b; show (Array.set _ _ _ _).size = _; simp; rfl
  · rfl

/-- Composite colour `rgb` with opacity `a` (`0 … 255`) at pixel `(x, y)` of a page buffer
of width `W` (RGBA, row-major). -/
def blendPx (b : ByteArray) (W : Nat) (x y : Int) (rgb : Nat × Nat × Nat) (a : Nat) :
    ByteArray :=
  if a = 0 ∨ x < 0 ∨ (W : Int) ≤ x ∨ y < 0 then b
  else
    let i := 4 * (y.toNat * W + x.toNat)
    let b := setB b i (blend rgb.1 (getB b i) a)
    let b := setB b (i + 1) (blend rgb.2.1 (getB b (i + 1)) a)
    setB b (i + 2) (blend rgb.2.2 (getB b (i + 2)) a)

/-- Compositing a pixel preserves the buffer size. -/
theorem blendPx_size (b : ByteArray) (W : Nat) (x y : Int) (rgb : Nat × Nat × Nat) (a : Nat) :
    (blendPx b W x y rgb a).size = b.size := by
  unfold blendPx; split
  · rfl
  · simp only [setB_size]

/-- Clipped coverage of pixel `(x, y)`: the mask coverage times the clip coverage. -/
def covAt (m : Mask) (c : Option Mask) (x y : Int) : Nat :=
  match c with
  | none => (m.get x y).toNat
  | some c => mul255 (m.get x y).toNat (c.get x y).toNat

/-- **Clipped coverage ≤ unclipped coverage.** -/
theorem covAt_le_mask (m : Mask) (c : Option Mask) (x y : Int) :
    covAt m c x y ≤ (m.get x y).toNat := by
  cases c with
  | none => exact Nat.le_refl _
  | some c => exact mul255_le_left _ _ (toNat_le_255 _)

/-- **Clipped coverage ≤ clip coverage.** -/
theorem covAt_le_clip (m c : Mask) (x y : Int) : covAt m (some c) x y ≤ (c.get x y).toNat :=
  mul255_le_right _ _ (toNat_le_255 _)

/-- Clipped coverage is a coverage. -/
theorem covAt_le_255 (m : Mask) (c : Option Mask) (x y : Int) : covAt m c x y ≤ 255 :=
  Nat.le_trans (covAt_le_mask m c x y) (toNat_le_255 _)

/-- **Reference compositor** (the 7.2c definition, kept as the specification of `composite`):
composite over the pixels `i, i+1, …` (`fuel` of them) of rectangle `r` (row-major, width
`w`), with coverage `cov`, colour `rgb` and constant alpha `alpha`. -/
def compLoopSpec (W : Nat) (cov : Int → Int → Nat) (r : IRect) (w : Nat) (rgb : Nat × Nat × Nat)
    (alpha : Nat) : (fuel i : Nat) → ByteArray → ByteArray
  | 0, _, b => b
  | fuel + 1, i, b =>
    let x := r.x0 + ((i % w : Nat) : Int)
    let y := r.y0 + ((i / w : Nat) : Int)
    compLoopSpec W cov r w rgb alpha fuel (i + 1) (blendPx b W x y rgb (mul255 (cov x y) alpha))

/-- The reference compositor preserves the buffer size. -/
theorem compLoopSpec_size (W : Nat) (cov : Int → Int → Nat) (r : IRect) (w : Nat)
    (rgb : Nat × Nat × Nat) (alpha : Nat) (fuel i : Nat) (b : ByteArray) :
    (compLoopSpec W cov r w rgb alpha fuel i b).size = b.size := by
  induction fuel generalizing i b with
  | zero => rfl
  | succ n ih => simp only [compLoopSpec, ih, blendPx_size]

/-- **Reference compositor**: the coverage `cov` over the rectangle `r`, one pixel at a time
(the specification `composite` is tested against, `Tests/RasterComposite.lean`). -/
def compositeSpec (b : ByteArray) (W : Nat) (cov : Int → Int → Nat) (r : IRect)
    (rgb : Nat × Nat × Nat) (alpha : Nat) : ByteArray :=
  compLoopSpec W cov r r.width rgb alpha (r.width * r.height) 0 b

/-- The reference compositor preserves the buffer size. -/
theorem compositeSpec_size (b : ByteArray) (W : Nat) (cov : Int → Int → Nat) (r : IRect)
    (rgb : Nat × Nat × Nat) (alpha : Nat) : (compositeSpec b W cov r rgb alpha).size = b.size :=
  compLoopSpec_size _ _ _ _ _ _ _ _ _

/-! ### Fast compositor (task 7.2e)

Same result as `compositeSpec … (covAt fm cm) …`, computed row by row over the rectangle
`r ∩ fm.rect ∩ cm.rect ∩ ([0, W) × [0, ∞))` (outside it the reference compositor's coverage
is 0, or `blendPx` skips the pixel), with the mask/clip/page byte offsets advanced
incrementally (no division, no `Int` per pixel, no coverage closure), `UInt32` arithmetic
(every intermediate `≤ 255 · 255 + 127`), zero-coverage pixels skipped after one byte read,
and opaque pixels (`a = 255`, where `blend s d 255 = s`) written without reading the page.
Each channel is read and written through `getB`/`setB` exactly as `blendPx` does, so even an
odd-sized buffer gives the same bytes. Inputs outside the byte range (`alpha` or a colour
component `> 255`, never produced by `paintMask`) fall back to `compositeSpec`. -/

/-- A byte of `b` as `UInt32` (`0` out of range). -/
@[inline] def getU (b : ByteArray) (i : Nat) : UInt32 :=
  if h : i < b.size then (b.get i h).toUInt32 else 0

/-- `mul255` on `UInt32` (arguments `≤ 255`). -/
@[inline] def mul255U (a b : UInt32) : UInt32 := (a * b + 127) / 255

/-- Composite one pixel at byte offset `i` with colour `(sr, sg, sb)` and opacity `a`
(`UInt32`s `≤ 255`), as `blendPx` does inside the page. -/
@[inline] def pxU (b : ByteArray) (i : Nat) (sr sg sb a : UInt32) : ByteArray :=
  if a == 0 then b
  else if a == 255 then
    let b := setB b i sr.toUInt8
    let b := setB b (i + 1) sg.toUInt8
    setB b (i + 2) sb.toUInt8
  else
    let ia := 255 - a
    let b := setB b i ((sr * a + getU b i * ia + 127) / 255).toUInt8
    let b := setB b (i + 1) ((sg * a + getU b (i + 1) * ia + 127) / 255).toUInt8
    setB b (i + 2) ((sb * a + getU b (i + 2) * ia + 127) / 255).toUInt8

/-- `pxU` preserves the buffer size. -/
theorem pxU_size (b : ByteArray) (i : Nat) (sr sg sb a : UInt32) :
    (pxU b i sr sg sb a).size = b.size := by
  unfold pxU; split
  · rfl
  · split <;> simp only [setB_size]

/-- One row, unclipped: `n` pixels, mask bytes from `mi`, page bytes from `bi`. -/
def rowM (md : ByteArray) (sr sg sb al : UInt32) : (n mi bi : Nat) → ByteArray → ByteArray
  | 0, _, _, b => b
  | n + 1, mi, bi, b =>
    let c := getU md mi
    let b := if c == 0 then b else pxU b bi sr sg sb (mul255U c al)
    rowM md sr sg sb al n (mi + 1) (bi + 4) b

/-- One row, clipped: as `rowM` with the clip bytes from `ci` multiplied in. -/
def rowC (md cd : ByteArray) (sr sg sb al : UInt32) :
    (n mi ci bi : Nat) → ByteArray → ByteArray
  | 0, _, _, _, b => b
  | n + 1, mi, ci, bi, b =>
    let c := getU md mi
    let b := if c == 0 then b else pxU b bi sr sg sb (mul255U (mul255U c (getU cd ci)) al)
    rowC md cd sr sg sb al n (mi + 1) (ci + 1) (bi + 4) b

/-- `rowM` preserves the buffer size. -/
theorem rowM_size (md : ByteArray) (sr sg sb al : UInt32) (n mi bi : Nat) (b : ByteArray) :
    (rowM md sr sg sb al n mi bi b).size = b.size := by
  induction n generalizing mi bi b with
  | zero => rfl
  | succ n ih => simp only [rowM, ih]; split <;> simp only [pxU_size]

/-- `rowC` preserves the buffer size. -/
theorem rowC_size (md cd : ByteArray) (sr sg sb al : UInt32) (n mi ci bi : Nat)
    (b : ByteArray) : (rowC md cd sr sg sb al n mi ci bi b).size = b.size := by
  induction n generalizing mi ci bi b with
  | zero => rfl
  | succ n ih => simp only [rowC, ih]; split <;> simp only [pxU_size]

/-- Byte offset of pixel `(x, y)` in a row-major byte grid of width `w` with origin
`(x0, y0)` (arguments inside the grid). -/
@[inline] def offs (x0 y0 : Int) (w : Nat) (x y : Int) : Nat := ((y - y0) * w + (x - x0)).toNat

/-- Rows `y, y+1, …` (`n` of them) of columns `[x, x + cw)`; `clip` is the clip mask, if any. -/
def rows (W : Nat) (fm : Mask) (cm : Option Mask) (sr sg sb al : UInt32) (x : Int) (cw : Nat) :
    (n : Nat) → (y : Int) → ByteArray → ByteArray
  | 0, _, b => b
  | n + 1, y, b =>
    let mi := offs fm.x0 fm.y0 fm.w x y
    let bi := 4 * (y.toNat * W + x.toNat)
    let b := match cm with
      | none => rowM fm.data sr sg sb al cw mi bi b
      | some c => rowC fm.data c.data sr sg sb al cw mi (offs c.x0 c.y0 c.w x y) bi b
    rows W fm cm sr sg sb al x cw n (y + 1) b

/-- `rows` preserves the buffer size. -/
theorem rows_size (W : Nat) (fm : Mask) (cm : Option Mask) (sr sg sb al : UInt32) (x : Int)
    (cw : Nat) (n : Nat) (y : Int) (b : ByteArray) :
    (rows W fm cm sr sg sb al x cw n y b).size = b.size := by
  induction n generalizing y b with
  | zero => rfl
  | succ n ih =>
    simp only [rows, ih]; split <;> simp only [rowM_size, rowC_size]

/-- The rectangle a mask can paint on a page of width `W` within `r`: `r ∩ fm.rect ∩ clip
rect ∩ ([0, W) × [0, ∞))`. -/
def paintRect (W : Nat) (fm : Mask) (cm : Option Mask) (r : IRect) : IRect :=
  let r := (r.inter fm.rect).inter ⟨0, 0, W, max r.y1 0⟩
  match cm with
  | none => r
  | some c => r.inter c.rect

/-- **Composite** the mask `fm`, clipped by `cm`, over the rectangle `r` of a page of width
`W`, with colour `rgb` and constant alpha `alpha` (bytes). Equal to
`compositeSpec b W (covAt fm cm) r rgb alpha` (tested in `Tests/RasterComposite.lean`). -/
def composite (b : ByteArray) (W : Nat) (fm : Mask) (cm : Option Mask) (r : IRect)
    (rgb : Nat × Nat × Nat) (alpha : Nat) : ByteArray :=
  if alpha ≤ 255 ∧ rgb.1 ≤ 255 ∧ rgb.2.1 ≤ 255 ∧ rgb.2.2 ≤ 255 then
    let p := paintRect W fm cm r
    rows W fm cm (UInt32.ofNat rgb.1) (UInt32.ofNat rgb.2.1) (UInt32.ofNat rgb.2.2)
      (UInt32.ofNat alpha) p.x0 p.width p.height p.y0 b
  else compositeSpec b W (covAt fm cm) r rgb alpha

/-- Compositing preserves the buffer size. -/
theorem composite_size (b : ByteArray) (W : Nat) (fm : Mask) (cm : Option Mask) (r : IRect)
    (rgb : Nat × Nat × Nat) (alpha : Nat) : (composite b W fm cm r rgb alpha).size = b.size := by
  unfold composite; split
  · exact rows_size _ _ _ _ _ _ _ _ _ _ _ _
  · exact compositeSpec_size _ _ _ _ _ _

/-! ## 6. Strokes (parameter) -/

/-- Most outline edges the stroke of a path of `n` segments may have:
`Stroke.strokeEdges_size_le`'s bound `3 · polyCap · (max 2 segCap · n + maxDashSteps + n + 1)`
(also the bound of `Stroke.strokeDPath` on a device path of `n` segments, used for glyph runs,
task 13.51). -/
def strokeEdgeCapN (cfg : Config) (n : Nat) : Nat :=
  3 * cfg.polyCap * (max 2 cfg.segCap * n + cfg.maxDashSteps + n + 1)

/-- Most outline edges a stroke of `p` may have: `strokeEdgeCapN` for its segment count. -/
def strokeEdgeCap (cfg : Config) (p : Path) : Nat := strokeEdgeCapN cfg p.segs.size

/-- The outline function of a stroker: raster configuration (caps), page → device matrix,
device window, page-space path, stroke style ↦ the outline polygon edges in device subpixel
units. -/
abbrev StrokeEdges := Config → Aff → IRect → Path → StrokeStyle → Array Edge

/-- A stroker: raster configuration (caps), page → device matrix, device window, page-space
path, stroke style ↦ the **outline polygon edges** of the stroke in device subpixel units, to be
filled with the nonzero rule (task 7.2b; since task 13.46 the stroker returns the outline and the
caller fills it, `strokeFill`, so the fill is counted and checked against the render work
allowance like a path fill). The edges must depend on the style's `line` and `ctm` only (not on
its colour, alpha, blend mode or soft mask): `renderItem` reuses the last mask
(`RState.smemo`). A stroker is applied as a function (`edges`, through `CoeFun`).

Since task 13.54 a stroker also has `edgesR room`, the outline built against the remaining room
of the fill: `none` when its construction stopped early (7.2b's stroker charges every edge as it
builds it, `Stroke.strokeDPathC`), else the outline itself (`edgesR_some`). It may stop only when
`room` is below the bound of the stroke's fill (`edgesR_none`), so with enough room the stroke is
the old one. -/
structure StrokeFn where
  /-- The outline edges. -/
  edges : StrokeEdges
  /-- The outline built within `room`, or `none` when its construction stopped. -/
  edgesR : Nat → Config → Aff → IRect → Path → StrokeStyle → Option (Array Edge)
  /-- An outline `edgesR` returns is `edges`'s. -/
  edgesR_some : ∀ room cfg m win p s es, edgesR room cfg m win p s = some es →
    es = edges cfg m win p s
  /-- `edgesR` stops only below the bound of the stroke's fill (`strokeFill_steps_le`). -/
  edgesR_none : ∀ room cfg m win p s, edgesR room cfg m win p s = none →
    room < win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1)

/-- A stroker is applied as its outline function. -/
instance : CoeFun StrokeFn (fun _ => StrokeEdges) := ⟨StrokeFn.edges⟩

/-- A stroker that never stops early: `edgesR` is always the outline. -/
def StrokeFn.ofEdges (f : StrokeEdges) : StrokeFn where
  edges := f
  edgesR := fun _ cfg m win p s => some (f cfg m win p s)
  edgesR_some := fun _ _ _ _ _ _ _ h => (Option.some.inj h).symm
  edgesR_none := fun _ _ _ _ _ _ h => nomatch h

/-- A stroker whose outline is built within the room by `fr` (which returns, when it does not
stop, the outline `f`), used only when the room is below the bound of the stroke's fill. -/
def StrokeFn.withRoom (f : StrokeEdges)
    (fr : Nat → Config → Aff → IRect → Path → StrokeStyle → Option (Array Edge))
    (h : ∀ room cfg m win p s es, fr room cfg m win p s = some es → es = f cfg m win p s) :
    StrokeFn where
  edges := f
  edgesR := fun room cfg m win p s =>
    if room < win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) then
      fr room cfg m win p s
    else some (f cfg m win p s)
  edgesR_some := by
    intro room cfg m win p s es he
    split at he
    · exact h _ _ _ _ _ _ _ he
    · exact (Option.some.inj he).symm
  edgesR_none := by
    intro room cfg m win p s he
    split at he
    · assumption
    · exact nomatch he

/-- A stroker that paints nothing. -/
def noStroke : StrokeFn := .ofEdges fun _ _ _ _ _ => #[]

/-- A 1-pixel band around the device segment `a → b` (sorted so all bands have the same
orientation, hence never cancel under nonzero). -/
def bandEdges (es : Array Edge) (a b : FPt) : Array Edge :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  if dx.natAbs ≥ dy.natAbs then
    let (a, b) := if a.x ≤ b.x then (a, b) else (b, a)
    es ++ polygonEdges #[⟨a.x, a.y - 128⟩, ⟨b.x, b.y - 128⟩, ⟨b.x, b.y + 128⟩, ⟨a.x, a.y + 128⟩]
  else
    let (a, b) := if a.y ≤ b.y then (a, b) else (b, a)
    es ++ polygonEdges #[⟨a.x - 128, a.y⟩, ⟨b.x - 128, b.y⟩, ⟨b.x + 128, b.y⟩, ⟨a.x + 128, a.y⟩]

/-- Edges of 1-pixel bands along every segment of a device path (curves as their chords). -/
def hairlineEdges (p : DPath) : Array Edge :=
  let st := p.foldl (fun (st : Array Edge × FPt × FPt) s =>
    match s with
    | .moveTo q => (st.1, q, q)
    | .lineTo q => (bandEdges st.1 st.2.1 q, q, st.2.2)
    | .curveTo _ _ q => (bandEdges st.1 st.2.1 q, q, st.2.2)
    | .closePath => (bandEdges st.1 st.2.1 st.2.2, st.2.2, st.2.2)) (#[], ⟨0, 0⟩, ⟨0, 0⟩)
  st.1

/-- **Placeholder stroker** until 7.2b: every segment as a 1-pixel-wide band (width, caps,
joins and dashes ignored). -/
def hairlineStroke : StrokeFn := .ofEdges fun cfg m _ p _ => hairlineEdges (ofContentPath m p cfg)

/-- The stroker `renderPaths` uses by default: 7.2b's `Stroke.strokeEdges`, with the render
configuration (so its caps come from the same `Limits`). Filled by `strokeFill`, its mask is
`Stroke.strokePath`'s (`strokeFill_default_eq`). Below the bound of the fill its outline is
built against the room (`Stroke.strokeEdgesR`, task 13.54). -/
def defaultStroke : StrokeFn :=
  .withRoom (fun cfg m _ p s => Stroke.strokeEdges m p s cfg)
    (fun room cfg m win p s => Stroke.strokeEdgesR m p s room win cfg)
    (fun room cfg m win p s es h => Stroke.strokeEdgesR_some m p s room win cfg es h)

/-- `defaultStroke` with the page's precomputed stroke geometries (task 7.9: the edges of
`Stroke.strokePathT`; same masks), built against the room as `defaultStroke` (task 13.54). -/
def tableStroke (t : Stroke.GeoTable) : StrokeFn :=
  .withRoom (fun cfg m _ p s => Stroke.strokeDPath cfg (t.geo m s cfg) s.line (ofContentPath m p cfg))
    (fun room cfg m win p s =>
      Stroke.strokeDPathR cfg room win (t.geo m s cfg) s.line (ofContentPath m p cfg))
    (fun room cfg m win p s es h =>
      Stroke.strokeDPathR_some cfg room win (t.geo m s cfg) s.line (ofContentPath m p cfg) es h)

/-! ### Filling a stroke outline (task 13.46)

Before task 13.46 the stroker returned the coverage mask and `renderItem` charged a stroke only
its compositing: the scanline fill of its outline was not counted, so the render work
allowance could not stop a long stroke (a stroked zig-zag of 10⁶ segments ran 65 s at 72 dpi
and the page reported success). Now the outline is filled here by `Fill.fillEdgesCountedR`
with what is left of the allowance, exactly as a path fill (`fillCountedR`, task 13.36): the
fill's counted steps are charged, and an outline whose fill alone exceeds the remaining room
is not rasterized (all-zero mask, the same count). The bound of a stroke's fill uses the
stroker's edge bound (`Stroke.strokeEdges_size_le`): `strokeEdgeCap`. An outline with more
edges than that (never for `defaultStroke`, `defaultStroke_size_le`) paints nothing and counts
nothing, so the bound holds for every `StrokeFn`. Since task 13.54 `renderItem` asks the
stroker for the outline within the room (`strokeFillR`): when its construction stops, nothing
is filled and the stroke counts `room + 1` (the page is then over its allowance, as it would
have been after the fill). -/

/-- The default stroker's outline is within `strokeEdgeCap`. -/
theorem defaultStroke_size_le (cfg : Config) (m : Aff) (win : IRect) (p : Path)
    (s : StrokeStyle) : (defaultStroke cfg m win p s).size ≤ strokeEdgeCap cfg p :=
  Stroke.strokeEdges_size_le m p s cfg

/-- **Fill a stroke outline** `es` over the window `win` within the work allowance `room`, given
an edge cap `cap`: `Fill.fillEdgesCountedR room es .nonzero win`, with its counted steps; an
outline of more than `cap` edges paints nothing and counts 0 (tasks 13.46, 13.51). -/
def strokeFillN (cfg : Config) (room cap : Nat) (es : Array Edge) (win : IRect) : Mask × Nat :=
  if es.size ≤ cap then fillEdgesCountedR room es .nonzero win cfg else ({}, 0)

/-- **Fill a stroke outline** `es` (of the path `p`) over the window `win` within the work
allowance `room`: `strokeFillN` with the cap `strokeEdgeCap cfg p`. -/
def strokeFill (cfg : Config) (room : Nat) (p : Path) (es : Array Edge) (win : IRect) :
    Mask × Nat :=
  strokeFillN cfg room (strokeEdgeCap cfg p) es win

/-- **Work bound of a capped stroke fill**: at most `h · (S · cap + w + 1)` for the window's
height `h` and width `w`, whatever the edges and the room. -/
theorem strokeFillN_steps_le (cfg : Config) (room cap : Nat) (es : Array Edge) (win : IRect) :
    (strokeFillN cfg room cap es win).2 ≤ win.height * (cfg.samples * cap + win.width + 1) := by
  unfold strokeFillN
  split
  · rename_i hs
    have h1 := fillEdgesCountedR_steps_le room es .nonzero win cfg
    have hr := fillEdgesCountedR_rect room es .nonzero win cfg
    have h2 := fillEdgesCounted_w_le es .nonzero win cfg
    have h3 := fillEdgesCounted_h_le es .nonzero win cfg
    rw [← hr.1] at h2
    rw [← hr.2] at h3
    refine Nat.le_trans h1 (Nat.mul_le_mul h3 ?_)
    have := Nat.mul_le_mul_left cfg.samples hs
    omega
  · exact Nat.zero_le _

/-- With `room` covering the bound of `strokeFillN_steps_le`, `strokeFillN` does not depend on
`room`. -/
theorem strokeFillN_room_eq (cfg : Config) (r1 r2 cap : Nat) (es : Array Edge) (win : IRect)
    (h1 : win.height * (cfg.samples * cap + win.width + 1) ≤ r1)
    (h2 : win.height * (cfg.samples * cap + win.width + 1) ≤ r2) :
    strokeFillN cfg r1 cap es win = strokeFillN cfg r2 cap es win := by
  unfold strokeFillN
  split
  · rename_i hs
    have hw := fillEdgesCounted_w_le es .nonzero win cfg
    have hh := fillEdgesCounted_h_le es .nonzero win cfg
    have hb : (fillEdgesCounted es .nonzero win cfg).1.h *
        (cfg.samples * es.size + (fillEdgesCounted es .nonzero win cfg).1.w + 1) ≤
        win.height * (cfg.samples * cap + win.width + 1) := by
      refine Nat.mul_le_mul hh ?_
      have := Nat.mul_le_mul_left cfg.samples hs
      omega
    rw [fillEdgesCountedR_eq r1 es .nonzero win cfg (Nat.le_trans hb h1),
      fillEdgesCountedR_eq r2 es .nonzero win cfg (Nat.le_trans hb h2)]
  · rfl

/-- **Same mask as the plain fill**: an outline within the cap, filled with room covering the
bound of `strokeFillN_steps_le`, is `Fill.fillEdges es .nonzero win`. -/
theorem strokeFillN_eq_fillEdges (cfg : Config) (room cap : Nat) (es : Array Edge) (win : IRect)
    (hs : es.size ≤ cap) (h : win.height * (cfg.samples * cap + win.width + 1) ≤ room) :
    (strokeFillN cfg room cap es win).1 = fillEdges es .nonzero win cfg := by
  have hw := fillEdgesCounted_w_le es .nonzero win cfg
  have hh := fillEdgesCounted_h_le es .nonzero win cfg
  have hb : (fillEdgesCounted es .nonzero win cfg).1.h *
      (cfg.samples * es.size + (fillEdgesCounted es .nonzero win cfg).1.w + 1) ≤ room := by
    refine Nat.le_trans (Nat.mul_le_mul hh ?_) h
    have := Nat.mul_le_mul_left cfg.samples hs
    omega
  unfold strokeFillN
  simp only [hs, ↓reduceIte]
  rw [fillEdgesCountedR_eq room _ .nonzero win cfg hb]
  rfl

/-- **Work bound of a stroke's fill**: at most `h · (S · strokeEdgeCap + w + 1)` for the window's
height `h` and width `w`, whatever the stroker and the room. -/
theorem strokeFill_steps_le (cfg : Config) (room : Nat) (p : Path) (es : Array Edge)
    (win : IRect) :
    (strokeFill cfg room p es win).2 ≤
      win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) :=
  strokeFillN_steps_le cfg room (strokeEdgeCap cfg p) es win

/-- With `room` covering the bound of `strokeFill_steps_le`, `strokeFill` does not depend on
`room` (it is the plain fill `Fill.fillEdgesCounted`, or the empty mask over the cap). -/
theorem strokeFill_room_eq (cfg : Config) (r1 r2 : Nat) (p : Path) (es : Array Edge)
    (win : IRect)
    (h1 : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ r1)
    (h2 : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ r2) :
    strokeFill cfg r1 p es win = strokeFill cfg r2 p es win :=
  strokeFillN_room_eq cfg r1 r2 (strokeEdgeCap cfg p) es win h1 h2

/-- **Same mask as before task 13.46**: the default stroker's outline filled with enough room
is `Stroke.strokePath`'s coverage mask. -/
theorem strokeFill_default_eq (cfg : Config) (room : Nat) (m : Aff) (win : IRect) (p : Path)
    (s : StrokeStyle)
    (h : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ room) :
    (strokeFill cfg room p (defaultStroke cfg m win p s) win).1 = Stroke.strokePath m p s win cfg :=
  strokeFillN_eq_fillEdges cfg room (strokeEdgeCap cfg p) _ win (defaultStroke_size_le cfg m win p s) h

/-! ## 7. Rendering path items -/

/-- An RGBA8 image, row-major, `4 · w · h` bytes. -/
structure Image where
  /-- Width in pixels. -/
  w : Nat
  /-- Height in pixels. -/
  h : Nat
  /-- RGBA bytes. -/
  data : ByteArray
  deriving Inhabited

/-- Rendering state: page buffer, clip cache, counted work. -/
structure RState where
  /-- RGBA page buffer. -/
  buf : ByteArray
  /-- Clip masks of this page. -/
  cache : ClipCache := {}
  /-- Counted work. -/
  steps : Nat := 0
  /-- The last stroke mask with what it was computed from (task 7.9): the knockout driver paints
  a translucent stroke three times (over its backdrop and opaque over black and white), and a
  stroker's mask depends only on the view, the window, the path and the style's line and CTM
  (`StrokeFn` contract), so the repeats reuse it. -/
  smemo : Option ((Aff × IRect × Path × Content.LineStyle × Content.Matrix) × Mask) := none
  /-- **Render work allowance** (task 13.4b): the counted steps this render may spend. Default
  `noLimit` (charge but never stop). `clipMaskC` is given `room` and stops building a clip
  whose work exceeds it; the page loops skip the remaining items once `steps > limit`
  (`RState.over`). Every painter keeps it (`{ st with … }`). -/
  limit : Nat := noLimit

/-- What is left of the allowance (task 13.4b): `limit − steps` (0 when over). Passed to
`clipMaskC` by every painter. -/
def RState.room (st : RState) : Nat := st.limit - st.steps

/-- The render work allowance is spent: more steps were counted than the limit (task 13.4b).
The page loops stop and mark the page incomplete. -/
def RState.over (st : RState) : Bool := decide (st.limit < st.steps)

/-- Device window of an item: its clip's rectangle (or the page). -/
def itemWindow (W H : Nat) (c : Option Mask) : IRect := clipWindow W H c

/-- Paint one coverage mask: composite it, clipped, over its rectangle ∩ the window. -/
def paintMask (W H : Nat) (st : RState) (cm : Option Mask) (fm : Mask) (color : Color)
    (alpha : Comp) (cc : ClipCache) (s : Nat) : RState :=
  let r := fm.rect.inter (itemWindow W H cm)
  let nb := composite st.buf W fm cm r (deviceRGB color) (compByte alpha)
  { st with buf := nb, cache := cc, steps := st.steps + s + r.width * r.height, smemo := none }

/-- **Fill a stroke within the room, its outline built within the room too** (task 13.54): the
stroker's outline within `room` (`StrokeFn.edgesR`) filled by `strokeFill`; when its construction
stopped, nothing is painted (the empty mask) and the stroke counts `room + 1`, so the page is over
its allowance (as it would have been after building and measuring the whole outline). -/
def strokeFillR (cfg : Config) (stroke : StrokeFn) (room : Nat) (m : Aff) (win : IRect) (p : Path)
    (style : StrokeStyle) : Mask × Nat :=
  match stroke.edgesR room cfg m win p style with
  | some es => strokeFill cfg room p es win
  | none => ({}, room + 1)

/-- The counted steps of `strokeFillR` are within `strokeFill_steps_le`'s bound. -/
theorem strokeFillR_steps_le (cfg : Config) (stroke : StrokeFn) (room : Nat) (m : Aff)
    (win : IRect) (p : Path) (style : StrokeStyle) :
    (strokeFillR cfg stroke room m win p style).2 ≤
      win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) := by
  unfold strokeFillR
  split
  · exact strokeFill_steps_le ..
  · rename_i h
    have := stroke.edgesR_none room cfg m win p style h
    exact this

/-- With `room` covering the bound, `strokeFillR` is the fill of the whole outline. -/
theorem strokeFillR_eq_of_le (cfg : Config) (stroke : StrokeFn) (room : Nat) (m : Aff)
    (win : IRect) (p : Path) (style : StrokeStyle)
    (h : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ room) :
    strokeFillR cfg stroke room m win p style = strokeFill cfg room p (stroke cfg m win p style) win := by
  unfold strokeFillR
  split
  · rename_i es he
    rw [stroke.edgesR_some room cfg m win p style es he]
  · rename_i he
    have := stroke.edgesR_none room cfg m win p style he
    omega

/-- The coverage mask of a stroke and the counted steps of its fill (task 13.46): the last
stroke's mask when the memo `memo` (`RState.smemo`) holds the same key (nothing is filled: 0
steps), else the stroker's outline filled within `room` (`strokeFillR`: since task 13.54 the
outline is built within `room` too). -/
def strokeMask (cfg : Config) (m : Aff) (stroke : StrokeFn)
    (memo : Option ((Aff × IRect × Path × Content.LineStyle × Content.Matrix) × Mask))
    (room : Nat) (win : IRect) (p : Path) (style : StrokeStyle) : Mask × Nat :=
  match memo with
  | some (k, mk) =>
    if k = (m, win, p, style.line, style.ctm) then (mk, 0)
    else strokeFillR cfg stroke room m win p style
  | none => strokeFillR cfg stroke room m win p style

/-- The counted steps of a stroke's mask are within `strokeFill_steps_le`'s bound. -/
theorem strokeMask_steps_le (cfg : Config) (m : Aff) (stroke : StrokeFn)
    (memo : Option ((Aff × IRect × Path × Content.LineStyle × Content.Matrix) × Mask))
    (room : Nat) (win : IRect) (p : Path) (style : StrokeStyle) :
    (strokeMask cfg m stroke memo room win p style).2 ≤
      win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) := by
  unfold strokeMask
  split
  · split
    · exact Nat.zero_le _
    · exact strokeFillR_steps_le ..
  · exact strokeFillR_steps_le ..

/-- With both rooms covering the bound, a stroke's mask does not depend on the room. -/
theorem strokeMask_room_eq (cfg : Config) (m : Aff) (stroke : StrokeFn)
    (memo : Option ((Aff × IRect × Path × Content.LineStyle × Content.Matrix) × Mask))
    (r1 r2 : Nat) (win : IRect) (p : Path) (style : StrokeStyle)
    (h1 : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ r1)
    (h2 : win.height * (cfg.samples * strokeEdgeCap cfg p + win.width + 1) ≤ r2) :
    strokeMask cfg m stroke memo r1 win p style = strokeMask cfg m stroke memo r2 win p style := by
  unfold strokeMask
  rw [strokeFillR_eq_of_le cfg stroke r1 m win p style h1,
    strokeFillR_eq_of_le cfg stroke r2 m win p style h2,
    strokeFill_room_eq cfg r1 r2 p (stroke cfg m win p style) win h1 h2]

/-- Render one display item (fills and strokes; everything else is skipped). A stroke's outline
is filled within what is left of the allowance and its fill steps are charged (task 13.46,
`strokeMask`). -/
def renderItem (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn) (st : RState) :
    DisplayItem → RState
  | .fillPath p rule style clip =>
    let c := clipMaskC cfg m W H st.room st.cache clip
    let f := fillCountedR cfg m (st.room - c.2.2) p rule (itemWindow W H c.1)
    paintMask W H st c.1 f.1 style.color style.alpha c.2.1 (c.2.2 + f.2)
  | .strokePath p style clip =>
    let c := clipMaskC cfg m W H st.room st.cache clip
    let win := itemWindow W H c.1
    let f := strokeMask cfg m stroke st.smemo (st.room - c.2.2) win p style
    { paintMask W H st c.1 f.1 style.color style.alpha c.2.1 (c.2.2 + f.2) with
        smemo := some ((m, win, p, style.line, style.ctm), f.1) }
  | _ => st

/-! ### Item bounds (task 7.2g)

An upper bound, before painting, of the device pixels an item can change: the transparency
driver (`Transparency.Painter.bound`) combines layers only over the union of the bounds of what
was painted into them. Paths: the device bounding box of all their points (control points
included, so the box contains every Bézier curve), rounded outwards plus one pixel of margin
(the anti-aliased coverage of a filled pixel needs the polygon to meet that pixel); clip lists:
the intersection of their paths' boxes (`[]` = the page); everything is intersected with the
page. Strokes by their path's box grown by the pen's reach (`strokeBound`, task 7.9) and their
clip; glyph runs and shadings by their clip only; images by the device box
of their unit square (two pixels of margin, for `Image.place`'s grid fitting) and their clip;
items that paint nothing (`clip`, `unsupported`, …) by the empty rectangle. -/

/-- The empty pixel rectangle. -/
def emptyRect : IRect := ⟨0, 0, 0, 0⟩

/-- Device bounding box of a page-space path through `m`, in pixels, rounded outwards plus a
one-pixel margin; the empty rectangle for a path without points. -/
def pathBound (cfg : Config) (m : Aff) (p : Path) : IRect :=
  let dp := ofContentPath m p cfg
  let pts : Array FPt := dp.foldl (fun acc s => match s with
    | .moveTo q | .lineTo q => acc.push q
    | .curveTo a b q => ((acc.push a).push b).push q
    | .closePath => acc) #[]
  match pts[0]? with
  | none => emptyRect
  | some q0 =>
    let bb := pts.foldl (fun (bb : Int × Int × Int × Int) q =>
      (min bb.1 q.x, min bb.2.1 q.y, max bb.2.2.1 q.x, max bb.2.2.2 q.y)) (q0.x, q0.y, q0.x, q0.y)
    ⟨floorSub bb.1 - 1, floorSub bb.2.1 - 1, ceilSub bb.2.2.1 + 1, ceilSub bb.2.2.2 + 1⟩

/-- Upper bound of a clip list's region: the intersection of its paths' boxes, within the
page. -/
def clipBound (cfg : Config) (m : Aff) (W H : Nat) : Clip → IRect
  | [] => pageRect W H
  | cp :: rest => (pathBound cfg m cp.path).inter (clipBound cfg m W H rest)

/-- Device bound of a stroke (task 7.9): the path's box (`pathBound`) grown on every side by
the pen's reach plus two pixels. In user space every point of the stroke outline lies within
`k · w/2` of the centre line, `k = max(miter limit, 4)` (miter tips are at most `miterLimit · w/2`
from their vertex, the smooth joins of flattened curves at most `smoothMiterLimit = 4` times,
square caps `√2` times, round caps and joins once); the user → subpixel map `L` stretches a
vector `u` to at most `(|a| + |b| + |c| + |d|) · |u|` in either coordinate, and that sum is at
most the product of the sums of the CTM's and the view's linear parts (times 256; computed so,
in integers, as the bound is evaluated several times per item). The hairline pen (zero width,
degenerate CTM) reaches half a pixel. `k` gets 1/64 extra for the stroker's 2⁻¹⁶-grid rounding
of tangents and offsets. -/
def strokeBound (cfg : Config) (m : Aff) (p : Path) (st : StrokeStyle) : IRect :=
  let b := pathBound cfg m p
  let ab := fun (q : Rat) => if q < 0 then -q else q
  let sv : Int := (ab m.a + ab m.b + ab m.c + ab m.d).ceil
  let sc : Int := st.ctm.a.raw.natAbs + st.ctm.b.raw.natAbs + st.ctm.c.raw.natAbs + st.ctm.d.raw.natAbs
  let k : Int := max st.line.miterLimit.raw.natAbs 4000000
  -- reach ≤ (k/10⁶)·(65/64)·(|w|/(2·10⁶))·(sc/10⁶)·sv pixels
  let num := k * 65 * st.line.width.raw.natAbs * sc * sv
  let den : Int := 1000000 * 64 * 2000000 * 1000000
  let e := (num + den - 1) / den + 2
  if b == emptyRect then b else ⟨b.x0 - e, b.y0 - e, b.x1 + e, b.y1 + e⟩

/-- Device box of the unit square through `ctm` then `m`, plus two pixels of margin. -/
def unitBound (m : Aff) (ctm : Content.Matrix) : IRect :=
  let d := Aff.ofMatrix ctm * m
  let ps := [d.apply ⟨0, 0⟩, d.apply ⟨1, 0⟩, d.apply ⟨0, 1⟩, d.apply ⟨1, 1⟩]
  let x0 := ps.foldl (fun a p => min a p.x) (d.apply ⟨0, 0⟩).x
  let y0 := ps.foldl (fun a p => min a p.y) (d.apply ⟨0, 0⟩).y
  let x1 := ps.foldl (fun a p => max a p.x) (d.apply ⟨0, 0⟩).x
  let y1 := ps.foldl (fun a p => max a p.y) (d.apply ⟨0, 0⟩).y
  ⟨x0.floor - 2, y0.floor - 2, x1.ceil + 2, y1.ceil + 2⟩

/-- **Upper bound of the pixels painting `it` changes** (see above), within the page. -/
def itemBound (cfg : Config) (m : Aff) (W H : Nat) : DisplayItem → IRect
  | .fillPath p _ _ clip => (pathBound cfg m p).inter (clipBound cfg m W H clip)
  | .strokePath p st clip => (strokeBound cfg m p st).inter (clipBound cfg m W H clip)
  | .glyphRun _ clip => clipBound cfg m W H clip
  | .image _ ctm _ clip => (unitBound m ctm).inter (clipBound cfg m W H clip)
  | .shading _ _ _ _ clip => clipBound cfg m W H clip
  | _ => emptyRect

/-! ### Filled buffers (task 8.10)

`ByteArray.mk (Array.replicate n v)` first builds an `Array UInt8` of boxed elements (8 bytes
per byte) and then copies it: a transient 9× peak for a page buffer. `filledBuf` pushes one row
into a buffer of its size and appends copies of it into a buffer reserved at the full size
(no reallocation, one `memcpy` per row); `filledBuf_eq` states it has the same bytes. -/

/-- `n` bytes `v` pushed onto `b`. -/
def fillBytes (v : UInt8) : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => fillBytes v n (b.push v)

/-- `fillBytes` appends `n` copies of `v`. -/
theorem fillBytes_data (v : UInt8) (n : Nat) (b : ByteArray) :
    (fillBytes v n b).data = b.data ++ Array.replicate n v := by
  induction n generalizing b with
  | zero => simp [fillBytes]
  | succ n ih =>
    rw [fillBytes, ih, ByteArray.data_push, Array.push_eq_append, Array.append_assoc,
      Array.replicate_succ']

/-- `n` copies of `row` appended to `b`. -/
def appendCopies (row : ByteArray) : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => appendCopies row n (b ++ row)

/-- `appendCopies` of a row of `k` bytes `v` appends `n · k` bytes `v`. -/
theorem appendCopies_data (row : ByteArray) (k : Nat) (v : UInt8)
    (h : row.data = Array.replicate k v) (n : Nat) (b : ByteArray) :
    (appendCopies row n b).data = b.data ++ Array.replicate (n * k) v := by
  induction n generalizing b with
  | zero => simp [appendCopies]
  | succ n ih =>
    rw [appendCopies, ih, ByteArray.data_append, h, Array.append_assoc,
      Array.replicate_append_replicate, Nat.succ_mul, Nat.add_comm k]

/-- `h` rows of `w` bytes `v`: one row pushed, then `h` row copies into a buffer reserved at
`w · h` bytes. -/
def filledBuf (w h : Nat) (v : UInt8) : ByteArray :=
  appendCopies (fillBytes v w (ByteArray.emptyWithCapacity w)) h
    (ByteArray.emptyWithCapacity (w * h))

/-- **Same bytes** as `ByteArray.mk (Array.replicate (w · h) v)`. -/
theorem filledBuf_eq (w h : Nat) (v : UInt8) :
    filledBuf w h v = ByteArray.mk (Array.replicate (w * h) v) := by
  have hr : (fillBytes v w (ByteArray.emptyWithCapacity w)).data = Array.replicate w v := by
    rw [fillBytes_data]; exact Array.empty_append
  have := appendCopies_data _ w v hr h (ByteArray.emptyWithCapacity (w * h))
  rw [Nat.mul_comm h w] at this
  cases hb : filledBuf w h v with
  | mk d =>
    unfold filledBuf at hb
    rw [hb] at this
    simp only at this
    rw [this]; exact congrArg ByteArray.mk Array.empty_append

/-- `filledBuf` has `w · h` bytes. -/
theorem filledBuf_size (w h : Nat) (v : UInt8) : (filledBuf w h v).size = w * h := by
  rw [filledBuf_eq]; simp [ByteArray.size]

/-- An opaque white RGBA buffer of `W · H` pixels (`filledBuf`, task 8.10). -/
def whiteBuf (W H : Nat) : ByteArray := filledBuf (4 * W) H 255

/-- `whiteBuf` is `4 · W · H` bytes 255 (its definition before task 8.10). -/
theorem whiteBuf_eq (W H : Nat) : whiteBuf W H = ByteArray.mk (Array.replicate (4 * W * H) 255) :=
  filledBuf_eq _ _ _

/-- `whiteBuf` has `4 · W · H` bytes. -/
theorem whiteBuf_size (W H : Nat) : (whiteBuf W H).size = 4 * W * H := filledBuf_size _ _ _

#guard filledBuf 3 2 7 == ⟨#[7, 7, 7, 7, 7, 7]⟩ && filledBuf 0 5 1 == .empty &&
  filledBuf 4 0 1 == .empty && whiteBuf 2 3 == ⟨Array.replicate 24 255⟩

/-- Render one item unless the render work allowance is spent (task 13.4b: `st.over`, the
state's steps exceed its `limit`): then the state is returned unchanged. -/
def renderItemL (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn) (st : RState)
    (it : DisplayItem) : RState :=
  if st.limit < st.steps then st else renderItem cfg m W H stroke st it

/-- Render path items onto a white `W × H` page through `m` with the render work allowance `L`
(counted steps), with the final state (task 13.4b). The loop stops painting once `steps > L`
(`RState.over`); each item gets `room = L − steps` for its clip masks (`clipMaskC`), which stop
as soon as they exceed it. -/
def renderItemsCountedAt (L : Nat) (cfg : Config) (m : Aff) (W H : Nat) (items : DisplayList)
    (stroke : StrokeFn := defaultStroke) : RState :=
  items.foldl (renderItemL cfg m W H stroke) { buf := whiteBuf W H, limit := L }

/-- Render path items onto a white `W × H` page through `m`, with the final state, under the
configuration's render work allowance (`Config.renderAllowance`: `max renderStepFloor
(renderStepFactor · W · H)` steps). -/
def renderItemsCounted (cfg : Config) (m : Aff) (W H : Nat) (items : DisplayList)
    (stroke : StrokeFn := defaultStroke) : RState :=
  renderItemsCountedAt (cfg.renderAllowance W H) cfg m W H items stroke

/-- Render path items onto a white `W × H` page through `m`. The page is **incomplete** when
`(renderItemsCounted …).over` (the allowance was spent: the pixels so far). -/
def renderItems (cfg : Config) (m : Aff) (W H : Nat) (items : DisplayList)
    (stroke : StrokeFn := defaultStroke) : Image :=
  ⟨W, H, (renderItemsCounted cfg m W H items stroke).buf⟩

/-- One item preserves the buffer size. -/
theorem renderItem_size (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn) (st : RState)
    (it : DisplayItem) : (renderItem cfg m W H stroke st it).buf.size = st.buf.size := by
  cases it <;> simp only [renderItem, paintMask, composite_size]

/-- Folding items preserves the buffer size. -/
theorem foldl_renderItem_size (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (l : List DisplayItem) (st : RState) :
    (l.foldl (renderItem cfg m W H stroke) st).buf.size = st.buf.size := by
  induction l generalizing st with
  | nil => rfl
  | cons it rest ih => simp only [List.foldl, ih, renderItem_size]

/-- `renderItemL` preserves the buffer size. -/
theorem renderItemL_size (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn) (st : RState)
    (it : DisplayItem) : (renderItemL cfg m W H stroke st it).buf.size = st.buf.size := by
  unfold renderItemL; split
  · rfl
  · exact renderItem_size ..

/-- Folding `renderItemL` preserves the buffer size. -/
theorem foldl_renderItemL_size (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (l : List DisplayItem) (st : RState) :
    (l.foldl (renderItemL cfg m W H stroke) st).buf.size = st.buf.size := by
  induction l generalizing st with
  | nil => rfl
  | cons it rest ih => simp only [List.foldl, ih, renderItemL_size]

/-- **Buffer shape.** The rendered image has exactly `4 · w · h` bytes. -/
theorem renderItems_size (cfg : Config) (m : Aff) (W H : Nat) (items : DisplayList)
    (stroke : StrokeFn) :
    (renderItems cfg m W H items stroke).data.size =
      4 * (renderItems cfg m W H items stroke).w * (renderItems cfg m W H items stroke).h := by
  simp only [renderItems, renderItemsCounted, renderItemsCountedAt]
  rw [← Array.foldl_toList, foldl_renderItemL_size]
  exact whiteBuf_size W H

/-- Cost bound of a stroke on a `W × H` page (task 13.46): the fill of an outline of at most
`strokeEdgeCap` edges over the page (`strokeFill_steps_le`) plus one pass over `W · H` pixels
(the compositing). -/
def strokeCost (cfg : Config) (W H : Nat) (p : Path) : Nat :=
  H * (cfg.samples * strokeEdgeCap cfg p + W + 1) + W * H

/-- Cost bound of one item on a `W × H` page: its clip, its path (fills) or its outline's fill
and compositing (strokes, `strokeCost`, task 13.46; the stroker's own construction of the
outline is 7.2b's bound and not counted). -/
def itemCost (cfg : Config) (W H : Nat) : DisplayItem → Nat
  | .fillPath p _ _ clip => clipCost cfg W H clip + pathCost cfg W H p
  | .strokePath p _ clip => clipCost cfg W H clip + strokeCost cfg W H p
  | _ => 0

/-- The compositing rectangle of an item is inside the page. -/
theorem paint_area_le (W H : Nat) (fm : Mask) (cm : Option Mask) :
    (fm.rect.inter (itemWindow W H cm)).width * (fm.rect.inter (itemWindow W H cm)).height ≤
      W * H := by
  have h1 := IRect.inter_width_le_right fm.rect (itemWindow W H cm)
  have h2 := IRect.inter_height_le_right fm.rect (itemWindow W H cm)
  have h3 := clipWindow_width_le W H cm
  have h4 := clipWindow_height_le W H cm
  simp only [itemWindow] at h1 h2 ⊢
  exact Nat.mul_le_mul (by omega) (by omega)

/-- One item adds at most `itemCost` to the counted work. -/
theorem renderItem_steps_le (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (st : RState) (it : DisplayItem) :
    (renderItem cfg m W H stroke st it).steps ≤ st.steps + itemCost cfg W H it := by
  cases it with
  | fillPath p rule style clip =>
    simp only [renderItem, paintMask, itemCost, pathCost]
    have h0 := clipMaskC_steps_le cfg m W H st.room st.cache clip
    have h1 := fillCountedR_steps_le cfg m (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
      p rule (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1)
    have hw := clipWindow_width_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have hh := clipWindow_height_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have ha := paint_area_le W H
      (fillCountedR cfg m (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2) p rule
        (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1)).1
      (clipMaskC cfg m W H st.room st.cache clip).1
    simp only [itemWindow] at h1 ha ⊢
    generalize (clipMaskC cfg m W H st.room st.cache clip) = c at *
    generalize (fillCountedR cfg m (st.room - c.2.2) p rule (clipWindow W H c.1)) = f at *
    generalize (clipWindow W H c.1).width = cw at *
    generalize (clipWindow W H c.1).height = ch at *
    have e1 : ch * (cfg.samples * (cfg.segCap * p.segs.size + 1) + cw + 1) ≤
        H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) :=
      Nat.mul_le_mul hh (by omega)
    omega
  | strokePath p style clip =>
    simp only [renderItem, paintMask, itemCost, strokeCost]
    have h0 := clipMaskC_steps_le cfg m W H st.room st.cache clip
    have h1 := strokeMask_steps_le cfg m stroke st.smemo
      (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
      (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1) p style
    have hw := clipWindow_width_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have hh := clipWindow_height_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have ha := paint_area_le W H
      (strokeMask cfg m stroke st.smemo (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
        (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1) p style).1
      (clipMaskC cfg m W H st.room st.cache clip).1
    simp only [itemWindow] at h1 ha ⊢
    generalize (clipMaskC cfg m W H st.room st.cache clip) = c at *
    generalize (strokeMask cfg m stroke st.smemo (st.room - c.2.2) (clipWindow W H c.1) p style) = f at *
    generalize (clipWindow W H c.1).width = cw at *
    generalize (clipWindow W H c.1).height = ch at *
    have e1 : ch * (cfg.samples * strokeEdgeCap cfg p + cw + 1) ≤
        H * (cfg.samples * strokeEdgeCap cfg p + W + 1) :=
      Nat.mul_le_mul hh (by omega)
    omega
  | _ => simp [renderItem, itemCost]

/-- `renderItemL`: at most `itemCost` more work (nothing when over). -/
theorem renderItemL_steps_le (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (st : RState) (it : DisplayItem) :
    (renderItemL cfg m W H stroke st it).steps ≤ st.steps + itemCost cfg W H it := by
  unfold renderItemL; split
  · omega
  · exact renderItem_steps_le ..

/-- Folding items: the work is at most the sum of the item costs. -/
theorem foldl_renderItemL_steps_le (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (l : List DisplayItem) (st : RState) :
    (l.foldl (renderItemL cfg m W H stroke) st).steps ≤
      st.steps + (l.map (itemCost cfg W H)).sum := by
  induction l generalizing st with
  | nil => simp
  | cons it rest ih =>
    simp only [List.foldl, List.map, List.sum_cons]
    have := ih (renderItemL cfg m W H stroke st it)
    have := renderItemL_steps_le cfg m W H stroke st it
    omega

/-- **S3 for a page of path items.** The counted work (clip masks, fills, compositing) is at
most the sum over the items of `itemCost`, i.e. `O(#items × (#clip paths + 1) × (W·H +
H · (S · segCap · #segments)))`, with `segCap = max 1 cfg.curveSegCap` (`Limits.curveSegCap`)
and `W, H ≤ cfg.maxPageSide` for a page (`pageSize_le`), whatever the allowance `L`. -/
theorem renderItemsCountedAt_steps_le (L : Nat) (cfg : Config) (m : Aff) (W H : Nat)
    (items : DisplayList) (stroke : StrokeFn) :
    (renderItemsCountedAt L cfg m W H items stroke).steps ≤
      (items.toList.map (itemCost cfg W H)).sum := by
  simp only [renderItemsCountedAt]
  rw [← Array.foldl_toList]
  have := foldl_renderItemL_steps_le cfg m W H stroke items.toList
    { buf := whiteBuf W H, limit := L }
  simpa using this

/-- `renderItemsCounted_steps_le` for the configuration's allowance. -/
theorem renderItemsCounted_steps_le (cfg : Config) (m : Aff) (W H : Nat) (items : DisplayList)
    (stroke : StrokeFn) :
    (renderItemsCounted cfg m W H items stroke).steps ≤
      (items.toList.map (itemCost cfg W H)).sum :=
  renderItemsCountedAt_steps_le _ cfg m W H items stroke

/-! ### The render work allowance (task 13.4b)

**One inner unit.** `ItemUnit cfg W H U it` says every inner unit of `it` costs at most `U`: one
clip level (`pathCost` of a clip path), the item's own path (a fill: `pathCost`, i.e. the fill's
bound `h · (S · E + w + 1)` plus the compositing) or its outline's fill and compositing (a
stroke: `strokeCost`, task 13.46; the construction of the outline is 7.2b's bound). `renderItemsCountedAt_steps_le_limit`: the counted work of a
render with allowance `L` is at most `L + U`; `renderItemsCountedAt_eq_of_le`: when `Σ itemCost`
is within the allowance the render is the unbounded one, whatever the allowance. -/

/-- Every inner unit of the item costs at most `U` (see above). -/
def ItemUnit (cfg : Config) (W H U : Nat) : DisplayItem → Prop
  | .fillPath p _ _ clip => pathCost cfg W H p ≤ U ∧ ∀ cp ∈ clip, pathCost cfg W H cp.path ≤ U
  | .strokePath p _ clip => strokeCost cfg W H p ≤ U ∧ ∀ cp ∈ clip, pathCost cfg W H cp.path ≤ U
  | _ => True

/-- **The allowance bound for one item**: the work is at most `room` plus one inner unit. The
clip stops at `room + (one level)` and, when it stops, paints nothing (its mask is empty:
`clipMaskC_empty_of_over`); when it does not, the item's own fill adds at most one unit. -/
theorem renderItem_steps_le_room (cfg : Config) (m : Aff) (W H U : Nat) (stroke : StrokeFn)
    (st : RState) (it : DisplayItem) (hU : ItemUnit cfg W H U it) :
    (renderItem cfg m W H stroke st it).steps ≤ st.steps + st.room + U := by
  cases it with
  | fillPath p rule style clip =>
    obtain ⟨hp, hc⟩ := hU
    simp only [renderItem, paintMask]
    have h0 := clipMaskC_steps_le_room cfg m W H st.room U st.cache clip hc
    have h1 := fillCountedR_steps_le cfg m (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
      p rule (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1)
    have ha := paint_area_le W H
      (fillCountedR cfg m (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2) p rule
        (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1)).1
      (clipMaskC cfg m W H st.room st.cache clip).1
    have hcut := clipMaskC_empty_of_over cfg m W H st.room st.cache clip
    have hw := clipWindow_width_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have hh := clipWindow_height_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    simp only [itemWindow] at h1 ha ⊢
    generalize (clipMaskC cfg m W H st.room st.cache clip) = c at *
    generalize (fillCountedR cfg m (st.room - c.2.2) p rule (clipWindow W H c.1)) = f at *
    by_cases hov : st.room < c.2.2
    · have he := hcut hov
      have hh0 : (clipWindow W H c.1).height = 0 := by rw [he]; exact emptyMask_window_height W H
      have hw0 : (clipWindow W H c.1).width = 0 := by rw [he]; exact emptyMask_window_width W H
      have hr := IRect.inter_width_le_right f.1.rect (clipWindow W H c.1)
      have hw' : (f.1.rect.inter (clipWindow W H c.1)).width = 0 := by omega
      rw [hh0, Nat.zero_mul] at h1
      rw [hw', Nat.zero_mul]
      omega
    · generalize (clipWindow W H c.1).width = cw at *
      generalize (clipWindow W H c.1).height = ch at *
      have e1 : ch * (cfg.samples * (cfg.segCap * p.segs.size + 1) + cw + 1) ≤
          H * (cfg.samples * (cfg.segCap * p.segs.size + 1) + W + 1) :=
        Nat.mul_le_mul hh (by omega)
      simp only [pathCost] at hp
      omega
  | strokePath p style clip =>
    obtain ⟨hp, hc⟩ := hU
    simp only [renderItem, paintMask]
    have h0 := clipMaskC_steps_le_room cfg m W H st.room U st.cache clip hc
    have h1 := strokeMask_steps_le cfg m stroke st.smemo
      (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
      (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1) p style
    have ha := paint_area_le W H
      (strokeMask cfg m stroke st.smemo (st.room - (clipMaskC cfg m W H st.room st.cache clip).2.2)
        (itemWindow W H (clipMaskC cfg m W H st.room st.cache clip).1) p style).1
      (clipMaskC cfg m W H st.room st.cache clip).1
    have hcut := clipMaskC_empty_of_over cfg m W H st.room st.cache clip
    have hw := clipWindow_width_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    have hh := clipWindow_height_le W H (clipMaskC cfg m W H st.room st.cache clip).1
    simp only [itemWindow] at h1 ha ⊢
    generalize (clipMaskC cfg m W H st.room st.cache clip) = c at *
    generalize (strokeMask cfg m stroke st.smemo (st.room - c.2.2) (clipWindow W H c.1) p style) = f at *
    by_cases hov : st.room < c.2.2
    · have he := hcut hov
      have hh0 : (clipWindow W H c.1).height = 0 := by rw [he]; exact emptyMask_window_height W H
      have hw0 : (clipWindow W H c.1).width = 0 := by rw [he]; exact emptyMask_window_width W H
      have hr := IRect.inter_width_le_right f.1.rect (clipWindow W H c.1)
      have hw' : (f.1.rect.inter (clipWindow W H c.1)).width = 0 := by omega
      rw [hh0, Nat.zero_mul] at h1
      rw [hw', Nat.zero_mul]
      omega
    · generalize (clipWindow W H c.1).width = cw at *
      generalize (clipWindow W H c.1).height = ch at *
      have e1 : ch * (cfg.samples * strokeEdgeCap cfg p + cw + 1) ≤
          H * (cfg.samples * strokeEdgeCap cfg p + W + 1) :=
        Nat.mul_le_mul hh (by omega)
      simp only [strokeCost] at hp
      omega
  | _ => simp only [renderItem]; omega

/-- `paintMask` keeps the render work allowance (it only updates `buf`, `cache`, `steps` and
`smemo`). -/
theorem paintMask_limit (W H : Nat) (st : RState) (cm : Option Mask) (fm : Mask) (color : Color)
    (alpha : Comp) (cc : ClipCache) (s : Nat) :
    (paintMask W H st cm fm color alpha cc s).limit = st.limit := by
  -- `unfold` first: a bare `rfl` (or `simp only [paintMask]`) makes the kernel take about 20 s
  -- on this projection; after the unfolding it checks at once.
  unfold paintMask; rfl

/-- Updating the stroke memo keeps the render work allowance. -/
theorem with_smemo_limit (x : RState)
    (v : Option ((Aff × IRect × Path × Content.LineStyle × Content.Matrix) × Mask)) :
    ({ x with smemo := v }).limit = x.limit := rfl

/-- Painting an item keeps the render work allowance.

Proved case by case through `paintMask_limit` and `with_smemo_limit`, not by
`simp [renderItem, paintMask]` or `rfl`: those proof terms make the kernel compare unfolded
renders (about 35 s and 9.7 GB for the `simp` proof, about 20 s for `rfl` on the stroke case),
more memory than a macOS CI runner has (2026-12-04). -/
theorem renderItem_limit (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn) (st : RState)
    (it : DisplayItem) : (renderItem cfg m W H stroke st it).limit = st.limit := by
  cases it with
  | fillPath => exact paintMask_limit ..
  | strokePath => exact (with_smemo_limit _ _).trans (paintMask_limit ..)
  | _ => rfl

/-- `renderItemL` keeps the render work allowance. -/
theorem renderItemL_limit (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (st : RState) (it : DisplayItem) : (renderItemL cfg m W H stroke st it).limit = st.limit := by
  unfold renderItemL; split
  · rfl
  · exact renderItem_limit ..

/-- Folding `renderItemL` keeps the allowance, and the work stays within `limit + U`: the work
of one item started within the allowance is at most `room + U` (`renderItem_steps_le_room`), an
item started beyond it is not painted. -/
theorem foldl_renderItemL_steps_le_limit (cfg : Config) (m : Aff) (W H U : Nat)
    (stroke : StrokeFn) (l : List DisplayItem) (hl : ∀ it ∈ l, ItemUnit cfg W H U it) :
    ∀ (st : RState), st.steps ≤ st.limit + U →
      (l.foldl (renderItemL cfg m W H stroke) st).steps ≤ st.limit + U ∧
        (l.foldl (renderItemL cfg m W H stroke) st).limit = st.limit := by
  induction l with
  | nil => intro st h; exact ⟨h, rfl⟩
  | cons it rest ih =>
    intro st h
    simp only [List.foldl]
    have hit : ItemUnit cfg W H U it := hl it (by simp)
    have hrest : ∀ x ∈ rest, ItemUnit cfg W H U x := fun x hx => hl x (by simp [hx])
    have hlim := renderItemL_limit cfg m W H stroke st it
    have hstep : (renderItemL cfg m W H stroke st it).steps ≤ st.limit + U := by
      unfold renderItemL
      split
      · exact h
      · rename_i hn
        have := renderItem_steps_le_room cfg m W H U stroke st it hit
        simp only [RState.room] at this
        omega
    have := ih hrest (renderItemL cfg m W H stroke st it) (by omega)
    exact ⟨Nat.le_trans this.1 (by omega), by rw [this.2, hlim]⟩

/-- **The render work allowance (task 13.4b).** A render of path items with allowance `L` counts
at most `L + U` steps, `U` bounding one inner unit of every item (`ItemUnit`: a clip level, a
fill's `pathCost`, a stroke's `strokeCost`): the work is at most the allowance plus one inner
unit, not one item's. -/
theorem renderItemsCountedAt_steps_le_limit (L : Nat) (cfg : Config) (m : Aff) (W H U : Nat)
    (items : DisplayList) (stroke : StrokeFn)
    (hU : ∀ it ∈ items.toList, ItemUnit cfg W H U it) :
    (renderItemsCountedAt L cfg m W H items stroke).steps ≤ L + U := by
  simp only [renderItemsCountedAt]
  rw [← Array.foldl_toList]
  exact (foldl_renderItemL_steps_le_limit cfg m W H U stroke items.toList hU
    { buf := whiteBuf W H, limit := L } (by simp)).1

/-- One item started within both allowances is painted identically under either (the allowance
only enters through `room`, and `clipMaskC` ignores it when it covers `clipCost`). -/
theorem renderItem_with_limit (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (st : RState) (it : DisplayItem) (L2 : Nat)
    (h1 : st.steps + itemCost cfg W H it ≤ st.limit) (h2 : st.steps + itemCost cfg W H it ≤ L2) :
    renderItem cfg m W H stroke { st with limit := L2 } it =
      { renderItem cfg m W H stroke st it with limit := L2 } := by
  cases it with
  | fillPath p rule style clip =>
    simp only [itemCost] at h1 h2
    have := clipMaskC_room_eq cfg m W H (st.limit - st.steps) (L2 - st.steps) st.cache clip
      (by omega) (by omega)
    have hc := clipMaskC_steps_le cfg m W H (L2 - st.steps) st.cache clip
    simp only [renderItem, paintMask, RState.room, this, itemWindow]
    generalize clipMaskC cfg m W H (L2 - st.steps) st.cache clip = c at *
    rw [fillCountedR_eq_of_pathCost cfg m W H (L2 - st.steps - c.2.2) p rule c.1 (by omega),
      fillCountedR_eq_of_pathCost cfg m W H (st.limit - st.steps - c.2.2) p rule c.1 (by omega)]
  | strokePath p style clip =>
    simp only [itemCost, strokeCost] at h1 h2
    have := clipMaskC_room_eq cfg m W H (st.limit - st.steps) (L2 - st.steps) st.cache clip
      (by omega) (by omega)
    have hc := clipMaskC_steps_le cfg m W H (L2 - st.steps) st.cache clip
    simp only [renderItem, paintMask, RState.room, this, itemWindow]
    generalize clipMaskC cfg m W H (L2 - st.steps) st.cache clip = c at *
    have hw := clipWindow_width_le W H c.1
    have hh := clipWindow_height_le W H c.1
    have e1 : (clipWindow W H c.1).height *
        (cfg.samples * strokeEdgeCap cfg p + (clipWindow W H c.1).width + 1) ≤
        H * (cfg.samples * strokeEdgeCap cfg p + W + 1) :=
      Nat.mul_le_mul hh (by omega)
    rw [strokeMask_room_eq cfg m stroke st.smemo (L2 - st.steps - c.2.2)
      (st.limit - st.steps - c.2.2) (clipWindow W H c.1) p style (by omega) (by omega)]
  | _ => simp [renderItem]

/-- Folding `renderItemL` from states that differ only in the allowance, both covering the
whole list's cost: the same final state, up to the allowance. -/
theorem foldl_renderItemL_with_limit (cfg : Config) (m : Aff) (W H : Nat) (stroke : StrokeFn)
    (l : List DisplayItem) :
    ∀ (st : RState) (L2 : Nat), st.steps + (l.map (itemCost cfg W H)).sum ≤ st.limit →
      st.steps + (l.map (itemCost cfg W H)).sum ≤ L2 →
      l.foldl (renderItemL cfg m W H stroke) { st with limit := L2 } =
        { l.foldl (renderItemL cfg m W H stroke) st with limit := L2 } := by
  induction l with
  | nil => intro st L2 _ _; rfl
  | cons it rest ih =>
    intro st L2 h1 h2
    simp only [List.map, List.sum_cons] at h1 h2
    simp only [List.foldl]
    have n1 : ¬ (st.limit < st.steps) := by omega
    have n2 : ¬ (({ st with limit := L2 } : RState).limit < ({ st with limit := L2 } : RState).steps) := by
      simp only; omega
    have e1 : renderItemL cfg m W H stroke st it = renderItem cfg m W H stroke st it := by
      unfold renderItemL; simp only [n1, ite_false]
    have e2 : renderItemL cfg m W H stroke { st with limit := L2 } it =
        renderItem cfg m W H stroke { st with limit := L2 } it := by
      unfold renderItemL; simp only [n2, ite_false]
    rw [e2, e1, renderItem_with_limit cfg m W H stroke st it L2 (by omega) (by omega)]
    have hs := renderItem_steps_le cfg m W H stroke st it
    have hl := renderItem_limit cfg m W H stroke st it
    exact ih (renderItem cfg m W H stroke st it) L2 (by omega) (by omega)

/-- **No behaviour change when the allowance is not exceeded (task 13.4b).** If the sum of the
item costs is within both allowances `L1` and `L2`, the renders with allowance `L1` and `L2` are
the same, up to the allowance field: in particular `renderItemsCountedAt L1` is the unbounded
render (`L2 = noLimit`) whenever `Σ itemCost ≤ L1`, and a page whose counted work stays within
its allowance (`renderItemsCounted_steps_le`) is never cut. -/
theorem renderItemsCountedAt_eq_of_le (L1 L2 : Nat) (cfg : Config) (m : Aff) (W H : Nat)
    (items : DisplayList) (stroke : StrokeFn)
    (h1 : (items.toList.map (itemCost cfg W H)).sum ≤ L1)
    (h2 : (items.toList.map (itemCost cfg W H)).sum ≤ L2) :
    { renderItemsCountedAt L1 cfg m W H items stroke with limit := L2 } =
      renderItemsCountedAt L2 cfg m W H items stroke := by
  simp only [renderItemsCountedAt, ← Array.foldl_toList]
  have := foldl_renderItemL_with_limit cfg m W H stroke items.toList
    { buf := whiteBuf W H, limit := L1 } L2 (by simpa using h1) (by simpa using h2)
  exact this.symm

/-! ## 8. Pages -/

/-- Pixel size of a page box at zoom `z` and rotation `r`: `⌈screenSize⌉`, each side capped at
`side` (`Config.maxPageSide`, `Limits.maxPageSide`; default `16384`, `16384² = 2²⁸ =
Limits.maxImagePixels`). A larger page is cropped (documented degradation). -/
def pageSize (side : Nat) (z : Rat) (r : Doc.Rotation) (bx : Box) : Nat × Nat :=
  let s := screenSize z r bx
  (min side s.1.ceil.toNat, min side s.2.ceil.toNat)

/-- **Render the path items of a page** at zoom `zoom` (pixels per page unit) and user rotation
`rot` (added to the page's `/Rotate`), onto its CropBox, white background. Strokes go through
`strokeMask` (default: 7.2b's stroker). The raster caps come from `cfg` (`Config.ofLimits`). -/
def renderPaths (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation) (items : DisplayList)
    (strokeMask : StrokeFn := defaultStroke) (cfg : Config := {}) : Image :=
  let r := rotAdd page.rotate rot
  let bx := Box.ofRect page.cropBox
  let sz := pageSize cfg.maxPageSide zoom r bx
  renderItems cfg (viewMatrix zoom r bx) sz.1 sz.2 items strokeMask

/-- **Buffer shape** of a rendered page: `4 · w · h` bytes. -/
theorem renderPaths_size (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation)
    (items : DisplayList) (strokeMask : StrokeFn) (cfg : Config) :
    (renderPaths page zoom rot items strokeMask cfg).data.size =
      4 * (renderPaths page zoom rot items strokeMask cfg).w *
        (renderPaths page zoom rot items strokeMask cfg).h :=
  renderItems_size _ _ _ _ _ _

/-- The page is at most `side` (`Limits.maxPageSide`) pixels wide and tall. -/
theorem pageSize_le (side : Nat) (z : Rat) (r : Doc.Rotation) (bx : Box) :
    (pageSize side z r bx).1 ≤ side ∧ (pageSize side z r bx).2 ≤ side := by
  simp only [pageSize]; constructor <;> exact Nat.min_le_left _ _

/-! ## 9. Checks -/

/-- A closed page-space polygon through integer points. -/
private def polyP (pts : List (Int × Int)) : Path :=
  let pt := fun (x y : Int) => (⟨Content.Fixed.ofInt x, Content.Fixed.ofInt y⟩ : Content.Point)
  match pts with
  | [] => {}
  | (x, y) :: rest =>
    ⟨(#[Content.Segment.moveTo (pt x y)] ++
      (rest.map fun (a, b) => Content.Segment.lineTo (pt a b)).toArray).push .closePath⟩

/-- Axis-aligned rectangle `[x0, x1] × [y0, y1]`. -/
private def rectP (x0 y0 x1 y1 : Int) : Path := polyP [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]

private def gray (n : Nat) : Color :=
  .gray (Comp.ofFixed (Content.Fixed.div (Content.Fixed.ofInt n) (Content.Fixed.ofInt 100)))

-- Identity device transform (device = page coordinates, y down): the tests use it directly.
private def idm : Aff := Aff.id

private def px (img : Image) (x y : Nat) : Nat × Nat × Nat :=
  let i := 4 * (y * img.w + x)
  (getB img.data i, getB img.data (i + 1), getB img.data (i + 2))

#guard mul255 255 255 == 255 && mul255 128 255 == 128 && mul255 0 200 == 0 && mul255 128 128 == 64
#guard compByte (Comp.ofFixed (Content.Fixed.div Content.Fixed.one (Content.Fixed.ofInt 2))) == 128
-- Rectangle [2,18]² clipped by [5,10]²: exactly the 5×5 clip square is painted black.
#guard
  let img := renderItems {} idm 20 20
    #[.fillPath (rectP 2 2 18 18) .nonzero { color := gray 0, alpha := Comp.one } [⟨rectP 5 5 10 10, .nonzero⟩]]
  px img 5 5 == (0, 0, 0) && px img 9 9 == (0, 0, 0) && px img 4 5 == (255, 255, 255) &&
    px img 10 9 == (255, 255, 255) && px img 3 3 == (255, 255, 255) &&
    img.data.size == 4 * 20 * 20
-- Gray 0.5 fill → 128.
#guard px (renderItems {} idm 4 4 #[.fillPath (rectP 0 0 4 4) .nonzero { color := gray 50, alpha := Comp.one } []])
    1 1 == (128, 128, 128)
-- Mask intersection coverage ≤ operands, cache reuse on a shared clip; a zero-size cache
-- (`Limits.clipCacheSize := 0`) never hits but renders the same image.
#guard
  let c : Clip := [⟨rectP 1 1 6 6, .nonzero⟩]
  let it := DisplayItem.fillPath (rectP 0 0 8 8) .nonzero { color := gray 0, alpha := Comp.one } c
  (renderItemsCounted {} idm 8 8 #[it, it, it]).cache.hits == 2 &&
    (renderItemsCounted (Config.ofLimits { clipCacheSize := 0 }) idm 8 8 #[it, it, it]).cache.hits
      == 0 &&
    (renderItems (Config.ofLimits { clipCacheSize := 0 }) idm 8 8 #[it, it, it]).data ==
      (renderItems {} idm 8 8 #[it, it, it]).data
-- Task 13.46: a stroke charges its outline's fill (more than the compositing of the page),
-- paints `Stroke.strokePath`'s mask when the allowance covers it, and with an allowance below
-- its fill is not rasterized (white page). Since task 13.54 its outline is built against the
-- room as well: below the fill's count the construction stops and the stroke counts `room + 1`
-- (101 here), no longer the fill's count.
#guard
  let p := polyP [(2, 3), (37, 8), (4, 20), (36, 36), (3, 37)]
  let st : StrokeStyle := { color := gray 0, alpha := Comp.one, line := { width := Content.Fixed.ofInt 2 },
                            ctm := Content.Matrix.identity }
  let it := DisplayItem.strokePath p st []
  let full := renderItemsCountedAt noLimit {} idm 40 40 #[it]
  let fit := renderItemsCountedAt full.steps {} idm 40 40 #[it]
  let cut := renderItemsCountedAt 100 {} idm 40 40 #[it]
  let win : IRect := ⟨0, 0, 40, 40⟩
  full.steps > 40 * 40 && fit.buf == full.buf && fit.steps == full.steps &&
    full.buf != whiteBuf 40 40 && cut.buf == whiteBuf 40 40 && cut.steps == 101 &&
    (strokeFill {} noLimit p (defaultStroke {} idm win p st) win).1.data ==
      (Stroke.strokePath idm p st win {}).data &&
    (strokeFill {} 0 p (defaultStroke {} idm win p st) win).1.data.toList.all (· == 0)
-- The page side cap crops: a 30 × 10 box at zoom 1 with `maxPageSide := 8` is 8 × 8.
#guard pageSize 8 1 .r0 ⟨0, 0, 30, 10⟩ == (8, 8) && pageSize 16384 1 .r0 ⟨0, 0, 30, 10⟩ == (30, 10)

end SafePdf.Core.Raster.Clip
