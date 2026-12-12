import SafePdf.Core.Raster.Glyph

/-!
# Region render: a window of a page from one preparation (task 16.9, issue #38)

Plan.md §6 Phase 16 ("Deep zoom": the visible part of a page rendered in tiles at full
resolution), §3 (the core stays pure and total), §5.1 (the same renderer, no second
implementation), §10 (layout). Design: ledger Decisions "16.8" (d) and (e).

## Preparation and windows

`Glyph.renderDocPage` does two things: it **prepares** the page (decodes the content into a
display list with the fonts' advances, loads the glyph programs, the annotation appearances,
the tiling cells, the Type 3 charprocs, the images at their drawn extents and the shadings)
and then **paints** the display list once (`Glyph.renderPage`, i.e. `Glyph.renderItems`
through the page → device matrix `viewMatrix`).

* `prepareDocPage` runs the preparation alone and returns a `PreparedPage`: the page, zoom,
  rotation, raster configuration, the page's `Glyph.PageFonts` (fonts, glyph sources,
  decoded images, shadings, tilings) and the display list. It is the same code as
  `Glyph.renderDocPage` up to the final paint (`renderDocPage_eq_prepare` proves the two
  agree: the full render *is* "prepare, then paint the whole page").
* `renderWindow pp x y w h` paints the prepared display list once through
  `regionMatrix view x y = view · translate(−x, −y)` (row-vector convention: the view acts
  first) onto a white `w × h` buffer: pixel `(i, j)` of the window is pixel `(x + i, y + j)`
  of the page (`regionMatrix_apply`). Images keep the extents the preparation decoded them
  at: a translation does not change the drawn scale, so a window samples exactly the decoded
  pixels the whole page does. The stroke geometry table (`Glyph.pageGeoTable`) is made for
  the window's matrix, as the whole page makes it for its own.
* **Culling.** `prepareDocPage` also records per item an upper bound of the page pixels it
  paints (`itemBounds`: `Clip.itemBound` for paths, images and shadings; the device box of a
  glyph run's outlines, grown by the stroke's reach, for outline fonts). A window paints only
  the items whose bound meets it (`PreparedPage.windowItems`); the whole-page window paints
  all of them. Measured (2026-12-10, compiled, text-heavy arXiv pages): a 512² tile at zoom 8
  went from 21–24 ms on average (worst 47 ms) to 1.5–2.1 ms (worst 5.7 ms), against 70–95 ms
  for the whole page at zoom 1; the bounds add ≈ 10 ms to a preparation.
* `renderRegion` checks the window first: it lies inside the page's **uncropped** pixel box
  (`fullPageSize`: `⌈screenSize⌉` without the `Limits.maxPageSide` crop of `Clip.pageSize`;
  a tiled page may be far larger than a whole-page buffer could be) and holds at most
  `maxRegionPixels` pixels (2²⁰, four 512 × 512 tiles). Otherwise it returns an error value
  (`Error.limitExceeded .imagePixels` for a too-large window, `Error.unsupported` for a window
  past the page). It never panics and never clips silently.
* `renderDocPageRegion` = `prepareDocPage` then `renderRegion`, for a single window.

A caller rendering many tiles of one view (the worker of task 16.11) keeps one
`PreparedPage` and calls `renderRegion` per tile.

## Theorems

* `renderWindow_size`, `renderRegion_size`: the buffer has `4 · w · h` bytes, `w`, `h` as
  asked.
* `renderRegion_pixels`: a rendered window has at most `maxRegionPixels` pixels;
  `renderRegion_inside`: it lies inside the uncropped page box; `renderRegion_ok`: every
  window that passes the check renders.
* `regionMatrix_zero`, `renderWindow_origin`: the window `(0, 0, W, H)` with the page's
  (cropped) size is `Glyph.renderPage` of the page — `renderDocPage_eq_prepare` then states
  that `Glyph.renderDocPage` is unchanged: prepare, then the full window.
* `pageSize_eq_min`, `pageSize_le_full`: `Clip.pageSize` is `fullPageSize` cropped to the
  side cap, so the whole-page window lies inside the uncropped box.

Byte equality of a window with the same crop of the whole render is not a theorem (the
rasterizer's integer rounding commutes with integer translations, but the proof would have to
go through every painter); suite `region-render` checks it on golden and adversarial pages at
several zooms and rotations.

## Tile-exact painters (task 16.9b)

Three painters start their work where their painted rectangle starts, and a window cuts that
rectangle: images (`Image.place` steps per pixel from a row's start), axial and radial
shadings (`Shading.axialRows`/`radialRows` likewise; `Shading.paintRadial` normalises over
the rectangle) and tiling patterns (`Tiling` mode A truncates an instance's device origin
toward zero, as MuPDF; its instance caps count the instances over the rectangle). A window
therefore carries the page's pixel box in its own coordinates in its configuration
(`windowCfg`: `Fill.Config.page = some ⟨−x, −y, W − x, H − y⟩`; the whole-page window keeps
`none`, so `Glyph.renderDocPage` is untouched). With it, each painter computes the rectangle
the whole page would use from geometry alone (`Tiling.clipRectIn`, `Tiling.fillMaskRectIn`,
`Tiling.strokeMaskRectIn`) and starts its integer stepping at that rectangle's column, so it
visits the window's pixels with the whole page's values; tiling truncates `v + ox` and
subtracts `ox` (`ox` the window's page column) and checks its caps against the whole page's
instance count. Tiling cells and Type 3 glyphs are buffers of their own: `Glyph.renderItemG`
gives their painter `page := none`.

## The last painter paths (task 16.9c)

* Text in a shading- or tiling-pattern colour: `Glyph.runMasks` computes each pattern-painted
  run mask's whole-page rectangle (mask ∩ clip, with the page box as the window) and
  `Glyph.paintAll` passes it to `Shading.paintPattern` and `Tiling.paintTilingMask` (whose
  caps then count the whole page's instances).
* A cell buffer that is only a part of the layer the whole page renders gets that layer's
  rectangle as its page box (`Tiling.CellPainter`'s first argument, `Tiling.cellLayer`'s `rp`;
  `Glyph.cellRender` sets `Fill.Config.page` from it): tiling cells above
  `Tiling.maxCellPixels` (mode B renders each instance over its visible part; its cap counts the
  whole page's instances) and Type 3 glyph layers cut by the window (`Type3.drawGlyph`, which
  also checks the layer cap on the whole layer).
* Type 3 image glyphs drawn by `Type3.placeNoFit` start their rows at the whole page's column
  (`Image.rowLoopAt` anchored at the whole page's clip window).

Suite `region-render` accepts no difference.
-/

namespace SafePdf.Core.Raster.Region

open SafePdf SafePdf.Core
open SafePdf.Core.Content
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Glyph
open SafePdf.Core.Text (FontTable)

/-! ## 1. The page's pixel box and the window matrix -/

/-- The **uncropped** pixel size of a page box at zoom `z` and rotation `r`: `⌈screenSize⌉`
per side, without `Clip.pageSize`'s `Limits.maxPageSide` crop. Windows of a tiled page lie
inside it. -/
def fullPageSize (z : Rat) (r : Doc.Rotation) (bx : Box) : Nat × Nat :=
  let s := screenSize z r bx
  (s.1.ceil.toNat, s.2.ceil.toNat)

/-- `Clip.pageSize` is the uncropped size with each side capped at `side`. -/
theorem pageSize_eq_min (side : Nat) (z : Rat) (r : Doc.Rotation) (bx : Box) :
    Clip.pageSize side z r bx =
      (min side (fullPageSize z r bx).1, min side (fullPageSize z r bx).2) := rfl

/-- The (cropped) page buffer lies inside the uncropped pixel box. -/
theorem pageSize_le_full (side : Nat) (z : Rat) (r : Doc.Rotation) (bx : Box) :
    (Clip.pageSize side z r bx).1 ≤ (fullPageSize z r bx).1 ∧
      (Clip.pageSize side z r bx).2 ≤ (fullPageSize z r bx).2 := by
  rw [pageSize_eq_min]; exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- The page → window matrix of the window whose top-left corner is page pixel `(x, y)`:
`view` then the translation by `(−x, −y)` (row-vector convention, `Aff.apply_mul`). -/
def regionMatrix (view : Aff) (x y : Nat) : Aff :=
  view * Aff.translate (-(x : Rat)) (-(y : Rat))

/-- A page point lands in the window `x` columns and `y` rows before where it lands on the
page: window pixel `(i, j)` is page pixel `(x + i, y + j)`. -/
theorem regionMatrix_apply (view : Aff) (x y : Nat) (p : Pt) :
    (regionMatrix view x y).apply p = ⟨(view.apply p).x - x, (view.apply p).y - y⟩ := by
  rw [regionMatrix, Aff.apply_mul]
  simp only [Aff.apply, Aff.translate, Pt.mk.injEq]
  constructor <;> grind

/-- The window at the origin has the page's own matrix. -/
theorem regionMatrix_zero (view : Aff) : regionMatrix view 0 0 = view := by
  apply Aff.ext' <;> simp only [regionMatrix, Aff.mul_def, Aff.mul, Aff.translate] <;> grind

/-! ## 2. Prepared pages -/

/-- A page prepared for rendering (`prepareDocPage`): everything `Glyph.renderDocPage` loads
before it paints. Windows of it are painted by `renderWindow` / `renderRegion`. -/
structure PreparedPage where
  /-- The page. -/
  page : Doc.Page
  /-- Zoom (pixels per page unit). -/
  zoom : Rat
  /-- The user rotation (added to the page's `/Rotate`). -/
  rot : Doc.Rotation
  /-- Raster configuration (caps from `Limits`). -/
  cfg : Fill.Config
  /-- Fonts, glyph sources, decoded images, shadings and tilings of the page. -/
  fonts : PageFonts
  /-- The display list: page content then annotation appearances. -/
  items : DisplayList
  /-- Per item, an upper bound of the page pixels painting it changes in the whole-page view
  (`itemBounds`); `none`: never skipped. Used to skip items that miss a window. -/
  bounds : Array (Option Fill.IRect) := #[]

/-- The displayed rotation of a prepared page: its `/Rotate` plus the user rotation. -/
def PreparedPage.rotation (pp : PreparedPage) : Doc.Rotation := rotAdd pp.page.rotate pp.rot

/-- The page → device matrix of the whole page (as `Glyph.renderPage`). -/
def PreparedPage.view (pp : PreparedPage) : Aff :=
  viewMatrix pp.zoom pp.rotation (Box.ofRect pp.page.cropBox)

/-- The page's uncropped pixel box `(W, H)`: windows lie inside it. -/
def PreparedPage.fullSize (pp : PreparedPage) : Nat × Nat :=
  fullPageSize pp.zoom pp.rotation (Box.ofRect pp.page.cropBox)

/-- The size of the whole-page buffer `Glyph.renderDocPage` paints (cropped to
`Limits.maxPageSide` per side). -/
def PreparedPage.pageSize (pp : PreparedPage) : Nat × Nat :=
  Clip.pageSize pp.cfg.maxPageSide pp.zoom pp.rotation (Box.ofRect pp.page.cropBox)

/-- The whole page, painted as `Glyph.renderDocPagePartialW` paints it, with whether the render
work allowance was spent (task 13.4b, `PageRender.exceeded`). -/
def PreparedPage.renderFullR (pp : PreparedPage) : PageRender :=
  renderPageR pp.page pp.zoom pp.rot pp.fonts pp.items pp.cfg
    (Clip.tableStroke (pageGeoTable pp.cfg pp.view pp.items))

/-- The whole page's pixels (`renderFullR`'s image; all of them when it is not exceeded). -/
def PreparedPage.renderFull (pp : PreparedPage) : Clip.Image :=
  renderPage pp.page pp.zoom pp.rot pp.fonts pp.items pp.cfg
    (Clip.tableStroke (pageGeoTable pp.cfg pp.view pp.items))

/-- The whole page's pixels are `renderFullR`'s. -/
theorem PreparedPage.renderFullR_image (pp : PreparedPage) : pp.renderFullR.image = pp.renderFull :=
  rfl

/-! ## 3. Item bounds (culling) -/

/-- Device bounding box, in pixels, of a device path's points (control points included) plus a
one-pixel margin; `Clip.emptyRect` for a path without points (as `Clip.pathBound`). -/
def dpathBound (dp : Fill.DPath) : Fill.IRect :=
  let pts : Array Fill.FPt := dp.foldl (fun acc s => match s with
    | .moveTo q | .lineTo q => acc.push q
    | .curveTo a b q => ((acc.push a).push b).push q
    | .closePath => acc) #[]
  match pts[0]? with
  | none => Clip.emptyRect
  | some q0 =>
    let bb := pts.foldl (fun (bb : Int × Int × Int × Int) q =>
      (min bb.1 q.x, min bb.2.1 q.y, max bb.2.2.1 q.x, max bb.2.2.2 q.y)) (q0.x, q0.y, q0.x, q0.y)
    ⟨Fill.floorSub bb.1 - 1, Fill.floorSub bb.2.1 - 1, Fill.ceilSub bb.2.2.1 + 1,
      Fill.ceilSub bb.2.2.2 + 1⟩

/-- The reach of a stroke beyond its centre line through `m`, in whole pixels plus two (the
formula of `Clip.strokeBound`). -/
def strokeReach (m : Aff) (st : StrokeStyle) : Int :=
  let ab := fun (q : Rat) => if q < 0 then -q else q
  let sv : Int := (ab m.a + ab m.b + ab m.c + ab m.d).ceil
  let sc : Int := st.ctm.a.raw.natAbs + st.ctm.b.raw.natAbs + st.ctm.c.raw.natAbs + st.ctm.d.raw.natAbs
  let k : Int := max st.line.miterLimit.raw.natAbs 4000000
  let num := k * 65 * st.line.width.raw.natAbs * sc * sv
  let den : Int := 1000000 * 64 * 2000000 * 1000000
  (num + den - 1) / den + 2

/-- **Item bounds** of a display list in the view `view` over a `W × H` page: for paths,
images and shadings `Clip.itemBound` (the bound the transparency layers already rely on); for a
glyph run with an outline font the device box of its glyph outlines (`Glyph.runPath`, the path
the painter fills) grown by the stroke's reach when the mode strokes, within its clip's bound;
for a run that paints nothing (modes 3 and 7, no glyph source) the empty rectangle; for a
Type 3 run its clip's bound. Every other item (groups, soft masks, clips, markers) gets `none`
and is never skipped. -/
def itemBounds (cfg : Fill.Config) (view : Aff) (W H : Nat) (pf : PageFonts) (items : DisplayList) :
    Array (Option Fill.IRect) :=
  (items.foldl (fun (acc : Array (Option Fill.IRect) × Cache) it =>
    match it with
    | .glyphRun r clip =>
      match (pf.sources.get r.font).bind (·.t3) with
      | some _ => (acc.1.push (some (Clip.itemBound cfg view W H it)), acc.2)
      | none =>
        if !r.renderMode.paints then (acc.1.push (some Clip.emptyRect), acc.2) else
        match pf.source r.font with
        | none => (acc.1.push (some Clip.emptyRect), acc.2)
        | some gs =>
          let (dp, cache) := runPath cfg view (pf.fonts.get r.font) (Text.fontKey r.font) gs r acc.2
          let b := dpathBound dp
          let e := if TextRenderMode.strokes r.renderMode then strokeReach view r.stroke else 0
          let b := if b == Clip.emptyRect then b else ⟨b.x0 - e, b.y0 - e, b.x1 + e, b.y1 + e⟩
          (acc.1.push (some (b.inter (Clip.clipBound cfg view W H clip))), cache)
    | .fillPath .. | .strokePath .. | .image .. | .shading .. =>
      (acc.1.push (some (Clip.itemBound cfg view W H it)), acc.2)
    | _ => (acc.1.push none, acc.2)) (#[], {})).1

/-- Does a bound meet the window `(x, y, w, h)` (page pixels)? `none` always does. -/
def meetsWindow (x y w h : Nat) : Option Fill.IRect → Bool
  | none => true
  | some b =>
    let r := b.inter ⟨x, y, x + w, y + h⟩
    r.width != 0 && r.height != 0

/-- Culling applies while the page's pixel box stays within half the rasterizer's coordinate
range per side (`Fill.Config.coordLimit`, in 1/256 px): no clamped coordinate can then reach a
window. -/
def PreparedPage.cullable (pp : PreparedPage) : Bool :=
  2 * 256 * pp.fullSize.1 ≤ pp.cfg.coordLimit && 2 * 256 * pp.fullSize.2 ≤ pp.cfg.coordLimit

/-- The items a window paints: all of them for the whole-page window (origin, at least the
page's buffer size) or a page too large to cull; otherwise those whose bound
(`PreparedPage.bounds`) meets the window. An item that misses the window changes none of its
pixels (its bound is an upper bound of what it paints in the whole page, and a window is the
same page shifted by whole pixels); suite `region-render` checks the result byte for byte. -/
def PreparedPage.windowItems (pp : PreparedPage) (x y w h : Nat) : DisplayList :=
  if (x == 0 && y == 0 && pp.pageSize.1 ≤ w && pp.pageSize.2 ≤ h) || !pp.cullable then pp.items
  else Id.run do
    let mut out : DisplayList := #[]
    for h' : i in [0:pp.items.size] do
      let it := pp.items[i]'(Membership.get_elem_helper h' rfl)
      if meetsWindow x y w h (pp.bounds[i]?.getD none) then out := out.push it
    return out

/-- **Prepare a page of an opened document** for rendering: exactly the loading steps of
`Glyph.renderDocPage` (content with the fonts' advances, annotation appearances, glyph
programs, tiling cells, Type 3 charprocs, images at their drawn extents in the whole-page
view, shadings), charging `budget` the same way, without painting. Total. -/
def prepareDocPage (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config := Fill.Config.ofLimits limits)
    (subst : Subst.SubstFonts := {}) (oc : Option Doc.OptionalContent.State := none) :
    (Except Error PreparedPage) × Filter.Budget :=
  -- The body is `Glyph.renderDocPagePartialW`'s up to its final `renderPageR` call
  -- (`renderDocPagePartialW_eq_prepare` keeps the two in step).
  let (ocs, budget) := Text.ocStateFor limits doc budget oc
  match Text.extractDocPage limits doc page budget {} (some ocs) with
  | (.error e, b) => (.error e, b)
  | (.ok pt, b) =>
    let (ap, b) := Annot.docAnnots limits doc page pt.fonts (Annot.Budget.after limits pt) b
      (some ocs)
    let items := pt.items ++ ap.items
    let (srcs, b) := loadSources limits (Text.docSource limits doc) b (page.resources.getD []) 0 subst
    let (srcs, b) := ap.roots.foldl (fun (acc : SourceTable × Filter.Budget) r =>
      let (t, b) := loadSources limits (Text.docSource limits doc) acc.2 r.2 r.1 subst; (acc.1 ++ t, b)) (srcs, b)
    let (tls, ft, b, _) := Tiling.loadTilingsWith
      (fun (ft : FontTable × SourceTable) => Text.textEnv limits (Text.docSource limits doc) ft.1 ocs)
      (fun ft b num res =>
        let (fonts, b) := Annot.loadAnnotFonts limits (Text.docSource limits doc) b ft.1 [(num, res)]
        let (t, b) := loadSources limits (Text.docSource limits doc) b res num subst
        ((fonts, ft.2 ++ t), b))
      (ap.fonts, srcs) b ()
      { ops := limits.maxOpsPerPage - pt.ops - ap.ops, forms := limits.maxFormsPerPage - pt.forms - ap.forms }
      (page.resources.getD []) items
    let (srcs, b, _, _) := loadType3 (Text.textEnv limits (Text.docSource limits doc) ft.1 ocs) b ()
      tls.budget (page.resources.getD []) ft.2
    let all := items ++ tls.cellItems ++ type3Items srcs
    let view := viewMatrix zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)
    let exts := Image.imageExtents limits.maxXObjectDepth view items
      (tls.cellItems ++ type3Items srcs)
    let imageSource := Text.docSource limits doc
    let (imgs, b) := Image.loadImages limits imageSource b (page.resources.getD []) all exts .document
    let (imgs, b) := imgs.loadInlineJPXFrom imageSource b (some view) items
    let (imgs, b) := imgs.loadInlineJPXFrom imageSource b none (tls.cellItems ++ type3Items srcs)
    let (shs, b) := Shading.loadShadings limits (Text.docSource limits doc) b (page.resources.getD []) all
    let pf : PageFonts :=
      { fonts := tabulateWidths ft.1, sources := srcs, images := imgs, shadings := shs,
        tilings := tls, fallback := hailMarySource subst }
    let full := fullPageSize zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)
    (.ok { page, zoom, rot, cfg, items, fonts := pf,
           bounds := itemBounds cfg view full.1 full.2 pf items }, b)

/-- **`Glyph.renderDocPagePartialW` is unchanged** (task 13.4b's render with the stop reason):
it is `prepareDocPage` followed by the whole-page paint (`renderWindow_origin`: the window
`(0, 0, W, H)`), with the same budget. -/
theorem renderDocPagePartialW_eq_prepare (limits : Limits) (doc : Doc.Doc) (page : Doc.Page)
    (zoom : Rat) (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config)
    (subst : Subst.SubstFonts) (oc : Option Doc.OptionalContent.State) :
    renderDocPagePartialW limits doc page zoom rot budget cfg subst oc =
      match prepareDocPage limits doc page zoom rot budget cfg subst oc with
      | (.ok pp, b) => (.ok pp.renderFullR, b)
      | (.error e, b) => (.error e, b) := by
  unfold renderDocPagePartialW prepareDocPage
  generalize Text.ocStateFor limits doc budget oc = q
  obtain ⟨ocs, b0⟩ := q
  dsimp only
  obtain ⟨r, b⟩ := Text.extractDocPage limits doc page b0 {} (some ocs)
  cases r with
  | error e => rfl
  | ok pt => rfl

/-- **`Glyph.renderDocPage` is unchanged**: on the document with its object-stream call window
(`Doc.Doc.withWindow`, task 13.57), it is `prepareDocPage` followed by the whole-page paint;
a page whose render work allowance was spent is `limitExceeded .renderWork` (task 13.4b). -/
theorem renderDocPage_eq_prepare (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config) (subst : Subst.SubstFonts)
    (oc : Option Doc.OptionalContent.State) :
    renderDocPage limits doc page zoom rot budget cfg subst oc =
      match prepareDocPage limits doc.withWindow page zoom rot budget cfg subst oc with
      | (.ok pp, b) =>
        if pp.renderFullR.exceeded then (.error (.limitExceeded .renderWork), b)
        else (.ok pp.renderFull, b)
      | (.error e, b) => (.error e, b) := by
  unfold renderDocPage renderDocPagePartial
  rw [renderDocPagePartialW_eq_prepare]
  rcases prepareDocPage limits doc.withWindow page zoom rot budget cfg subst oc with ⟨r, b⟩
  cases r <;> rfl

/-! ## 4. Windows -/

/-- Is `(x, y, w, h)` the whole-page window (origin, at least the page buffer's size)? -/
def PreparedPage.isWhole (pp : PreparedPage) (x y w h : Nat) : Bool :=
  x == 0 && y == 0 && pp.pageSize.1 ≤ w && pp.pageSize.2 ≤ h

/-- The raster configuration of a window (task 16.9b): the page's own for the whole-page
window; otherwise with `Fill.Config.page` set to the page's uncropped pixel box in the window's
coordinates, `⟨−x, −y, W − x, H − y⟩`, so the painters that step from their rectangle's corner
(images, axial and radial shadings, tiling instance origins) start where the whole page does. -/
def PreparedPage.windowCfg (pp : PreparedPage) (x y w h : Nat) : Fill.Config :=
  if pp.isWhole x y w h then pp.cfg
  else { pp.cfg with page := some ⟨-(x : Int), -(y : Int), (pp.fullSize.1 : Int) - x,
    (pp.fullSize.2 : Int) - y⟩ }

/-- **Paint a window** of a prepared page: the display list once through
`regionMatrix pp.view x y` onto a white `w × h` buffer, with the window's configuration
(`PreparedPage.windowCfg`; no checks: `renderRegion` checks the window). -/
def renderWindow (pp : PreparedPage) (x y w h : Nat) : Clip.Image :=
  let m := regionMatrix pp.view x y
  let items := pp.windowItems x y w h
  let cfg := pp.windowCfg x y w h
  ⟨w, h, (renderItems cfg m w h pp.fonts items
    (Clip.tableStroke (pageGeoTable cfg m items))).rs.buf⟩

/-- **Paint a window** with the stop reason (task 13.4b): `renderWindow`'s pixels and whether
the window's render work allowance (`Fill.Config.renderAllowance w h`, as a page of the
window's size) was spent. A culled window (`PreparedPage.windowItems`) paints fewer items, so
a tile can complete where the whole page stops; the pixels it does paint are the whole
render's. -/
def renderWindowR (pp : PreparedPage) (x y w h : Nat) : PageRender :=
  let m := regionMatrix pp.view x y
  let items := pp.windowItems x y w h
  let cfg := pp.windowCfg x y w h
  let s := renderItems cfg m w h pp.fonts items (Clip.tableStroke (pageGeoTable cfg m items))
  ⟨⟨w, h, s.rs.buf⟩, s.exceeded⟩

/-- `renderWindowR`'s pixels are `renderWindow`'s. -/
theorem renderWindowR_image (pp : PreparedPage) (x y w h : Nat) :
    (renderWindowR pp x y w h).image = renderWindow pp x y w h := rfl

/-- **Buffer shape** of a window: `w × h` pixels, `4 · w · h` bytes. -/
theorem renderWindow_size (pp : PreparedPage) (x y w h : Nat) :
    (renderWindow pp x y w h).w = w ∧ (renderWindow pp x y w h).h = h ∧
      (renderWindow pp x y w h).data.size = 4 * w * h := by
  refine ⟨rfl, rfl, ?_⟩
  exact renderItems_size ..

/-- **The full page is the window `(0, 0, W, H)`**: with the whole-page buffer size, the
window at the origin is the whole-page render `Glyph.renderDocPage` returns. -/
theorem renderWindow_origin (pp : PreparedPage) :
    renderWindow pp 0 0 pp.pageSize.1 pp.pageSize.2 = pp.renderFull := by
  have hi : pp.windowItems 0 0 pp.pageSize.1 pp.pageSize.2 = pp.items := by
    simp [PreparedPage.windowItems]
  have hc : pp.windowCfg 0 0 pp.pageSize.1 pp.pageSize.2 = pp.cfg := by
    simp [PreparedPage.windowCfg, PreparedPage.isWhole]
  simp only [renderWindow, hi, hc, regionMatrix_zero]
  rfl

/-- Most pixels of one window: 2²⁰ (four 512 × 512 tiles, `tileSide` of task 16.8; 4 MiB of
RGBA). -/
def maxRegionPixels : Nat := 1048576

/-- A window `(x, y, w, h)` is acceptable: inside the page's uncropped pixel box, at most
`maxRegionPixels` pixels. -/
def PreparedPage.windowOk (pp : PreparedPage) (x y w h : Nat) : Bool :=
  w * h ≤ maxRegionPixels && x + w ≤ pp.fullSize.1 && y + h ≤ pp.fullSize.2

/-- **Render a window** of a prepared page: `renderWindow` when the window lies inside the
page's uncropped pixel box and has at most `maxRegionPixels` pixels; otherwise an error value
(`.limitExceeded .imagePixels` for a too-large window, `.unsupported` for one past the page).
An empty window (`w = 0` or `h = 0`) inside the page is an empty image. -/
def renderRegion (pp : PreparedPage) (x y w h : Nat) : Except Error Clip.Image :=
  if w * h ≤ maxRegionPixels then
    if x + w ≤ pp.fullSize.1 && y + h ≤ pp.fullSize.2 then .ok (renderWindow pp x y w h)
    else .error (.unsupported "region outside the page")
  else .error (.limitExceeded .imagePixels)

/-- **Render a window with the stop reason** (task 13.4b): as `renderRegion`, with
`renderWindowR`. The worker's `renderRegion` answers with it (`complete` is the negation of
`exceeded`). -/
def renderRegionR (pp : PreparedPage) (x y w h : Nat) : Except Error PageRender :=
  if w * h ≤ maxRegionPixels then
    if x + w ≤ pp.fullSize.1 && y + h ≤ pp.fullSize.2 then .ok (renderWindowR pp x y w h)
    else .error (.unsupported "region outside the page")
  else .error (.limitExceeded .imagePixels)

/-- `renderRegionR`'s pixels are `renderRegion`'s (same checks, same errors). -/
theorem renderRegionR_image (pp : PreparedPage) (x y w h : Nat) :
    (renderRegionR pp x y w h).map (·.image) = renderRegion pp x y w h := by
  unfold renderRegionR renderRegion
  split
  · split <;> rfl
  · rfl

/-- A rendered window is `renderWindow` of an acceptable window. -/
theorem renderRegion_eq {pp : PreparedPage} {x y w h : Nat} {img : Clip.Image}
    (hr : renderRegion pp x y w h = .ok img) :
    pp.windowOk x y w h = true ∧ img = renderWindow pp x y w h := by
  simp only [renderRegion] at hr
  split at hr
  · split at hr
    · rename_i h1 h2
      cases hr
      simp only [PreparedPage.windowOk, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
      exact ⟨⟨⟨h1, h2.1⟩, h2.2⟩, trivial⟩
    · cases hr
  · cases hr

/-- Every acceptable window renders. -/
theorem renderRegion_ok (pp : PreparedPage) (x y w h : Nat) (hw : pp.windowOk x y w h = true) :
    renderRegion pp x y w h = .ok (renderWindow pp x y w h) := by
  simp only [PreparedPage.windowOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  simp only [renderRegion, hw.1.1, ↓reduceIte, hw.1.2, hw.2, decide_true, Bool.and_self]

/-- **Buffer shape** of a rendered window: `w × h` as asked, `4 · w · h` bytes. -/
theorem renderRegion_size {pp : PreparedPage} {x y w h : Nat} {img : Clip.Image}
    (hr : renderRegion pp x y w h = .ok img) :
    img.w = w ∧ img.h = h ∧ img.data.size = 4 * img.w * img.h := by
  obtain ⟨-, rfl⟩ := renderRegion_eq hr
  obtain ⟨h1, h2, h3⟩ := renderWindow_size pp x y w h
  exact ⟨h1, h2, by rw [h1, h2]; exact h3⟩

/-- **Window bound**: a rendered window has at most `maxRegionPixels` pixels. -/
theorem renderRegion_pixels {pp : PreparedPage} {x y w h : Nat} {img : Clip.Image}
    (hr : renderRegion pp x y w h = .ok img) : img.w * img.h ≤ maxRegionPixels := by
  obtain ⟨hw, -⟩ := renderRegion_eq hr
  obtain ⟨rfl, rfl, -⟩ := renderRegion_size hr
  simp only [PreparedPage.windowOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.1.1

/-- A rendered window lies inside the page's uncropped pixel box. -/
theorem renderRegion_inside {pp : PreparedPage} {x y w h : Nat} {img : Clip.Image}
    (hr : renderRegion pp x y w h = .ok img) :
    x + w ≤ pp.fullSize.1 ∧ y + h ≤ pp.fullSize.2 := by
  obtain ⟨hw, -⟩ := renderRegion_eq hr
  simp only [PreparedPage.windowOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨hw.1.2, hw.2⟩

/-- **Render one window of a page of an opened document** (`Glyph.renderDocPageRegion` of
the ledger): `prepareDocPage` then `renderRegion`. To render several windows of one view,
prepare once and call `renderRegion` per window. -/
def renderDocPageRegion (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (x y w h : Nat)
    (cfg : Fill.Config := Fill.Config.ofLimits limits) (subst : Subst.SubstFonts := {})
    (oc : Option Doc.OptionalContent.State := none) : (Except Error Clip.Image) × Filter.Budget :=
  match prepareDocPage limits doc page zoom rot budget cfg subst oc with
  | (.ok pp, b) => (renderRegion pp x y w h, b)
  | (.error e, b) => (.error e, b)

/-! ## 5. Checks -/

-- A Letter page at zoom 8: 4896 × 6336 uncropped, 4896 × 6336 under the default side cap,
-- and 16384-capped at zoom 30.
#guard fullPageSize 8 .r0 ⟨0, 0, 612, 792⟩ == (4896, 6336) &&
  fullPageSize 8 .r90 ⟨0, 0, 612, 792⟩ == (6336, 4896) &&
  Clip.pageSize 16384 30 .r0 ⟨0, 0, 612, 792⟩ == (16384, 16384) &&
  fullPageSize 30 .r0 ⟨0, 0, 612, 792⟩ == (18360, 23760)
-- A 512² tile fits the window bound with room for four.
#guard 512 * 512 * 4 == maxRegionPixels
-- Window pixel (i, j) is page pixel (x + i, y + j).
#guard (regionMatrix (viewMatrix 2 .r0 ⟨0, 0, 100, 100⟩) 30 50).apply ⟨10, 90⟩ == ⟨-10, -30⟩

end SafePdf.Core.Raster.Region
