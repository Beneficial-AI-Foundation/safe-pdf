import SafePdf
import SafePdf.Core.Raster.Region
import SafePdf.Shell.Fonts
import Tests.RasterGlyph
import Tests.RasterTiling

/-!
# Region render: every tile equals the same crop of the whole page (tasks 16.9, 16.9b, 16.9c)

Plan.md §6 Phase 16 ("Deep zoom", issue #38), ledger Decisions "16.8" (d). For each page
(golden and adversarial files on disk, plus hand-built pages for the painters the files do not
reach), at several zooms and all four rotations, the page is prepared once
(`Region.prepareDocPage`, with the system's substitute fonts when found), painted whole
(`Region.renderWindow pp 0 0 W H` over the uncropped box), and cut into a grid of tiles
rendered by `Region.renderRegion` from the same preparation. Every tile must equal the same
crop of the whole render **byte for byte**; a difference fails with its tile, the number of
differing pixels (and the largest channel delta), the first one and its two values. There is
no tolerance: since task 16.9b the painters that step from their rectangle's corner (images,
axial and radial shadings, tiling-pattern instance origins and instance caps) start where the
whole page does (`Fill.Config.page`), and since task 16.9c so do text in a shading or tiling
pattern colour (the run mask's page rectangle, `Glyph.runMasks`), mode-B tiling cells (cells
above `Tiling.maxCellPixels`, rendered over their visible part with the whole layer as the
cell painter's page box) and Type 3 glyphs (image glyphs anchored at the whole page's clip
window, glyph layers cut by the window painted as parts of the whole layer). Tiles go through
`Region.renderRegion`, so item culling (`PreparedPage.windowItems`) is checked too.

Corpus pages join when present (`corpus/files`, git-ignored): two arXiv papers by default; with
`SAFEPDF_REGION_CORPUS=<dir>` the first page of every PDF there, also at zoom 4 (2026-12-10,
task 16.9b: 81 corpus pages, 18474 tiles, all byte-equal; before it, 206 differed; task 16.9c:
19212 tiles in that run, suite pages included, all byte-equal).

Also checked: the whole-page window equals `Glyph.renderDocPage` (the actual function, at
the first configuration of each file); `Region.renderDocPageRegion` equals the prepared
tile; windows past the page or above `Region.maxRegionPixels` are refused with error values;
an empty window is an empty image.
-/

namespace SafePdf.Tests.RegionRender

open SafePdf SafePdf.Core
open SafePdf.Core.Raster
open SafePdf.Core.Raster.Region
open SafePdf.Tests.CFFText (strmObj)

/-- A render configuration: zoom and user rotation. -/
structure Conf where
  /-- Zoom. -/
  zoom : Rat
  /-- User rotation. -/
  rot : Doc.Rotation
  /-- Tile side of the grid. -/
  side : Nat

/-- The configurations every page is checked at: integer, fractional and odd zooms, all
rotations, tile sides that are and are not powers of two. -/
def confs : List Conf :=
  [ ⟨1, .r0, 128⟩, ⟨3 / 2, .r90, 100⟩, ⟨237 / 100, .r180, 256⟩, ⟨7 / 3, .r270, 173⟩ ]

/-- Fewer, smaller configurations for the hand-built 200 × 200 pages (more zoom). -/
def smallConfs : List Conf :=
  [ ⟨1, .r0, 64⟩, ⟨3, .r90, 128⟩, ⟨413 / 100, .r180, 200⟩, ⟨5, .r270, 256⟩ ]

/-- First differing pixel of two RGBA rows, as `(index, a, b)`. -/
def firstDiff (a b : ByteArray) : Option (Nat × List Nat × List Nat) := Id.run do
  for i in [0:a.size / 4] do
    let pa := (List.range 4).map fun k => Clip.getB a (4 * i + k)
    let pb := (List.range 4).map fun k => Clip.getB b (4 * i + k)
    if pa != pb then return some (i, pa, pb)
  return none

/-- Differing pixels of two RGBA rows of the same length and the largest channel delta. -/
def diffCount (a b : ByteArray) : Nat × Nat := Id.run do
  let mut n := 0
  let mut d := 0
  for i in [0:a.size / 4] do
    let mut differs := false
    for k in [0:4] do
      let u := Clip.getB a (4 * i + k)
      let v := Clip.getB b (4 * i + k)
      if u != v then
        differs := true
        d := max d (if u < v then v - u else u - v)
    if differs then n := n + 1
  return (n, d)

/-- How tile `t` (window `(x, y)`) differs from the same crop of `full`. -/
structure TileDiff where
  /-- Differing pixels, page coordinates. -/
  pixels : Array (Nat × Nat)
  /-- Largest channel delta. -/
  delta : Nat
  /-- The first differing pixel's value in the tile. -/
  tileV : List Nat
  /-- Its value in the whole page. -/
  pageV : List Nat

/-- Compare tile `t` (window `(x, y)`) with the crop of `full`: `none` when byte-equal. -/
def compareTile (full t : Clip.Image) (x y : Nat) : Option TileDiff := Id.run do
  let mut px : Array (Nat × Nat) := #[]
  let mut d := 0
  let mut first : Option (List Nat × List Nat) := none
  for j in [0:t.h] do
    let tr := t.data.extract (4 * j * t.w) (4 * (j + 1) * t.w)
    let o := 4 * ((y + j) * full.w + x)
    let fr := full.data.extract o (o + 4 * t.w)
    if tr != fr then
      for i in [0:t.w] do
        let a := (List.range 4).map fun k => Clip.getB tr (4 * i + k)
        let b := (List.range 4).map fun k => Clip.getB fr (4 * i + k)
        if a != b then
          px := px.push (x + i, y + j)
          if first.isNone then first := some (a, b)
          for (u, v) in a.zip b do d := max d (if u < v then v - u else u - v)
  match first with
  | none => return none
  | some (a, b) => return some ⟨px, d, a, b⟩

/-- Statistics of one run: tiles compared and failures. -/
structure Stats where
  /-- Tiles compared. -/
  tiles : Nat := 0
  /-- Failures (tiles differing, errors). -/
  fails : Nat := 0

/-- Add two statistics. -/
def Stats.add (a b : Stats) : Stats :=
  { tiles := a.tiles + b.tiles, fails := a.fails + b.fails }

/-- Check one prepared page at one configuration: whole page, then every tile of the grid.
`docRender`: also compare the whole window with `Glyph.renderDocPage`'s image. Every tile must
equal the same crop of the whole page byte for byte. -/
def checkPage (name : String) (pp : PreparedPage) (c : Conf) (docRender : Option Clip.Image) :
    IO Stats := do
  let report (s : String) : IO Unit := IO.println s!"  FAIL region-render: {name} {s}"
  let (W, H) := pp.fullSize
  let full := renderWindow pp 0 0 W H
  let mut st : Stats := {}
  if let some img := docRender then
    if !(img.w == W && img.h == H && img.data == full.data) then
      report s!"whole window ({W}×{H}) differs from renderDocPage ({img.w}×{img.h})"
      st := { st with fails := st.fails + 1 }
  let mut y := 0
  while y < H do
    let h := min c.side (H - y)
    let mut x := 0
    while x < W do
      let w := min c.side (W - x)
      match renderRegion pp x y w h with
      | .error e =>
        report s!"tile ({x}, {y}, {w}, {h}) refused: {repr e}"
        st := { st with fails := st.fails + 1 }
      | .ok t =>
        st := { st with tiles := st.tiles + 1 }
        if !(t.w == w && t.h == h && t.data.size == 4 * w * h) then
          report s!"tile ({x}, {y}) has shape {t.w}×{t.h}, {t.data.size} bytes"
          st := { st with fails := st.fails + 1 }
        else if let some dd := compareTile full t x y then
          report s!"zoom {c.zoom} rot {repr c.rot}: tile ({x}, {y}, {w}, {h}): {dd.pixels.size} pixels differ (max delta {dd.delta}), first {dd.pixels[0]?} tile {dd.tileV} vs page {dd.pageV}"
          st := { st with fails := st.fails + 1 }
      x := x + c.side
    y := y + c.side
  return st

/-- Prepare page `p` of `d` at `c` (substitute fonts `subst`). -/
def prepare (d : Doc.Doc) (p : Doc.Page) (c : Conf) (subst : Subst.SubstFonts) :
    Except Error PreparedPage :=
  (prepareDocPage {} d p c.zoom c.rot (Filter.Budget.init {}) (subst := subst)).1

/-- `Glyph.renderDocPage` refuses page `p` at `c` with the same error `e`. -/
def sameRefusal (d : Doc.Doc) (p : Doc.Page) (c : Conf) (subst : Subst.SubstFonts) (e : Error) :
    Bool :=
  match (Glyph.renderDocPage {} d p c.zoom c.rot (Filter.Budget.init {}) (subst := subst)).1 with
  | .error e' => (repr e').pretty == (repr e).pretty
  | .ok _ => false

/-- Check a document (its first `maxPages` pages) at every configuration of `cs`. -/
def checkDoc (name : String) (bytes : ByteArray) (cs : List Conf) (subst : Subst.SubstFonts)
    (maxPages : Nat := 2) : IO Stats := do
  match Doc.openDoc {} bytes with
  | .error e =>
    IO.println s!"  FAIL region-render: {name} does not open: {repr e}"
    return { fails := 1 }
  | .ok d =>
    let mut st : Stats := {}
    let mut first := true
    for (p, k) in (d.pages.toList.take maxPages).zipIdx do
      for c in cs do
        match prepare d p c subst with
        | .error e =>
          -- A page the renderer refuses is refused the same way by `renderDocPage`.
          if !sameRefusal d p c subst e then
            IO.println s!"  FAIL region-render: {name} p{k}: prepare refused but renderDocPage did not"
            st := { st with fails := st.fails + 1 }
        | .ok pp =>
          let docImg := if first then
              (Glyph.renderDocPage {} d p c.zoom c.rot (Filter.Budget.init {}) (subst := subst)).1.toOption
            else none
          if first && docImg.isNone then
            IO.println s!"  FAIL region-render: {name}: renderDocPage refused a page prepareDocPage accepted"
            st := { st with fails := st.fails + 1 }
          first := false
          let s ← checkPage s!"{name} p{k}" pp c docImg
          st := st.add s
    return st

/-- Files on disk: path and the configurations they are checked at. -/
def files : List (String × List Conf) :=
  [ ("Tests/golden/text/latin.pdf", confs),
    ("Tests/golden/text/unicode.pdf", confs.take 2),
    ("Tests/golden/text/offpage.pdf", confs.take 2),
    ("Tests/golden/svg/shapes.pdf", confs),
    ("Tests/golden/svg/forms.pdf", confs.take 2),
    ("Tests/golden/streams/image.pdf", confs.take 2),
    ("Tests/golden/jpx/polarity.pdf", confs.take 2),
    ("Tests/golden/jpx/named-tints.pdf", confs.take 2),
    ("Tests/differential/fixtures/knockout/ko_text.pdf", confs.take 2),
    ("Tests/differential/fixtures/knockout/ko_ca05_mul.pdf", confs.take 2),
    ("Tests/fixtures-type3/ccitt.pdf", smallConfs),
    ("Tests/fixtures-subst/subst.pdf", confs.take 2),
    ("Tests/adversarial/xobject-recursive.pdf", confs.take 1),
    ("Tests/adversarial/xobject-mutual.pdf", confs.take 1),
    ("Tests/adversarial/deep-nesting.pdf", confs.take 1) ]

/-- Hand-built 200 × 200 pages for painters the files above do not reach: shadings (axial
`sh` with alpha and a blend mode, a radial shading pattern), images scaled up at fractional
and rotated placements, a dashed stroke with round caps and curves, a luminosity soft mask,
Type 3 glyphs (paths, stencils, the bitmap cache), and the tiling-pattern fixtures. Task 16.9b
adds the cases where the whole page's rectangle starts left of or above a tile and is cut by
a clip: images off the page's left edge and under curved clips, radial `sh` under a curved
clip, shading-pattern strokes, and text filled with shading patterns. Task 16.9c adds text in
tiling patterns (dense small cells, cells above `Tiling.maxCellPixels`), mode-B cells under a
stroke, Type 3 image glyphs (RGB and stencil images, axis-aligned, rotated, clipped) and Type 3
glyph layers holding images and shadings (`d0` and `d1`, large and rotated, cut by the tiles). -/
def builtPages (ttf : ByteArray) : List (String × ByteArray) :=
  let rp := RasterGlyph.resPage
  let fn := "<< /FunctionType 2 /Domain [0 1] /C0 [1 0 0] /C1 [0 0 1] /N 1 >>"
  let img3 := "BI /W 3 /H 3 /CS /RGB /BPC 8 /F /AHx ID " ++
    "ff0000 00ff00 0000ff ffff00 00ffff ff00ff 000000 808080 ffffff> EI"
  let radial := s!"<< /ShadingType 3 /ColorSpace /DeviceRGB /Coords [100 100 0 110 90 87.5] /Function {fn} /Extend [true false] >>"
  let axial := s!"<< /ShadingType 2 /ColorSpace /DeviceRGB /Coords [3.7 0 187.2 41] /Function {fn} /Extend [true true] >>"
  let img3i := "BI /W 3 /H 3 /CS /RGB /BPC 8 /I true /F /AHx ID " ++
    "ff0000 00ff00 0000ff ffff00 00ffff ff00ff 000000 808080 ffffff> EI"
  -- Shadings of a Type 3 font's resources must be indirect objects: the runner records a
  -- direct entry with the font as its owner (`ResRef.form`), which `Run.resLookup` resolves
  -- only for streams.
  let t3axial := s!"<< /ShadingType 2 /ColorSpace /DeviceRGB /Coords [0 0 100 30] /Function {fn} /Extend [true true] >>"
  let t3radial := s!"<< /ShadingType 3 /ColorSpace /DeviceRGB /Coords [75 85 0 80 90 20] /Function {fn} /Extend [false true] >>"
  -- A Type 3 font as object 5 (`/FontMatrix` 0.01: 1 em = 100 glyph units): charprocs,
  -- `/Differences`, the font's own resources.
  let t3Font := fun (procs diffs res : String) =>
    "<< /Type /Font /Subtype /Type3 /FontBBox [0 0 100 100] /FontMatrix [0.01 0 0 0.01 0 0] " ++
      s!"/CharProcs << {procs} >> /Encoding << /Type /Encoding /Differences {diffs} >> " ++
      s!"/FirstChar 65 /LastChar 66 /Widths [100 100] /Resources << {res} >> >>"
  [ ("axial-sh", rp
      ("<< /ExtGState << /G << /ca 0.6 /BM /Multiply >> >> /Shading << /Sh << /ShadingType 2 " ++
        s!"/ColorSpace /DeviceRGB /Coords [13.7 0 187.2 41] /Function {fn} /Extend [true true] >> >> >>")
      "0 1 0 rg 0 0 200 200 re f /G gs /Sh sh" []),
    ("radial-pattern", rp "<< /Pattern << /P 5 0 R >> >>"
      "/Pattern cs /P scn 10.5 10.25 179 180.3 re f"
      [s!"<< /PatternType 2 /Shading << /ShadingType 3 /ColorSpace /DeviceRGB /Coords [100 100 0 110 90 87.5] /Function {fn} /Extend [true false] >> >>"]),
    ("axial-pattern", rp "<< /Pattern << /P 5 0 R >> >>"
      "/Pattern cs /P scn 20.5 10.25 m 190 30 l 100 190.7 l f"
      [s!"<< /PatternType 2 /Matrix [0.8 0.3 -0.2 0.9 11 7] /Shading << /ShadingType 2 /ColorSpace /DeviceRGB /Coords [0 0 150 170] /Function {fn} /Extend [false true] >> >>"]),
    ("function-sh", rp "<< /Shading << /Sh 5 0 R >> >>" "/Sh sh"
      [s!"<< /ShadingType 1 /ColorSpace /DeviceRGB /Domain [0 1 0 1] /Matrix [180 0 0 170.5 10.3 15.2] /Function 6 0 R >>",
       strmObj "/FunctionType 4 /Domain [0 1 0 1] /Range [0 1 0 1 0 1]" "{ exch pop dup 0.5 }"]),
    ("mesh-sh", rp "<< /Shading << /Sh 5 0 R >> >>" "/Sh sh"
      [strmObj ("/ShadingType 4 /ColorSpace /DeviceRGB /BitsPerCoordinate 8 /BitsPerComponent 8 " ++
          "/BitsPerFlag 8 /Decode [0 200 0 200 0 1 0 1 0 1] /Filter /ASCIIHexDecode")
        "00 10 13 ff 00 00 00 c3 21 00 ff 00 00 61 c5 00 00 ff 00 f0 f0 ff ff 00>"]),
    ("images", rp "<< >>"
      ("q 170.3 0 0 150.7 12.25 20.5 cm BI /W 3 /H 3 /CS /RGB /BPC 8 /F /AHx ID " ++
        "ff0000 00ff00 0000ff ffff00 00ffff ff00ff 000000 808080 ffffff> EI Q " ++
        "q 60 35 -35 60 120 40 cm BI /W 2 /H 2 /CS /G /BPC 8 /F /AHx ID 00 ff 80 40> EI Q") []),
    ("dashed-stroke", rp "<< >>"
      ("0 0 1 RG 3.3 w 1 J 1 j [7 3] 0.5 d 10.2 10.7 m 190.4 150.1 l 30 190 l S " ++
        "1 0 0 RG 0.6 w [] 0 d 20 20 m 80 190 120 10 180 180 c S 0.3 w 5 195 m 195 5 l S") []),
    ("softmask", rp "<< /ExtGState << /M << /SMask << /S /Luminosity /G 5 0 R >> >> >> >>"
      "/M gs 1 0 0 rg 0 0 200 200 re f"
      [strmObj "/Type /XObject /Subtype /Form /BBox [0 0 200 200] /Group << /S /Transparency >>"
        "0.5 g 0 0 100.5 200 re f 1 g 100.5 0 99.5 200 re f 0.2 g 50 50 m 150 50 l 100 170 l f"]),
    ("images-clipped", rp "<< >>"
      ("q 30 20.3 m 190 40 l 170.7 180 l 40 160 l h W n q 170.3 0 0 150.7 -12.25 20.5 cm " ++
        img3 ++ " Q Q q 60.2 10 m 120 30 100 150 60 190.4 c 10 190 l 10 10 l h W n " ++
        "q 150 35 -35 150 20.4 30.1 cm " ++ img3 ++ " Q Q " ++
        "q 120.5 5 m 199 5 l 199 195 l 140 120 160 60 120.5 5 c W n " ++
        "q 0 -90.3 -80.6 0 210.2 160.7 cm BI /W 2 /H 2 /CS /G /BPC 8 /F /AHx ID 00 ff 80 40> EI Q Q") []),
    ("radial-sh-clipped", rp s!"<< /Shading << /Sh {radial} /Ax {axial} >> >>"
      ("q 100 12.5 m 190 100 190 180 100 190.3 c 20.7 100 l h W n /Sh sh Q " ++
        "q 5.5 150 m 60 120 120 199 150 199 c 3 199 l h W n /Ax sh Q") []),
    ("pattern-stroke", rp "<< /Pattern << /P 5 0 R /Q 6 0 R >> >>"
      ("/Pattern CS /P SCN 12.5 w 1 j 15.5 20 m 185 60.3 l 30 180 l S " ++
        "/Q SCN 7 w [9 4] 0 d 1 J 10 100 m 60 190 140 10 195 110 c S")
      [s!"<< /PatternType 2 /Shading {radial} >>",
       s!"<< /PatternType 2 /Matrix [0.9 0.2 -0.3 1.1 5 3] /Shading {axial} >>"]),
    ("pattern-text", rp "<< /Font << /F1 7 0 R >> /Pattern << /P 5 0 R /Q 6 0 R >> >>"
      ("BT /F1 150 Tf /Pattern cs /P scn 3.5 30.2 Td (A) Tj ET " ++
        "BT /F1 90 Tf /Q scn 2 Tr /Pattern CS /Q SCN 4 w 95.3 110.6 Td (A) Tj ET")
      ([s!"<< /PatternType 2 /Shading {radial} >>",
        s!"<< /PatternType 2 /Shading {axial} >>"] ++ RasterTiling.ttObjs ttf 7)),
    ("tiling-big-cell", rp "<< /Pattern << /P0 5 0 R >> >>"
      "/Pattern cs /P0 scn 10.5 10.5 180 180 re f"
      [RasterTiling.patObj 1 "0 0 250 250" 250
        ("q 0.5 0 0 0.5 0 0 cm /Sh sh Q q 200.3 0 0 180.7 20.2 30.4 cm " ++ img3 ++ " Q")
        s!"/Resources << /Shading << /Sh {axial} >> >>"]),
    ("tiling-big-cell-text", rp "<< /Font << /F1 6 0 R >> /Pattern << /P0 5 0 R >> >>"
      ("BT /F1 160 Tf /Pattern cs /P0 scn 2 Tr /Pattern CS /P0 SCN 3 w 5.5 30.25 Td (A) Tj ET " ++
        "/P0 SCN 9.5 w 1 J 10 190 m 120 120 160 180 195 15 c S")
      ([RasterTiling.patObj 1 "0 0 250 250" 250
        ("q 0.5 0 0 0.5 0 0 cm /Sh sh Q q 1 0 0 1 3.3 0 cm /Rd sh Q q 200.3 0 0 180.7 20.2 30.4 cm " ++
          img3 ++ " Q")
        s!"/Resources << /Shading << /Sh {axial} /Rd {radial} >> >>"] ++ RasterTiling.ttObjs ttf 6)),
    ("tiling-dense-text", rp "<< /Font << /F1 6 0 R >> /Pattern << /P0 5 0 R >> >>"
      "BT /F1 190 Tf 300 Tz /Pattern cs /P0 scn 0.5 15.25 Td (A) Tj ET"
      ([strmObj ("/Type /Pattern /PatternType 1 /PaintType 1 /TilingType 1 " ++
          "/BBox [0 0 0.08 0.08] /XStep 0.08 /YStep 0.08") "1 0 0 rg 0 0 0.04 0.08 re f"] ++
        RasterTiling.ttObjs ttf 6)),
    ("type3", RasterGlyph.type3Page "BT /F3 30 Tf 0 1 0 rg 10.3 20.6 Td [(ABC) -1000 (A)] TJ ET q 0 0.5 -0.5 0 150 20 cm BT /F3 100 Tf (BC) Tj ET Q"),
    ("type3-bitmap", RasterGlyph.bitmapPage),
    ("type3-image-glyphs", rp "<< /Font << /F5 5 0 R >> >>"
      ("BT /F5 140 Tf 7.3 30.6 Td (A) Tj ET " ++
        "q 0.866 0.5 -0.5 0.866 95.5 5.2 cm BT /F5 110 Tf 0 0 1 rg (AB) Tj ET Q " ++
        "BT /F5 70 Tf 1 0 0 rg 30.4 150.2 Td (BA) Tj ET " ++
        "q 20 100 m 180 120 l 150 190 l h W n BT /F5 90 Tf 0 0.5 0 rg 40.3 100.7 Td (B) Tj ET Q")
      [t3Font "/ri 6 0 R /si 7 0 R" "[65 /ri /si]" "",
       strmObj "" ("100 0 d0 q 100 0 0 100 0 0 cm " ++ img3i ++ " Q"),
       strmObj "" ("100 0 0 0 100 100 d1 q 100 0 0 100 0 0 cm " ++
         "BI /W 4 /H 4 /IM true /BPC 1 /I true /F /AHx ID 50 A0 F0 60> EI Q")]),
    ("type3-glyph-layers", rp "<< /Font << /F5 5 0 R >> >>"
      ("BT /F5 150 Tf 10.3 20.6 Td (A) Tj ET " ++
        "q 0.8 0.6 -0.6 0.8 120 15 cm BT /F5 100 Tf 0 0.6 0 rg (BA) Tj ET Q " ++
        "BT /F5 60 Tf 0.9 0 0 rg 3.3 140.1 Td (B) Tj ET " ++
        "q 100 100 m 199 110 l 190 199 l h W n BT /F5 120 Tf 90.7 90.2 Td (A) Tj ET Q")
      [t3Font "/pa 6 0 R /pb 7 0 R" "[65 /pa /pb]" "/Shading << /Sh 8 0 R /Rd 9 0 R >>",
       strmObj "" ("100 0 d0 0 0 1 rg 0 0 15 100 re f q 80 0 0 70 18 25 cm " ++ img3i ++ " Q " ++
         "q 15 0 85 30 re W n /Sh sh Q q 50 95 m 100 70 l 100 100 l h W n /Rd sh Q"),
       strmObj "" ("100 0 0 0 100 100 d1 0 0 m 40 0 l 0 100 l h f q 60 0 0 60 35 20 cm " ++
         "BI /W 4 /H 4 /IM true /BPC 1 /I true /F /AHx ID 50 A0 F0 60> EI Q"),
       t3axial, t3radial]) ] ++
  RasterTiling.docCases ttf

/-- Refusals and the one-window function: a window past the page, a too-large window, an
empty window, `renderDocPageRegion` against the prepared tile. -/
def checkApi (subst : Subst.SubstFonts) : IO Nat := do
  let report (s : String) : IO Unit := IO.println s!"  FAIL region-render: api: {s}"
  let bytes ← IO.FS.readBinFile "Tests/golden/text/latin.pdf"
  let .ok d := Doc.openDoc {} bytes | report "latin.pdf does not open"; return 1
  let some p := d.pages[0]? | report "no page"; return 1
  let zoom : Rat := 8
  let .ok pp := (prepareDocPage {} d p zoom .r0 (Filter.Budget.init {}) (subst := subst)).1
    | report "prepare refused"; return 1
  let mut f := 0
  let (W, H) := pp.fullSize
  if !(W == 4896 && H == 6336) then report s!"zoom 8 Letter box is {W}×{H}"; f := f + 1
  -- Past the page (right edge, bottom edge, far away): refused, never clipped.
  for (x, y, w, h) in [(W - 511, 0, 512, 512), (0, H - 1, 1, 2), (W, H, 1, 1), (100000, 0, 4, 4)] do
    match renderRegion pp x y w h with
    | .error (.unsupported _) => pure ()
    | _ => report s!"window ({x}, {y}, {w}, {h}) past the page not refused"; f := f + 1
  -- Above the window bound (inside the page): limitExceeded.
  match renderRegion pp 0 0 1025 1024 with
  | .error (.limitExceeded .imagePixels) => pure ()
  | _ => report "a 1025 × 1024 window is not refused"; f := f + 1
  -- The largest windows inside the bound render.
  match renderRegion pp (W - 1024) (H - 1024) 1024 1024 with
  | .ok t => if t.data.size != 4 * 1024 * 1024 then report "1024² window shape"; f := f + 1
  | .error e => report s!"1024² window at the corner refused: {repr e}"; f := f + 1
  -- Empty windows.
  match renderRegion pp W H 0 0, renderRegion pp 10 10 0 7 with
  | .ok a, .ok b =>
    if !(a.data.size == 0 && b.data.size == 0 && b.h == 7) then report "empty windows"; f := f + 1
  | _, _ => report "empty windows refused"; f := f + 1
  -- One window through the whole pipeline equals the prepared tile.
  let one := (renderDocPageRegion {} d p zoom .r0 (Filter.Budget.init {}) 1536 2048 512 512
    (subst := subst)).1
  match one, renderRegion pp 1536 2048 512 512 with
  | .ok a, .ok b => if a.data != b.data then report "renderDocPageRegion differs"; f := f + 1
  | _, _ => report "renderDocPageRegion refused"; f := f + 1
  return f

/-- Run the suite. -/
def run : IO Nat := do
  let t0 ← IO.monoMsNow
  let subst ← SafePdf.Shell.Fonts.loadSubstFonts {}
  if subst.faces.isEmpty then
    IO.println "  region-render: no substitute fonts found; standard-14 text pages paint no text"
  let mut st : Stats := {}
  for (path, cs) in files do
    let bytes ← IO.FS.readBinFile path
    let s ← checkDoc path bytes cs subst
    st := st.add s
  let ttf ← IO.FS.readBinFile "Tests/fonts/tiny.ttf"
  for (name, bytes) in builtPages ttf do
    let s ← checkDoc name bytes smallConfs subst
    st := st.add s
  -- Corpus pages when present (git-ignored, absent in CI): two text-heavy papers by default,
  -- every file of `SAFEPDF_REGION_CORPUS=<dir>` when set (first page; also at zoom 4 with
  -- 512-pixel tiles).
  let env ← IO.getEnv "SAFEPDF_REGION_CORPUS"
  let corpus ← match env with
    | some dir => do
      let es ← System.FilePath.readDir dir
      pure ((es.toList.map (·.path)).filter (·.extension == some "pdf") |>.map (·, 1))
    | none => pure (["corpus/files/arxiv-1706.03762.pdf", "corpus/files/arxiv-1810.04805.pdf"].map
        fun (f : String) => (System.FilePath.mk f, 2))
  let corpusConfs := if env.isSome then confs.take 2 ++ [⟨4, .r0, 512⟩] else confs.take 2
  for (path, pages) in corpus do
    if ← path.pathExists then
      let bytes ← IO.FS.readBinFile path
      let s ← checkDoc path.toString bytes corpusConfs subst pages
      st := st.add s
  let fa ← checkApi subst
  let t1 ← IO.monoMsNow
  IO.println s!"  region-render: {st.tiles} tiles compared byte for byte, {st.tiles - st.fails} equal, {st.fails + fa} failures ({t1 - t0} ms)"
  return st.fails + fa

end SafePdf.Tests.RegionRender
