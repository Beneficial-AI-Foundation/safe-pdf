import SafePdf.Core.Raster.Clip
import SafePdf.Core.Text
import SafePdf.Core.Font.Outline
import SafePdf.Core.Raster.Image
import SafePdf.Core.Raster.Transparency
import SafePdf.Core.Raster.Shading
import SafePdf.Core.Raster.Tiling
import SafePdf.Core.Raster.Type3
import SafePdf.Core.Raster.Subst
import SafePdf.Core.Annot

/-!
# Glyph rendering: outlines through the path rasterizer (task 7.3a)

Plan.md §6 Phase 7 ("glyph outlines through the same path code"; "Proven: totality, resource
bounds"), ISO 32000-2 §9.4.4 (text rendering matrix), §9.3.6 (text rendering modes), §9.6–9.7
(simple and composite fonts), §9.9 (embedded font programs).

## Pipeline

1. **Glyph sources** (`GlyphSource`, `loadSources`): per font of the page (keyed by
   `Text.FontKey`, exactly as `Text.loadFonts` keys its `FontTable`), the embedded program
   and the code → glyph map:
   * simple `/Type1`, `/MMType1`: the `/FontFile` program (`Font.Type1.Font1.outline`, by
     glyph name through the font's encoding: `/Encoding` with `/Differences` over the
     built-in one), else a `/FontFile3 /Type1C` program (`Font.CFF.CFFFont.outline`, glyph
     name → GID through the charset, else the CFF's own encoding);
   * simple `/TrueType`: `/FontFile2` (`TTFont.glyphOfCode` with the font's symbolic flag and
     encoding, §9.6.6.4; `TTFont.glyphOutline`);
   * `/Type0`: CID = the code's big-endian value (as `Text` positions it), a `/CIDFontType0`
     descendant with `/FontFile3` (CID → GID through the CFF charset), or a
     `/CIDFontType2` descendant with `/FontFile2` (CID → GID through `/CIDToGIDMap`).
   The font matrix (`GlyphSource.matrix`, glyph space → text space) is the Type 1 or CFF
   `/FontMatrix`, `1/unitsPerEm` for TrueType, and for CID-keyed CFF the uniform scale of the
   effective matrix's `a` entry (`CFFFont.matrixAOf`: the Font DICT matrix composed with the
   Top DICT matrix; only `a` is kept by 6.2, so skewed Font DICT matrices are not rendered
   exactly — recorded as a gap).
   **Substitutes** (task 7.7, `substFor`, `Subst`): a non-embedded simple font (the standard
   14, aliases such as Arial, any other non-embedded `/Type1`, `/MMType1`, `/TrueType`) and the
   "hail mary" font of a `Tf` naming no font (`PageFonts.fallback`) are painted with the
   substitute program MuPDF 1.25.1 would choose, when the Shell found one on the system
   (`renderDocPage … (subst := …)`; the default empty table paints nothing, as before).
   **Not rendered** (draw nothing): non-embedded fonts without a substitute program,
   non-embedded CIDFonts, OpenType-wrapped CFF, glyphs a font rejects. Type 3 fonts (task 7.3j) have no outlines:
   their source records the font object (`GlyphSource.t3obj`), `loadType3` runs their
   charprocs (`Type3.loadFont`) and their runs are drawn by `Type3.renderRun`.
2. **Positions** come from `Text.layoutParts` with the page's `FontTable` (the same widths,
   `Tc`, `Tw`, `Tz`, `TJ` adjustments the display list was built with), so rendering and
   extraction place every glyph at the same offset `tx` (C6).
3. **Transform** (§9.4.4): glyph space → device subpixels by
   `FontMatrix × [Tfs·Th 0 0 Tfs tx Trise] × Tm × CTM × view`, exact over `ℚ`, each point
   rounded once (`Fill.FPt.ofPt`). TrueType quadratics become cubics by exact degree elevation
   in device space (`c1 = p0 + 2/3(q − p0)`, `c2 = p + 2/3(q − p)`; affine maps commute with
   elevation). Task 7.2h: `runPath` computes the same rounded points with 64-bit fixed-point
   glyph matrices and a certified rounding test, falling back to `Rat` per point (§3b); the
   exact path stays as the reference `runPathSpec`.
4. **Painting**: all glyphs of a run form one device path, filled once with the nonzero rule
   (7.2a; task 7.2h: as column-disjoint groups of subpaths, `columnGroups`, with the same
   pixels), stroked once (7.2b, line style and CTM of the run's stroke snapshot), composited
   once per paint through the run's clip (7.2c). Glyph contours of one font share an
   orientation, so overlapping glyphs stay filled under nonzero. Render modes: 0 fill,
   1 stroke, 2 fill then stroke, 3 nothing, 4–6 as 0–2, 7 nothing. **Gap**: modes 4–7 should
   also add the glyphs to the clip of the enclosing text object; the display list does not
   model text clipping yet (5.2), so the clip side effect is not applied.
5. **Outline cache** (`Cache`): outlines (glyph space, so reusable at any size and position)
   keyed by `(FontKey, GKey)`, at most `glyphCacheCap` entries (most recent first, the oldest
   dropped); a missing outline is cached too.

## Bounds

Every outline has at most `Outline.maxOutlineSegs` segments (by its type; the charstring
interpreters keep their stack, nesting and fuel bounds); the device path of one run has at
most `maxRunSegs` segments (`runPath_size_le`: further glyphs of the run are not drawn — a
documented degradation, never an error); the cache holds at most `glyphCacheCap` outlines
(`Cache.insert_length_le`); the rendered page keeps its `4 · w · h` bytes (`renderPage_size`).
The fill and stroke work of a run is then 7.2a/7.2b's bound for a path of at most
`maxRunSegs` segments. Both are counted against the render work allowance: the fill per
column group (task 13.4b), the stroke's outline fill like a path stroke's (task 13.51,
`runStroke`: `runStroke_steps_le`, `runStroke_room_eq`, `runStroke_eq`; skipped when its fill
alone exceeds what is left of the allowance). Since task 13.54 a fill group is filled within what
is left of the allowance (`Fill.fillEdgesCountedR`: not rasterized when its own count exceeds
it), and the stroke's outline is built against it (`runStrokeEdgesR`, `Stroke.strokeDPathR`): its
construction stops once the charge of the edges built so far exceeds the room, so the outline
held is at most `room / S + 3·polyCap` edges (`Stroke.strokeDPathC_held_le'`).

## Wiring (driver and hook)

`renderPage` is a complete page renderer: path items through `Clip.renderItem`, glyph runs
here, in display-list order. `renderDocPage` runs it on a page of an opened document. To paint
text from `Clip.renderPaths` instead, see `runMasks` (a stateless per-run hook).

Task 7.3f: a glyph mask whose colour is a shading-pattern colour is painted with the pattern
(`paintAll`, `Shading.paintPattern`, the run's recorded `PatternUse`); `strokePath` items go
through `Shading.renderStroke` (pattern strokes); `sh` items are painted with their `ca`, and
those with a blend mode or soft mask are bracketed by a one-item transparency group before
the transparency driver sees them (`liftSh`; nested soft masks included).

Task 7.3h1 (tiling fills): `renderDocPage` loads `PageFonts.tilings` (`Tiling.loadTilings`:
the tiling patterns named by `fillPath` colours of the page and annotation items, inside soft
masks too, found through `PatternUse.res` and `Run.resLookup`; the cells run under what the
annotations left of their op/form budget — the page run's own counts are not exposed by
`Text.PageText`, so page content, annotations and cells run at most twice the page caps).
A `fillPath` whose colour is a loaded tiling pattern is painted by `Tiling.renderTilingFill`
(pattern matrix `Matrix.mul pat.matrix use.base`, PaintType 2 colour `use.under`, cells by the
path-only `Tiling.pathPainter`); everything else as before. The fill's bound for the
transparency driver (`Clip.itemBound`: path box ∩ clip) still holds, since the tiling paints
only through the fill ∩ clip mask.

Task 7.3h2: strokes (`Tiling.renderTilingStroke`) and glyph masks (`paintAll` →
`Tiling.paintTilingMask`, run masks not split into column groups) with a tiling colour are
painted through the tiling. Items are painted by `renderItemWith … paint` with a cell painter
`paint`; `cellPainterD d` paints a cell with the full renderer (`cellRender`: the
transparency driver over `renderItemWith` on the cell buffer), its own tiling patterns at
depth `d − 1`, depth 0 by the path-only painter; `renderItemG` uses depth
`Tiling.maxTileDepth`. `renderDocPage` loads the patterns with `Tiling.loadTilingsWith`,
adding the fonts and glyph sources of each pattern's resources (owner = pattern object) before
its cell runs, and loads images and shadings over the page items and every cell's items.
Buffer sizes: `renderItemWith_size` (any cell painter), `cellPainterD_size`.

Task 7.3j (Type 3 fonts, `Type3`): `renderDocPage` loads the Type 3 fonts of the source table
(page, annotation and tiling-cell fonts) after the tiling patterns, under the budget the cells
left (`loadType3`), and loads the images and shadings of their glyphs. `renderItemWith` draws a
glyph run whose source has a loaded Type 3 font with `Type3.renderRun`, each glyph painted by
the item's cell painter `paint` (so nested Type 3 glyphs and tiling cells share the depth cap
`Tiling.maxTileDepth`; depth 0 paints paths only).

Task 16.9c (windows of a page, `Fill.Config.page`): a pattern-painted run mask carries the
rectangle the whole page's mask has (`runMasks`), which `paintAll` gives the shading and tiling
painters; a cell painter receives the page box of its buffer (`Tiling.CellPainter`), set as
`Fill.Config.page` for the cell's items (`cellRender`, `cellPainterD`), when the buffer is a
window's part of a larger layer (mode-B tiling cells, Type 3 glyph layers).
-/

namespace SafePdf.Core.Raster.Glyph

open SafePdf SafePdf.Core
open SafePdf.Core.Content
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Fill
open SafePdf.Core.Font.Outline (Outline OSeg)
open SafePdf.Core.Text (FontKey FontTable FontInfo)

/-! ## 1. Glyph sources -/

/-- A glyph of a font program: its GID (CFF, TrueType) or its name (Type 1). -/
inductive GKey where
  /-- Glyph id. -/
  | gid (n : Nat)
  /-- Glyph name. -/
  | name (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- What rendering needs from a font: code → glyph, glyph → outline (glyph space), glyph
space → text space. -/
structure GlyphSource where
  /-- The glyph a character code selects. -/
  glyphOf : List UInt8 → Option GKey
  /-- The outline of a glyph, glyph space. -/
  outline : GKey → Option Outline
  /-- The font matrix of a glyph (glyph space → text space). -/
  matrix : GKey → Aff
  /-- Short description (program kind), for diagnostics. -/
  desc : String
  /-- A Type 3 font: its font object (task 7.3j; loaded by `loadType3`). -/
  t3obj : Option PdfObject := .none
  /-- A Type 3 font: its charprocs run into glyph space (task 7.3j). -/
  t3 : Option Type3.T3Font := .none

/-- A font without outlines (no embedded program, Type 3 — drawn by `Type3`, unsupported). -/
def GlyphSource.none (desc : String) : GlyphSource :=
  { glyphOf := fun _ => .none, outline := fun _ => .none, matrix := fun _ => Aff.id, desc }

/-- A one-byte code. -/
def oneByte : List UInt8 → Option UInt8
  | [b] => some b
  | _ => .none

/-- A simple font with a Type 1 program: glyphs by name through `enc`. -/
def type1Source (f : Font.Type1.Font1) (enc : Font.Encoding) : GlyphSource :=
  let fm := Aff.ofMatrix f.fontMatrix
  { glyphOf c := (oneByte c).bind fun b => (enc.glyph b.toNat).map .name
    outline
      | .name n => f.outline n
      | .gid _ => .none
    matrix _ := fm
    desc := "Type1 FontFile" }

/-- A simple font with a CFF program: name through `enc` → GID through the charset, else the
code through the CFF's own encoding (as `Text.cffCodeAdvance`). -/
def cffSource (f : Font.CFF.CFFFont) (enc : Font.Encoding) : GlyphSource :=
  let fm := Aff.ofMatrix f.fontMatrix
  { glyphOf c := (oneByte c).bind fun b =>
      match (enc.glyph b.toNat).bind f.gidOfName? with
      | some g => some (.gid g)
      | .none => (f.gidOfCode b).map .gid
    outline
      | .gid g => f.outline g
      | .name _ => .none
    matrix _ := fm
    desc := "Type1C FontFile3" }

/-- The uniform scale matrix `[s 0 0 s 0 0]`. -/
def uscale (s : Rat) : Aff := Aff.scale s s

/-- A CIDFont with a CFF program: CID = the code's value, GID through the charset. -/
def cidCFFSource (f : Font.CFF.CFFFont) : GlyphSource where
  glyphOf c := (f.gidOfCID (Font.CMap.beValue c)).map .gid
  outline
    | .gid g => f.outline g
    | .name _ => .none
  matrix
    | .gid g => if f.isCID then uscale (decimalToRat (f.matrixAOf g)) else Aff.ofMatrix f.fontMatrix
    | .name _ => Aff.ofMatrix f.fontMatrix
  desc := "CIDFontType0C FontFile3"

/-- The TrueType font matrix: `1 / unitsPerEm`. -/
def ttMatrix (f : Font.TrueType.TTFont) : Aff := uscale (1 / (f.unitsPerEm : Rat))

/-- A simple TrueType font (§9.6.6.4). -/
def ttSource (f : Font.TrueType.TTFont) (symbolic : Bool) (enc : Font.Encoding) : GlyphSource :=
  let fm := ttMatrix f
  { glyphOf c := (oneByte c).bind fun b => (f.glyphOfCode b symbolic enc).map .gid
    outline
      | .gid g => f.glyphOutline g
      | .name _ => .none
    matrix _ := fm
    desc := "TrueType FontFile2" }

/-- A `/CIDFontType2` font: CID = the code's value, GID through `/CIDToGIDMap`. -/
def cidTTSource (f : Font.TrueType.TTFont) (m : Text.CIDToGID) : GlyphSource :=
  let fm := ttMatrix f
  { glyphOf c := (m.gid (Font.CMap.beValue c)).map .gid
    outline
      | .gid g => f.glyphOutline g
      | .name _ => .none
    matrix _ := fm
    desc := "CIDFontType2 FontFile2" }

/-! ### Substitute fonts (task 7.7)

A non-embedded simple font is painted with a substitute program (`Subst`): glyphs by name
through the font's encoding (whose implicit base is the substitute's built-in encoding), a
name the program lacks (or no name) falling back to the code's glyph in the program's
built-in encoding — MuPDF's `etable` for a Type 1 face (`ft_char_index` through the built-in
charmap, then `ft_name_index` per encoding name; `.notdef` never selected). When the choice
stretches (`Subst.Choice.stretch`), each glyph is scaled horizontally in glyph space by
`w / realw` (`fz_adjust_ft_glyph_width`), `w` the maximum PDF width of the codes selecting the
glyph (else `/MissingWidth`), `realw` the program's advance, both in glyph units per 1000. -/

/-- The per-glyph PDF widths of a substitute (MuPDF's `width_table`): for each glyph index
below `n`, the maximum width of the codes of `wt` that select it (`codeG`). -/
def substWidths (n : Nat) (codeG : Array (Option Nat)) (wt : List (Nat × Int)) :
    Array (Option Int) :=
  wt.foldl (fun a (c, w) =>
    match codeG[c]?.join with
    | some g => a.modify g fun o => some (match o with
      | some v => max v w
      | none => w)
    | none => a) (Array.replicate n none)

/-- The horizontal stretch of glyph `g`: `(w / 1000) / realw` (text space) when both are
positive, else 1. -/
def stretchOf (ws : Array (Option Int)) (dflt : Int) (g : Nat) (realw : Option Fixed) : Rat :=
  let w := (ws[g]?.join).getD dflt
  match realw with
  | some r =>
    let rq := Fixed.toRat r
    if 0 < rq ∧ 0 < w then ((w : Rat) / 1000) / rq else 1
  | none => 1

/-- The code → glyph table of a substitute: by name through `enc` (`byName`), else through the
program's built-in encoding (`builtin`). -/
def substCodes (byName : String → Option Nat) (builtin : Nat → Option Nat) (enc : Font.Encoding) :
    Array (Option Nat) :=
  Array.ofFn fun (k : Fin 256) => ((enc.glyph k.val).bind byName).orElse fun _ => builtin k.val

/-- The 256-entry code table has 256 entries. -/
theorem substCodes_size (byName : String → Option Nat) (builtin : Nat → Option Nat)
    (enc : Font.Encoding) : (substCodes byName builtin enc).size = 256 := Array.size_ofFn

/-- The glyph matrix of a substitute glyph: the font matrix, pre-scaled horizontally by `sx`
when `sx ≠ 1`. -/
def stretchMatrix (fm : Aff) (sx : Rat) : Aff := if sx = 1 then fm else Aff.scale sx 1 * fm

/-- **A substitute font's glyph source**: program `p`, the font's encoding `enc`, the PDF
width table `wt` when the glyphs are stretched (`Subst.widthTable`). Glyphs are keyed by
`.gid` = the glyph's index in the Type 1 program's glyph array, the CFF GID or the TrueType
glyph index. -/
def substSource (p : Subst.Program) (enc : Font.Encoding) (wt : Option (List (Nat × Int) × Int)) :
    GlyphSource :=
  match p with
  | .type1 f =>
    let byName := fun (n : String) =>
      if n == ".notdef" then .none else f.glyphs.findIdx? (·.name == n)
    let codeG := substCodes byName (fun k => (f.encoding[k]?.join).bind byName) enc
    let fm := Aff.ofMatrix f.fontMatrix
    let ws := match wt with
      | some (t, _) => substWidths f.glyphs.size codeG t
      | .none => #[]
    { glyphOf c := (oneByte c).bind fun b => (codeG[b.toNat]?.join).map .gid
      outline
        | .gid i => (f.glyphs[i]?).bind fun g => f.outline g.name
        | .name _ => .none
      matrix
        | .gid i => match wt with
          | some (_, dflt) =>
            stretchMatrix fm (stretchOf ws dflt i ((f.glyphs[i]?).map fun g =>
              Font.Type1.textAdvance f.matrixA f.matrixC g.wx g.wy))
          | .none => fm
        | .name _ => fm
      desc := s!"substitute Type1 {f.name}" }
  | .cff f =>
    let byName := fun (n : String) =>
      if n == ".notdef" then .none else
      match f.gidOfName? n with
      | some 0 => .none
      | g => g
    let codeG := substCodes byName (fun k =>
      match f.gidOfCode k.toUInt8 with
      | some 0 => .none
      | g => g) enc
    let fm := Aff.ofMatrix f.fontMatrix
    let ws := match wt with
      | some (t, _) => substWidths f.numGlyphs codeG t
      | .none => #[]
    { glyphOf c := (oneByte c).bind fun b => (codeG[b.toNat]?.join).map .gid
      outline
        | .gid g => f.outline g
        | .name _ => .none
      matrix
        | .gid g => match wt with
          | some (_, dflt) => stretchMatrix fm (stretchOf ws dflt g (f.advanceOfGid g))
          | .none => fm
        | .name _ => fm
      desc := s!"substitute CFF {f.name}" }
  | .trueType f be =>
    -- task 9.r7: by `post` name, else the name's Unicode value (Adobe Glyph List, then the
    -- ZapfDingbats list) in a Unicode `cmap`; the built-in code: its name in the face's
    -- standard-14 encoding, else the raw code in the symbolic `cmap`s (§9.6.6.4).
    let byName := fun (n : String) =>
      if n == ".notdef" then .none else
      (f.glyphOfName n).orElse fun _ =>
        ((Font.TrueType.unicodeOfName n).orElse fun _ => Font.dingbatLookup n).bind
          f.glyphOfUnicode
    let codeG := substCodes byName (fun k =>
      ((be.glyph k).bind byName).orElse fun _ => f.firstOf (Font.TrueType.symbolicLookups k)) enc
    let fm := ttMatrix f
    let ws := match wt with
      | some (t, _) => substWidths f.numGlyphs codeG t
      | .none => #[]
    { glyphOf c := (oneByte c).bind fun b => (codeG[b.toNat]?.join).map .gid
      outline
        | .gid g => f.glyphOutline g
        | .name _ => .none
      matrix
        | .gid g => match wt with
          | some (_, dflt) => stretchMatrix fm (stretchOf ws dflt g (f.advanceOfGlyphText g))
          | .none => fm
        | .name _ => fm
      desc := "substitute TrueType" }

/-- **The substitute glyph source of a simple font dictionary** (`Subst.chooseFor`), if the
font is non-embedded and the table has a program for the chosen face. -/
def substFor (subst : Subst.SubstFonts) (resolve : PdfObject → PdfObject) (fd : Dict) :
    Option GlyphSource := do
  let ch ← Subst.chooseFor resolve fd
  let p ← subst.get? ch.face
  let enc := (Font.SimpleMetrics.ofDict resolve fd (some p.builtin)).encoding
  some (substSource p enc (if ch.stretch then Subst.widthTable resolve fd else .none))

/-- The "hail mary" substitute (`Text.hailMaryDict`: Times-Roman, `StandardEncoding`), for a
`Tf` naming no font or a font object that is not a dictionary (as `Text.FontInfo.unknown`). -/
def hailMarySource (subst : Subst.SubstFonts) : Option GlyphSource :=
  substFor subst id Text.hailMaryDict

/-- The glyph source of a font object (see the module doc). -/
def buildSource {σ : Type} (limits : Limits) (src : Source σ) (s0 : σ) (fontObj : PdfObject)
    (subst : Subst.SubstFonts := {}) : GlyphSource × σ :=
  let resolve := fun o => (Run.resolve src s0 o).1
  let isDict := match resolve fontObj with
    | .dict _ => true
    | _ => false
  let fd : Dict := match resolve fontObj with
    | .dict d => d
    | _ => []
  -- Task 7.7: a non-embedded simple font (or no font dictionary at all) gets a substitute.
  let orSubst (g : GlyphSource) : GlyphSource :=
    ((if isDict then substFor subst resolve fd else hailMarySource subst)).getD g
  if !isDict then (orSubst (GlyphSource.none "not a font dictionary"), s0) else
  let subtype := (Text.nameStr? (Font.getR resolve fd "Subtype")).getD ""
  if subtype == "Type0" then
    let desc : Dict :=
      match Font.getR resolve fd "DescendantFonts" with
      | some (.array (d :: _)) =>
        match resolve d with
        | .dict dd => dd
        | _ => []
      | _ => []
    let dsub := (Text.nameStr? (Font.getR resolve desc "Subtype")).getD ""
    if dsub == "CIDFontType0" then
      match Text.loadCFF limits src s0 resolve desc ["CIDFontType0C", "Type1C"] with
      | (some f, s) => (cidCFFSource f, s)
      | (.none, s) => (GlyphSource.none "Type0 (no program)", s)
    else if dsub == "CIDFontType2" then
      match Text.loadTT limits src s0 resolve desc with
      | (some f, s) =>
        let (m, s) := Text.loadCIDToGID src s desc
        (cidTTSource f m, s)
      | (.none, s) => (GlyphSource.none "Type0 (no program)", s)
    else (GlyphSource.none "Type0 (unknown descendant)", s0)
  else if subtype == "Type1" || subtype == "MMType1" then
    match Text.loadType1 limits src s0 resolve fd with
    | (some f, s) =>
      (type1Source f (Font.SimpleMetrics.ofDict resolve fd (some f.encoding)).encoding, s)
    | (.none, s) =>
      match Text.loadCFF limits src s resolve fd ["Type1C"] with
      | (some f, s) =>
        (cffSource f (Font.SimpleMetrics.ofDict resolve fd (some (Text.cffEncoding f))).encoding, s)
      | (.none, s) => (orSubst (GlyphSource.none s!"{subtype} (not embedded)"), s)
  else if subtype == "TrueType" then
    match Text.loadTT limits src s0 resolve fd with
    | (some f, s) =>
      (ttSource f (Text.isSymbolic resolve fd) (Font.SimpleMetrics.ofDict resolve fd .none).encoding, s)
    | (.none, s) => (orSubst (GlyphSource.none "TrueType (not embedded)"), s)
  else if subtype == "Type3" then ({ GlyphSource.none "Type3" with t3obj := some fontObj }, s0)
  else (orSubst (GlyphSource.none s!"{subtype} (not rendered)"), s0)

/-- Glyph sources by font key (the keys of `Text.FontTable`), with the ordered index of
`Text.KeyTable` (task 13.31: `O(log n)` per lookup). -/
abbrev SourceTable := Text.KeyTable GlyphSource

/-- The source of a font reference: by its key, else the page's font of that name (as
`Text.FontTable.get`). `O(log n)`; the list scan of the entries (`SourceTable.get_eq`). -/
def SourceTable.get (t : SourceTable) (f : FontRef) : Option GlyphSource :=
  match t.find? (Text.fontKey f) with
  | some g => some g
  | .none => t.find? (.res 0 f.name)

/-- **`SourceTable.get` is the list scan** of the table's entries (first entry of a key). -/
theorem SourceTable.get_eq (t : SourceTable) (f : FontRef) :
    t.get f =
      match t.entries.lookup (Text.fontKey f) with
      | some g => some g
      | .none => t.entries.lookup (.res 0 f.name) := by
  unfold SourceTable.get
  rw [Text.KeyTable.find?_eq, Text.KeyTable.find?_eq]

/-- **Specification of the glyph sources of a page** (a list scan per key): every font
`Text.scanFonts` collects from the resources `res` of `owner`, each font object built once, at
most `Text.maxFonts` (`Text.tableStep`, as `Text.loadFontsSpec`). -/
def loadSourcesSpec {σ : Type} (limits : Limits) (src : Source σ) (s : σ) (res : Dict)
    (owner : Nat := 0) (subst : Subst.SubstFonts := {}) : SourceTable × σ :=
  let (es, s) := Text.scanFonts src (Text.maxFormFonts + 1) [(owner, res)] [] [] s
  let (t, _, s) := es.foldl (Text.tableStep fun s o => buildSource limits src s o subst)
    (([] : List (FontKey × GlyphSource)), 0, s)
  (Text.KeyTable.ofList t, s)

/-- **Glyph sources of a page**: every font `Text.scanFonts` collects from the page resources,
each font object built once, at most `Text.maxFonts` (as `Text.loadFonts`). Built with the
ordered index of `Text.loadTable` (task 13.31); equal to `loadSourcesSpec`
(`loadSources_eq`). -/
def loadSources {σ : Type} (limits : Limits) (src : Source σ) (s : σ) (res : Dict)
    (owner : Nat := 0) (subst : Subst.SubstFonts := {}) : SourceTable × σ :=
  let (es, s) := Text.scanFonts src (Text.maxFormFonts + 1) [(owner, res)] [] [] s
  Text.loadTable (fun s o => buildSource limits src s o subst) {} es s

/-- **`loadSources` is `loadSourcesSpec`**: the ordered index changes the cost, not the
table. -/
theorem loadSources_eq {σ : Type} (limits : Limits) (src : Source σ) (s : σ) (res : Dict)
    (owner : Nat) (subst : Subst.SubstFonts) :
    loadSources limits src s res owner subst = loadSourcesSpec limits src s res owner subst := by
  unfold loadSources loadSourcesSpec
  obtain ⟨es, s1⟩ := Text.scanFonts src (Text.maxFormFonts + 1) [(owner, res)] [] [] s
  simp only []
  rw [Text.loadTable_eq]
  rfl

/-- The object key of an indirect font object. -/
def objKey : PdfObject → Option (Nat × Nat)
  | .ref n g => some (n, g)
  | _ => .none

/-- **Load the Type 3 fonts of a source table** (task 7.3j): every source with a Type 3 font
object not yet loaded gets its charprocs run (`Type3.loadFont`, environment `env`, the shared
budget `bud`); an indirect font object is loaded once for all its keys; at most
`Type3.maxType3Fonts` fonts, numbered `0, 1, …` (`T3Font.uid`, the glyph cache's font key). Returns the table, the states and the budget left. -/
def loadType3 {σ ω : Type} (env : Env σ ω) (s : σ) (obs : ω) (bud : Tiling.Budget)
    (pageRes : Dict) (t : SourceTable) : SourceTable × σ × ω × Tiling.Budget :=
  let r := t.entries.foldl (fun (acc : List (FontKey × GlyphSource) × List ((Nat × Nat) × Option Type3.T3Font) × Nat × σ × ω ×
      Tiling.Budget) e =>
    let (out, memo, k, s, obs, bud) := acc
    let (key, g) := e
    match g.t3obj, g.t3 with
    | some o, .none =>
      match (objKey o).bind fun ok => memo.lookup ok with
      | some f => ((key, { g with t3 := f }) :: out, memo, k, s, obs, bud)
      | .none =>
        if Type3.maxType3Fonts ≤ k then (e :: out, memo, k, s, obs, bud) else
        let (f, s, obs, bud) := Type3.loadFont env s obs bud pageRes o
        let f := f.map fun f => { f with uid := k }
        let memo := match objKey o with
          | some ok => (ok, f) :: memo
          | .none => memo
        ((key, { g with t3 := f }) :: out, memo, k + 1, s, obs, bud)
    | _, _ => (e :: out, memo, k, s, obs, bud)) ([], [], 0, s, obs, bud)
  (Text.KeyTable.ofList r.1.reverse, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2)

/-- The items of every loaded Type 3 glyph of a source table (for the image and shading
loaders). -/
def type3Items (t : SourceTable) : DisplayList :=
  t.entries.foldl (fun acc e => match e.2.t3 with
    | some f => acc ++ f.allItems
    | .none => acc) #[]

/-! ## 2. Outline cache -/

/-- Most outlines cached per page (local constant). -/
def glyphCacheCap : Nat := 512

/-- Outlines by `(font, glyph)`, most recent first (a missing outline is cached as `none`). -/
structure Cache where
  /-- The entries. -/
  entries : List ((FontKey × GKey) × Option Outline) := []
  /-- Lookups answered from the cache. -/
  hits : Nat := 0

/-- Insert an entry, dropping the oldest beyond `glyphCacheCap`. -/
def Cache.insert (c : Cache) (k : FontKey × GKey) (o : Option Outline) : Cache :=
  { c with entries := ((k, o) :: c.entries).take glyphCacheCap }

/-- The cache never holds more than `glyphCacheCap` outlines. -/
theorem Cache.insert_length_le (c : Cache) (k : FontKey × GKey) (o : Option Outline) :
    (c.insert k o).entries.length ≤ glyphCacheCap := by
  simp only [Cache.insert, List.length_take]; exact Nat.min_le_left _ _

/-- The outline of a glyph, from the cache or computed (and inserted). -/
def Cache.outline (c : Cache) (fk : FontKey) (gs : GlyphSource) (g : GKey) :
    Option Outline × Cache :=
  match c.entries.lookup (fk, g) with
  | some o => (o, { c with hits := c.hits + 1 })
  | .none =>
    let o := gs.outline g
    (o, c.insert (fk, g) o)

/-! ## 3. Outlines in device space -/

/-- `p + 2/3 (q − p)`. -/
def twoThirds (p q : Pt) : Pt := ⟨p.x + 2 / 3 * (q.x - p.x), p.y + 2 / 3 * (q.y - p.y)⟩

/-- One outline segment through `m` (glyph space → device pixels), with the device current
point before and after it; `lim` clamps the subpixel coordinates. -/
def segToD (lim : Int) (m : Aff) (cur : Pt) : OSeg → DSeg × Pt
  | .moveTo p =>
    let q := m.apply (ptOfPoint p)
    (.moveTo (FPt.ofPt q lim), q)
  | .lineTo p =>
    let q := m.apply (ptOfPoint p)
    (.lineTo (FPt.ofPt q lim), q)
  | .quadTo c p =>
    let qc := m.apply (ptOfPoint c)
    let q := m.apply (ptOfPoint p)
    (.curveTo (FPt.ofPt (twoThirds cur qc) lim) (FPt.ofPt (twoThirds q qc) lim) (FPt.ofPt q lim), q)
  | .curveTo c1 c2 p =>
    let q := m.apply (ptOfPoint p)
    (.curveTo (FPt.ofPt (m.apply (ptOfPoint c1)) lim) (FPt.ofPt (m.apply (ptOfPoint c2)) lim)
      (FPt.ofPt q lim), q)
  | .close => (.closePath, cur)

/-- An outline as a device path: one device segment per outline segment. -/
def outlineToD (lim : Int) (m : Aff) (o : Outline) : DPath :=
  (o.1.foldl (fun (acc : DPath × Pt) s =>
    let r := segToD lim m acc.2 s
    (acc.1.push r.1, r.2)) (#[], ⟨0, 0⟩)).1

private theorem foldl_segToD_size (lim : Int) (m : Aff) (l : List OSeg) :
    ∀ (acc : DPath × Pt), (l.foldl (fun (acc : DPath × Pt) s =>
      let r := segToD lim m acc.2 s
      (acc.1.push r.1, r.2)) acc).1.size = acc.1.size + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons s rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp only [Array.size_push]; omega

/-- **Size law**: the device path of an outline has as many segments as the outline (so at
most `Outline.maxOutlineSegs`). -/
theorem outlineToD_size (lim : Int) (m : Aff) (o : Outline) :
    (outlineToD lim m o).size = o.1.size := by
  unfold outlineToD
  rw [← Array.foldl_toList, foldl_segToD_size]
  simp

/-! ## 3b. Fixed-point glyph transform (task 7.2h)

`outlineToD` maps every outline point through the exact rational matrix (`Aff.apply`, then
`toSub`): with the composed glyph matrices of real pages (denominators of `10¹⁸` and more)
that is several big-integer `gcd`s per point, and it dominated text pages (≈ 200 ms per
pdfTeX page). `outlineToDF` computes **the same subpixel coordinates** with 64-bit integers:

* per glyph matrix (`GXf.ofAff?`, once per run and font matrix) the linear entries scaled to
  subpixels per raw `Fixed` unit, `ℓ = 256 · m.a / 10⁶` …, as `Â = round(ℓ · 2ᴷ)` with the
  largest `K ≤ 60` keeping `|Â| ≤ 2²⁴`;
* per glyph (`GXf.off`) the translation `ε = 256 · m.e` split exactly into `⌊ε⌋` and the
  fraction `Φ = round(frac ε · 2ᴷ)`;
* per point (raw `X`, `Y` with `|X|, |Y| ≤ 2³⁶`; products then stay below `2⁶²`),
  `t = Â·X + Ĉ·Y + Φ + 2ᴷ⁻¹` approximates `2ᴷ · (256 · x' − ⌊ε⌋ + 1/2)` within
  `err = (|X| + |Y| + 1)/2 + 2` (each rounding at most `1/2` per unit of `|X|`, `|Y|`, the
  fraction's and `÷ 3`'s); when `t mod 2ᴷ` lies at least `err` away from both ends of
  `[0, 2ᴷ)`, `⌊t / 2ᴷ⌋ + ⌊ε⌋` **is** `toSub x'` (round half up of the exact value);
* otherwise (near a rounding boundary, about one coordinate in `2¹³`; or out-of-range raw
  values; or a matrix without a usable `K`) the point goes through the exact `Rat` path of
  `segToD`, computed from the glyph's exact matrix (passed lazily).

TrueType control points `twoThirds` are mapped from glyph space as `(X₀ + 2·X_c) / 3`
(affine maps commute with the combination; the `÷ 3` is folded into the error bound). The
reference stays `outlineToD`; suite `raster-glyph-spec` checks byte equality of device paths
on random outlines, matrices, sizes and positions, and of whole runs (`runPath` vs
`runPathSpec`). -/

/-- Most `|Â|` of a fixed-point glyph matrix (`2²⁴`). -/
def gxLinCap : Nat := 16777216

/-- Most `|X|`, `|Y|` (raw `Fixed`, `10⁻⁶` glyph units) on the fixed-point path (`2³⁶`). -/
def gxPtCap : Nat := 68719476736

/-- A glyph matrix's linear part in fixed point: entries `round(256 · m.{a,b,c,d} / 10⁶ · 2ᴷ)`
and `2ᴷ`, `2ᴷ⁻¹`. -/
structure GXf where
  /-- The shift `K` (`1 ≤ K ≤ 60`). -/
  k : Nat
  /-- `2ᴷ`. -/
  one : Int64
  /-- `2ᴷ⁻¹`. -/
  half : Int64
  /-- Scaled `m.a`. -/
  a : Int64
  /-- Scaled `m.b`. -/
  b : Int64
  /-- Scaled `m.c`. -/
  c : Int64
  /-- Scaled `m.d`. -/
  d : Int64

/-- `256 · q / 10⁶`: subpixels per raw `Fixed` unit. -/
def subPerRaw (q : Rat) : Rat := q * 256 / 1000000

/-- The largest `K` with `|q| · 2ᴷ ≤ 2²⁴` (`none` if even `K = 0` fails), capped at 60. -/
def gxShift (q : Rat) : Option Nat :=
  if q.num = 0 then some 60 else
  let qq := (gxLinCap * q.den) / q.num.natAbs
  if qq = 0 then none else some (min 60 (Nat.log2 qq))

/-- `round(q · 2ᴷ)` (halves up); `2ᴷ` is `Image.pow2` (`Nat.pow` goes through GMP, task 13.18). -/
def fixK (k : Nat) (q : Rat) : Int := roundDivI (q.num * (Image.pow2 k : Nat)) (q.den : Int)

/-- The fixed-point linear part of `m`, when some `K ≥ 1` keeps every entry within `2²⁴`. -/
def GXf.ofAff? (m : Aff) : Option GXf :=
  let la := subPerRaw m.a
  let lb := subPerRaw m.b
  let lc := subPerRaw m.c
  let ld := subPerRaw m.d
  match gxShift la, gxShift lb, gxShift lc, gxShift ld with
  | some ka, some kb, some kc, some kd =>
    let k := min (min ka kb) (min kc kd)
    if k = 0 then none else
    some { k, one := ((Image.pow2 k : Nat) : Int).toInt64, half := ((Image.pow2 (k - 1) : Nat) : Int).toInt64,
           a := (fixK k la).toInt64, b := (fixK k lb).toInt64, c := (fixK k lc).toInt64,
           d := (fixK k ld).toInt64 }
  | _, _, _, _ => none

/-- A glyph's translation in fixed point: `⌊256 · m.e⌋` and `round(frac(256 · m.e) · 2ᴷ)`, same
for `f`. -/
structure GOff where
  /-- `⌊256 · m.e⌋`. -/
  ex : Int
  /-- Fraction of `256 · m.e`, times `2ᴷ`, rounded. -/
  fx : Int64
  /-- `⌊256 · m.f⌋`. -/
  ey : Int
  /-- Fraction of `256 · m.f`, times `2ᴷ`, rounded. -/
  fy : Int64
  /-- Extra error bound of `fx`, `fy` (units of `2⁻ᴷ` subpixel; 0 when computed exactly). -/
  terr : Int64 := 0

/-- `⌊q⌋` and `round(frac q · 2ᴷ)` (in `[0, 2ᴷ]`). -/
def splitK (k : Nat) (q : Rat) : Int × Int64 :=
  (q.num / (q.den : Int), (roundDivI ((q.num % (q.den : Int)) * (Image.pow2 k : Nat)) (q.den : Int)).toInt64)

/-- The fixed-point translation of a glyph whose matrix has translation `(e, f)` (pixels). -/
def GXf.off (g : GXf) (e f : Rat) : GOff :=
  let x := splitK g.k (256 * e)
  let y := splitK g.k (256 * f)
  ⟨x.1, x.2, y.1, y.2, 0⟩

/-- The translation of a run's glyphs in fixed point, per font matrix: the glyph at offset
`tx = T / 10⁶` has translation `256 · (L.e + tx · rm.a, L.f + tx · rm.b)` (subpixels), stored as
`L`'s translation split by `GXf.off` plus the slopes `round(256 · rm.{a,b} / 10⁶ · 2ᴷ)`. -/
structure GTx where
  /-- `GXf.off` of `L`'s translation. -/
  base : GOff
  /-- Scaled `rm.a` (per raw unit of `tx`). -/
  va : Int64
  /-- Scaled `rm.b`. -/
  vb : Int64
  /-- Largest `|T|` handled: `min 2⁴⁰ ⌊2⁶¹ / max(|va|, |vb|, 1)⌋`, so `|va · T|, |vb · T| ≤ 2⁶¹`. -/
  tmax : Int64

/-- `2⁴⁰`, the bound on the slopes of `GTx.make?` and on `tmax`. Out of line (`noinline`): a
literal of `2³²` or more in a function body is parsed from its decimal string through GMP on
every call (`scripts/check-codegen.sh`, task 13.18). -/
@[noinline] def gxSlopeCap : Nat := 1099511627776

/-- `2⁶¹`, the bound on `|va · T|` (out of line, like `gxSlopeCap`). -/
@[noinline] def gxProdCap : Nat := 2305843009213693952

/-- The `GTx` of `L` and `rm` for `g`, when the slopes are within `2⁴⁰`. -/
def GTx.make? (g : GXf) (L rm : Aff) : Option GTx :=
  let va := fixK g.k (subPerRaw rm.a)
  let vb := fixK g.k (subPerRaw rm.b)
  if absLe va gxSlopeCap && absLe vb gxSlopeCap then
    let tmax : Nat := min gxSlopeCap (gxProdCap / max 1 (max va.natAbs vb.natAbs))
    some ⟨g.off L.e L.f, va.toInt64, vb.toInt64, (tmax : Int).toInt64⟩
  else none

/-- The fixed-point translation of the glyph at raw offset `T` (`|T| ≤ tmax`, so
`|va · T| ≤ 2⁶¹`): the base fraction plus `va · T`, carried into the integer part; the
rounding of the slopes adds at most `(|T| + 1)/2 + 1` units of `2⁻ᴷ` subpixel (`terr`). -/
def GTx.at? (g : GXf) (t : GTx) (T : Int) : Option GOff :=
  let T64 := T.toInt64
  if T64.toInt == T && T64.abs ≤ t.tmax then
    let wx := t.base.fx + t.va * T64
    let qx := fdiv64 wx g.one
    let wy := t.base.fy + t.vb * T64
    let qy := fdiv64 wy g.one
    some ⟨t.base.ex + qx.toInt, wx - qx * g.one, t.base.ey + qy.toInt, wy - qy * g.one,
      (T64.abs + 1) / 2 + 1⟩
  else none

/-- One device coordinate on the fixed-point path: `toSub` of `(ℓ_x·X + ℓ_y·Y)/(1 or 3) + ε`
when certified (see §3b), else `none`. `X`, `Y` must satisfy `|X|, |Y| ≤ gxPtCap`. -/
@[inline] def axisF (one half A C : Int64) (E : Int) (F terr : Int64) (X Y : Int64) (div3 : Bool) :
    Option Int :=
  let lin := A * X + C * Y
  let lin := if div3 then fdiv64 lin 3 else lin
  let t := lin + F + half
  let n := fdiv64 t one
  let r := t - n * one
  let err := (X.abs + Y.abs + 1) / 2 + 2 + terr
  if err ≤ r && r + err < one then some (E + n.toInt) else none

/-- A glyph-space point with raw coordinates `(X, Y)` (divided by 3 when `div3`) in subpixel
units clamped to `±lim`: the fixed-point path when certified, else `slow ()` (the exact
`Rat` value of the same point). -/
@[inline] def ptF (lim : Int) (g : GXf) (o : GOff) (X Y : Int) (div3 : Bool) (slow : Unit → FPt) :
    FPt :=
  let X64 := X.toInt64
  let Y64 := Y.toInt64
  if X64.toInt == X && Y64.toInt == Y && X64.abs ≤ 68719476736 && Y64.abs ≤ 68719476736 then
    let X := X64
    let Y := Y64
    match axisF g.one g.half g.a g.c o.ex o.fx o.terr X Y div3,
          axisF g.one g.half g.b g.d o.ey o.fy o.terr X Y div3 with
    | some u, some v => ⟨clampCoord u lim, clampCoord v lim⟩
    | _, _ => slow ()
  else slow ()

/-- The device current point of `segToD` from a glyph-space current point (`none`: the
device origin, `segToD`'s initial value). -/
def curD (mf : Unit → Aff) : Option Content.Point → Pt
  | some p => (mf ()).apply (ptOfPoint p)
  | none => ⟨0, 0⟩

/-- `segToD` on the fixed-point path: the current point is kept in glyph space; `mf` gives
the glyph's exact matrix for the `Rat` fallback. -/
def segToDF (lim : Int) (g : GXf) (o : GOff) (mf : Unit → Aff) (cur : Option Content.Point) :
    OSeg → DSeg × Option Content.Point
  | .moveTo p =>
    (.moveTo (ptF lim g o p.x.raw p.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint p)) lim),
      some p)
  | .lineTo p =>
    (.lineTo (ptF lim g o p.x.raw p.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint p)) lim),
      some p)
  | .quadTo c p =>
    let slowC1 := fun (_ : Unit) =>
      FPt.ofPt (twoThirds (curD mf cur) ((mf ()).apply (ptOfPoint c))) lim
    let c1 := match cur with
      | some p0 => ptF lim g o (p0.x.raw + 2 * c.x.raw) (p0.y.raw + 2 * c.y.raw) true slowC1
      | none => slowC1 ()
    let c2 := ptF lim g o (p.x.raw + 2 * c.x.raw) (p.y.raw + 2 * c.y.raw) true fun _ =>
      FPt.ofPt (twoThirds ((mf ()).apply (ptOfPoint p)) ((mf ()).apply (ptOfPoint c))) lim
    (.curveTo c1 c2
      (ptF lim g o p.x.raw p.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint p)) lim),
      some p)
  | .curveTo c1 c2 p =>
    (.curveTo
      (ptF lim g o c1.x.raw c1.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint c1)) lim)
      (ptF lim g o c2.x.raw c2.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint c2)) lim)
      (ptF lim g o p.x.raw p.y.raw false fun _ => FPt.ofPt ((mf ()).apply (ptOfPoint p)) lim),
      some p)
  | .close => (.closePath, cur)

/-- `outlineToD` on the fixed-point path (same result: §3b, suite `raster-glyph-spec`). -/
def outlineToDF (lim : Int) (g : GXf) (o : GOff) (mf : Unit → Aff) (ol : Outline) : DPath :=
  (ol.1.foldl (fun (acc : DPath × Option Content.Point) s =>
    let r := segToDF lim g o mf acc.2 s
    (acc.1.push r.1, r.2)) (Array.mkEmpty ol.1.size, none)).1

private theorem foldl_segToDF_size (lim : Int) (g : GXf) (o : GOff) (mf : Unit → Aff)
    (l : List OSeg) :
    ∀ (acc : DPath × Option Content.Point), (l.foldl (fun (acc : DPath × Option Content.Point) s =>
      let r := segToDF lim g o mf acc.2 s
      (acc.1.push r.1, r.2)) acc).1.size = acc.1.size + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons s rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp only [Array.size_push]; omega

/-- **Size law** of the fixed-point path: as many device segments as outline segments. -/
theorem outlineToDF_size (lim : Int) (g : GXf) (o : GOff) (mf : Unit → Aff) (ol : Outline) :
    (outlineToDF lim g o mf ol).size = ol.1.size := by
  unfold outlineToDF
  rw [← Array.foldl_toList, foldl_segToDF_size]
  simp

/-! ## 4. Glyph runs -/

/-- Most device segments of one glyph run (local constant; further glyphs of the run are not
drawn). -/
def maxRunSegs : Nat := 1048576

/-- Append a glyph's device path unless the run would exceed `maxRunSegs`. -/
def addGlyph (acc d : DPath) : DPath := if acc.size + d.size ≤ maxRunSegs then acc ++ d else acc

/-- `addGlyph` keeps the run within `maxRunSegs`. -/
theorem addGlyph_size_le (acc d : DPath) (h : acc.size ≤ maxRunSegs) :
    (addGlyph acc d).size ≤ maxRunSegs := by
  unfold addGlyph; split
  · simp only [Array.size_append]; omega
  · exact h

/-- The text-space matrix of a glyph at offset `tx`: `[Tfs·Th 0 0 Tfs tx Trise]`. -/
def glyphPlacement (r : GlyphRun) (tx : Fixed) : Aff :=
  let th := Fixed.toRat r.horizScaling / 100
  let tfs := Fixed.toRat r.font.size
  ⟨tfs * th, 0, 0, tfs, Fixed.toRat tx, Fixed.toRat r.rise⟩

/-- One step of `runPathSpec`: the glyph of a laid-out code appended to the run's path, every
point through the exact matrix (`outlineToD`). -/
def glyphStep (lim : Int) (fk : FontKey) (gs : GlyphSource) (r : GlyphRun) (rm : Aff)
    (acc : DPath × Cache) (e : List UInt8 × Fixed × Fixed) : DPath × Cache :=
  match gs.glyphOf e.1 with
  | .none => acc
  | some g =>
    match acc.2.outline fk gs g with
    | (.none, c) => (acc.1, c)
    | (some o, c) =>
      let m := gs.matrix g * glyphPlacement r e.2.1 * rm
      (addGlyph acc.1 (outlineToD lim m o), c)

/-- **Reference device path of a glyph run** (task 7.3a; the specification of `runPath`):
every laid-out code's glyph outline through its exact matrix
`FontMatrix × glyphPlacement × Tm × CTM × view`. -/
def runPathSpec (cfg : Fill.Config) (view : Aff) (fi : FontInfo) (fk : FontKey)
    (gs : GlyphSource) (r : GlyphRun) (cache : Cache) : DPath × Cache :=
  let entries := Text.layoutParts fi (Text.runTextState r) r.font.size Fixed.zero r.parts
  let rm := Aff.ofMatrix r.tm * Aff.ofMatrix r.ctm * view
  entries.foldl (glyphStep (cfg.coordLimit : Int) fk gs r rm) (#[], cache)

private theorem foldl_glyphStep_le (lim : Int) (fk : FontKey) (gs : GlyphSource) (r : GlyphRun)
    (rm : Aff) (l : List (List UInt8 × Fixed × Fixed)) :
    ∀ (acc : DPath × Cache), acc.1.size ≤ maxRunSegs →
      (l.foldl (glyphStep lim fk gs r rm) acc).1.size ≤ maxRunSegs := by
  induction l with
  | nil => intro acc h; exact h
  | cons e rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    unfold glyphStep
    split
    · exact h
    · split
      · exact h
      · exact addGlyph_size_le _ _ h

/-- **Run bound** of the reference: at most `maxRunSegs` segments. -/
theorem runPathSpec_size_le (cfg : Fill.Config) (view : Aff) (fi : FontInfo) (fk : FontKey)
    (gs : GlyphSource) (r : GlyphRun) (cache : Cache) :
    (runPathSpec cfg view fi fk gs r cache).1.size ≤ maxRunSegs :=
  foldl_glyphStep_le _ _ _ _ _ _ _ (by simp [maxRunSegs])

/-- The fixed-point data of the last font matrix of a run: that matrix `F`, its `GXf` (if
any) and `L = F × glyphPlacement r 0 × rm` (the glyph matrix at offset 0). -/
abbrev XfMemo := Option (Aff × Option GXf × Aff × Option GTx)

/-- The `GXf` and `L` for font matrix `F` (from the memo when `F` is the memo's matrix). The
glyph at offset `tx` has matrix `L` with translation `(L.e + tx·rm.a, L.f + tx·rm.b)`: only
the translation of `glyphPlacement` depends on `tx`. -/
def glyphXf (r : GlyphRun) (rm F : Aff) (memo : XfMemo) : Option GXf × Aff × Option GTx :=
  let fresh := fun (_ : Unit) =>
    let L := F * glyphPlacement r Fixed.zero * rm
    let xf := GXf.ofAff? L
    (xf, L, xf.bind fun g => GTx.make? g L rm)
  match memo with
  | some (F', xf, L, t) => if F' = F then (xf, L, t) else fresh ()
  | .none => fresh ()

/-- One step of `runPath`: as `glyphStep`, through the fixed-point path (`outlineToDF`). -/
def glyphStepF (lim : Int) (fk : FontKey) (gs : GlyphSource) (r : GlyphRun) (rm : Aff)
    (acc : DPath × Cache × XfMemo) (e : List UInt8 × Fixed × Fixed) : DPath × Cache × XfMemo :=
  match gs.glyphOf e.1 with
  | .none => acc
  | some g =>
    match acc.2.1.outline fk gs g with
    | (.none, c) => (acc.1, c, acc.2.2)
    | (some o, c) =>
      let F := gs.matrix g
      let xl := glyphXf r rm F acc.2.2
      let mf := fun (_ : Unit) => F * glyphPlacement r e.2.1 * rm
      let d := match xl.1 with
        | some x =>
          let off := match xl.2.2.bind fun t => GTx.at? x t e.2.1.raw with
            | some off => off
            | .none =>
              let tx := Fixed.toRat e.2.1
              x.off (xl.2.1.e + tx * rm.a) (xl.2.1.f + tx * rm.b)
          outlineToDF lim x off mf o
        | .none => outlineToD lim (mf ()) o
      (addGlyph acc.1 d, c, some (F, xl.1, xl.2.1, xl.2.2))

/-- **The device path of a glyph run** through `view` (page → device pixels): every laid-out
code's glyph outline (positions from `Text.layoutParts` with the font's `FontInfo`), at most
`maxRunSegs` segments; and the updated cache. Points go through the fixed-point path (§3b);
the result equals `runPathSpec`'s (suite `raster-glyph-spec`). -/
def runPath (cfg : Fill.Config) (view : Aff) (fi : FontInfo) (fk : FontKey) (gs : GlyphSource)
    (r : GlyphRun) (cache : Cache) : DPath × Cache :=
  let entries := Text.layoutParts fi (Text.runTextState r) r.font.size Fixed.zero r.parts
  let rm := Aff.ofMatrix r.tm * Aff.ofMatrix r.ctm * view
  let res := entries.foldl (glyphStepF (cfg.coordLimit : Int) fk gs r rm) (#[], cache, .none)
  (res.1, res.2.1)

private theorem foldl_glyphStepF_le (lim : Int) (fk : FontKey) (gs : GlyphSource) (r : GlyphRun)
    (rm : Aff) (l : List (List UInt8 × Fixed × Fixed)) :
    ∀ (acc : DPath × Cache × XfMemo), acc.1.size ≤ maxRunSegs →
      (l.foldl (glyphStepF lim fk gs r rm) acc).1.size ≤ maxRunSegs := by
  induction l with
  | nil => intro acc h; exact h
  | cons e rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    unfold glyphStepF
    split
    · exact h
    · split
      · exact h
      · exact addGlyph_size_le _ _ h

/-- **Run bound**: the device path of a run has at most `maxRunSegs` segments. -/
theorem runPath_size_le (cfg : Fill.Config) (view : Aff) (fi : FontInfo) (fk : FontKey)
    (gs : GlyphSource) (r : GlyphRun) (cache : Cache) :
    (runPath cfg view fi fk gs r cache).1.size ≤ maxRunSegs :=
  foldl_glyphStepF_le _ _ _ _ _ _ _ (by simp [maxRunSegs])

/-- Whether a render mode fills (0, 2, 4, 6). -/
def TextRenderMode.fills : TextRenderMode → Bool
  | .fill | .fillStroke | .fillClip | .fillStrokeClip => true
  | _ => false

/-- Whether a render mode strokes (1, 2, 5, 6). -/
def TextRenderMode.strokes : TextRenderMode → Bool
  | .stroke | .fillStroke | .strokeClip | .fillStrokeClip => true
  | _ => false

/-! ### Column groups (task 7.2h)

A glyph run is one nonzero fill (§4 of the module doc), but filling a whole text line at once
keeps hundreds of edges active on every sample row, and the filler's per-row crossing sort
(`Fill.sortAct`: insertion sort with a swap budget, then `mergeSort`) dominated text pages.
`columnGroups` splits the run's device path into groups of whole subpaths whose **pixel
columns** are disjoint (column `⌊x / 256⌋` of every point, control points included, so every
curve and chord stays inside): the subpaths' column intervals are merged by overlap (sorted by
left end); a subpath sharing a column with another is in its group. Filled separately, the
groups give the same coverage byte for every pixel as the whole path: on a sample row each
group's crossings come from closed polygons (net winding 0), so with nonzero the inside spans
of the whole path are exactly the union of the groups' spans, and each pixel column receives
spans from one group only; every other group's mask has coverage 0 there, which compositing
leaves untouched (`Clip.blendPx` with opacity 0). Pages are byte-identical with and without
the split (checked on the pdfTeX pages of 7.4). A path not starting with `moveTo` is not
split. Pattern-coloured fills are not split. -/

/-- Pixel column of a subpixel x coordinate. -/
def colOf (x : Int) : Int := x / 256

/-- Widen a column interval by a device point. -/
def widenCol (iv : Int × Int) (p : FPt) : Int × Int := (min iv.1 (colOf p.x), max iv.2 (colOf p.x))

/-- The subpath index of every segment and the column interval of every subpath (a new
subpath at each `moveTo`). -/
def subpathCols (dp : DPath) : Array Nat × Array (Int × Int) :=
  dp.foldl (fun (acc : Array Nat × Array (Int × Int)) s =>
    let (sid, ext) := acc
    match s with
    | .moveTo p => (sid.push ext.size, ext.push (colOf p.x, colOf p.x))
    | .lineTo p => (sid.push (ext.size - 1), ext.modify (ext.size - 1) (widenCol · p))
    | .curveTo c1 c2 p =>
      (sid.push (ext.size - 1), ext.modify (ext.size - 1) (fun iv => widenCol (widenCol (widenCol iv c1) c2) p))
    | .closePath => (sid.push (ext.size - 1), ext)) (#[], #[])

/-- Group ids of the subpaths: column intervals merged by overlap (in order of left end);
and the number of groups. -/
def colComponents (ext : Array (Int × Int)) : Array Nat × Nat :=
  let lo := fun (i : Nat) => (ext[i]?.getD (0, 0)).1
  let order := (Array.range ext.size).mergeSort (fun i j => lo i ≤ lo j)
  let r := order.foldl (fun (acc : Array Nat × Nat × Int) i =>
    let (comp, n, hi) := acc
    let iv := ext[i]?.getD (0, 0)
    if n = 0 || hi < iv.1 then (comp.setIfInBounds i n, n + 1, iv.2)
    else (comp.setIfInBounds i (n - 1), n, max hi iv.2)) (Array.replicate ext.size 0, 0, 0)
  (r.1, r.2.1)

/-- **Split a run's device path into column-disjoint groups** of whole subpaths (segment
order kept within each group); `#[dp]` when the path does not start with `moveTo`. -/
def columnGroups (dp : DPath) : Array DPath :=
  match dp[0]? with
  | some (DSeg.moveTo _) =>
    let (sid, ext) := subpathCols dp
    let (comp, n) := colComponents ext
    if n ≤ 1 then #[dp] else
    (dp.zip sid).foldl (fun (gs : Array DPath) (s, k) =>
      gs.modify (comp[k]?.getD 0) (·.push s)) (Array.replicate n #[])
  | _ => #[dp]

/-! ### Stroked text (task 13.51)

The stroke of a glyph run (render modes 1, 2, 5, 6) is 7.2b's stroker on the run's device path
(`Stroke.strokeDPath`), its outline filled with the nonzero rule. Before task 13.51 that fill
was `Fill.fillEdges` with **0 counted steps**, so the render work allowance could not stop a
long stroked run. Now it is filled as a path stroke is (task 13.46, `Clip.strokeFillN`): within
what is left of the allowance after the run's fill groups, its counted steps charged, an outline
whose fill alone exceeds the remaining room not rasterized (task 13.36's rule). The cap is
`Clip.strokeEdgeCapN` of the device path's size, which the stroker never exceeds
(`runStrokeEdges_size_le`), so with enough room the mask is the old one (`runStroke_eq`). The
construction of the outline itself is 7.2b's bound and not counted (as for path strokes).
Until task 13.54 that construction happened before the fill was checked: one `1 Tr` run of
250,000 overlapping 700-pt glyphs (10⁶ device segments, about 400 outline edges per glyph) held
about 11 GB of outline edges at 72 dpi before the page stopped. Now, when the room is below the
fill's bound, the outline is built against the room (`runStrokeEdgesR`, `Stroke.strokeDPathR`)
and its construction stops once the charge of the edges built so far exceeds it; the stroke then
paints nothing and counts `room + 1` (the page is over its allowance). -/

/-- Most outline edges of a glyph run's stroke: `Clip.strokeEdgeCapN` for the size of the run's
device path `dp`. -/
def runStrokeCap (cfg : Fill.Config) (dp : DPath) : Nat := Clip.strokeEdgeCapN cfg dp.size

/-- The outline edges of a glyph run's stroke: 7.2b's stroker (`Stroke.strokeDPath`) on the
run's device path `dp`, with the run's line style and CTM. -/
def runStrokeEdges (cfg : Fill.Config) (view : Aff) (r : GlyphRun) (dp : DPath) : Array Edge :=
  let geo := Stroke.Geo.make (Stroke.userToSub view r.stroke.ctm)
    (Fixed.toRat r.stroke.line.width) cfg
  Stroke.strokeDPath cfg geo r.stroke.line dp

/-- The stroker's outline of a glyph run is within `runStrokeCap` (`Stroke.strokeDPath_size_le`,
`Stroke.subpaths_bound`). -/
theorem runStrokeEdges_size_le (cfg : Fill.Config) (view : Aff) (r : GlyphRun) (dp : DPath) :
    (runStrokeEdges cfg view r dp).size ≤ runStrokeCap cfg dp := by
  unfold runStrokeEdges runStrokeCap Clip.strokeEdgeCapN
  have h1 := Stroke.strokeDPath_size_le cfg
    (Stroke.Geo.make (Stroke.userToSub view r.stroke.ctm) (Fixed.toRat r.stroke.line.width) cfg)
    r.stroke.line dp
  rw [Stroke.Geo.make_polyCap] at h1
  have h2 := Stroke.subpaths_bound cfg dp
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  omega

/-- A run's device path has at most `maxRunSegs` segments (`runPath_size_le`), so its stroke cap
is at most `Clip.strokeEdgeCapN cfg maxRunSegs`. -/
theorem runStrokeCap_le (cfg : Fill.Config) (dp : DPath) (h : dp.size ≤ maxRunSegs) :
    runStrokeCap cfg dp ≤ Clip.strokeEdgeCapN cfg maxRunSegs := by
  unfold runStrokeCap Clip.strokeEdgeCapN
  refine Nat.mul_le_mul_left _ ?_
  have := Nat.mul_le_mul_left (max 2 cfg.segCap) h
  omega

/-- The outline of a glyph run's stroke built against the room `room` of its fill over `win`
(task 13.54, `Stroke.strokeDPathR`): `runStrokeEdges`, or `none` when the construction stopped. -/
def runStrokeEdgesR (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun) (dp : DPath)
    (room : Nat) : Option (Array Edge) :=
  let geo := Stroke.Geo.make (Stroke.userToSub view r.stroke.ctm)
    (Fixed.toRat r.stroke.line.width) cfg
  Stroke.strokeDPathR cfg room win geo r.stroke.line dp

/-- An outline `runStrokeEdgesR` returns is `runStrokeEdges`'s. -/
theorem runStrokeEdgesR_some (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun)
    (dp : DPath) (room : Nat) (es : Array Edge)
    (h : runStrokeEdgesR cfg view win r dp room = some es) :
    es = runStrokeEdges cfg view r dp :=
  Stroke.strokeDPathR_some cfg room win _ r.stroke.line dp es h

/-- **The stroke mask of a glyph run** (task 13.51) inside the device window `win`, with the
counted steps of its fill: the run's outline filled by `Clip.strokeFillN` within `room`. When
`room` is below the bound of that fill the outline is built against it (task 13.54,
`runStrokeEdgesR`); if its construction stops, nothing is painted and the stroke counts
`room + 1`. -/
def runStroke (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun) (dp : DPath)
    (room : Nat) : Mask × Nat :=
  if room < win.height * (cfg.samples * runStrokeCap cfg dp + win.width + 1) then
    match runStrokeEdgesR cfg view win r dp room with
    | some es => Clip.strokeFillN cfg room (runStrokeCap cfg dp) es win
    | none => ({}, room + 1)
  else Clip.strokeFillN cfg room (runStrokeCap cfg dp) (runStrokeEdges cfg view r dp) win

/-- **Work bound of a glyph run's stroke**: at most `h · (S · runStrokeCap + w + 1)` for the
window's height `h` and width `w`, whatever the room. -/
theorem runStroke_steps_le (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun)
    (dp : DPath) (room : Nat) :
    (runStroke cfg view win r dp room).2 ≤
      win.height * (cfg.samples * runStrokeCap cfg dp + win.width + 1) := by
  unfold runStroke
  split
  · rename_i hr
    split
    · exact Clip.strokeFillN_steps_le cfg room _ _ win
    · exact hr
  · exact Clip.strokeFillN_steps_le cfg room _ _ win

/-- With `room` covering the bound of `runStroke_steps_le`, `runStroke` does not depend on it. -/
theorem runStroke_room_eq (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun)
    (dp : DPath) (r1 r2 : Nat)
    (h1 : win.height * (cfg.samples * runStrokeCap cfg dp + win.width + 1) ≤ r1)
    (h2 : win.height * (cfg.samples * runStrokeCap cfg dp + win.width + 1) ≤ r2) :
    runStroke cfg view win r dp r1 = runStroke cfg view win r dp r2 := by
  unfold runStroke
  simp only [Nat.not_lt.2 h1, Nat.not_lt.2 h2, ↓reduceIte]
  exact Clip.strokeFillN_room_eq cfg r1 r2 _ _ win h1 h2

/-- **Same mask as before task 13.51**: with room covering the bound of `runStroke_steps_le`,
the stroke mask is the plain fill of the stroker's outline (`Fill.fillEdges`, what `runMasks`
painted before). -/
theorem runStroke_eq (cfg : Fill.Config) (view : Aff) (win : IRect) (r : GlyphRun) (dp : DPath)
    (room : Nat) (h : win.height * (cfg.samples * runStrokeCap cfg dp + win.width + 1) ≤ room) :
    (runStroke cfg view win r dp room).1 =
      fillEdges (runStrokeEdges cfg view r dp) .nonzero win cfg := by
  unfold runStroke
  simp only [Nat.not_lt.2 h, ↓reduceIte]
  exact Clip.strokeFillN_eq_fillEdges cfg room _ _ win (runStrokeEdges_size_le cfg view r dp) h

/-- The page's fonts for rendering: positions (`Text.FontTable`) and outlines. -/
structure PageFonts where
  /-- Widths and code splitting (as text extraction). -/
  fonts : FontTable
  /-- Glyph programs. -/
  sources : SourceTable
  /-- Decoded image XObjects (task 7.3b). -/
  images : Image.ImageTable := {}
  /-- Shadings and shading patterns of the page (task 7.3d). -/
  shadings : Shading.ShadingTable := {}
  /-- Tiling patterns of the page and nested in its cells (tasks 7.3h1, 7.3h2). -/
  tilings : Tiling.TilingTable := {}
  /-- The glyphs of a run whose font has no source (a `Tf` naming no font resource): the
  "hail mary" substitute (task 7.7, `hailMarySource`), when the Shell found one. -/
  fallback : Option GlyphSource := .none

/-- The glyph source of a run's font: its own, else the fallback (task 7.7). -/
def PageFonts.source (pf : PageFonts) (f : FontRef) : Option GlyphSource :=
  (pf.sources.get f).orElse fun _ => pf.fallback

/-- Does a run colour with its pattern use name a loaded shading or tiling pattern? -/
def PageFonts.isPattern (pf : PageFonts) (c : Color) (u : Option Content.PatternUse) : Bool :=
  (pf.shadings.patternOf c u).isSome || (pf.tilings.tileOf c u).isSome

/-- **Per-run hook**: the coverage masks of a glyph run inside the device window `win`, in
painting order, each with its colour, alpha and counted work: the fill (modes 0, 2, 4, 6) then
the stroke (modes 1, 2, 5, 6); nothing for modes 3 and 7 or a font without outlines. Task
16.9c: in a window of a page (`cfg.page`), a mask painted with a loaded pattern also carries
the rectangle the whole page's mask ∩ clip (`clip`) has, computed from geometry with the page
box as the window (`Tiling.clipRectIn`, `Tiling.edgesRect`), so the pattern is anchored as on
the whole page (`paintAll`); `none` otherwise. -/
def runMasks (cfg : Fill.Config) (view : Aff) (win : IRect) (pf : PageFonts) (cache : Cache)
    (r : GlyphRun) (clip : Content.Clip := []) (room : Nat := Clip.noLimit) :
    List (Mask × Color × Comp × Nat × Option IRect) × Cache :=
  if !r.renderMode.paints then ([], cache) else
  match pf.source r.font with
  | .none => ([], cache)
  | some gs =>
    let (dp, cache) := runPath cfg view (pf.fonts.get r.font) (Text.fontKey r.font) gs r cache
    if dp.size = 0 then ([], cache) else
    -- the whole page's clip rectangle and clip window (in window coordinates)
    let pc : Option (Option IRect × IRect) := cfg.page.map fun P =>
      let c := Tiling.clipRectIn cfg view P clip
      (c, Tiling.clipWindowIn P c)
    let flat := !pf.isPattern r.fill.color r.fill.pattern
    -- The fill masks and their work (counted rows plus the compositing of a flat colour).
    let fillA : Array (Mask × Color × Comp × Nat) × Nat :=
      if TextRenderMode.fills r.renderMode then
        let groups := if flat then columnGroups dp else #[dp]
        -- Render work allowance (task 13.4b), checked per fill: no further group is filled once
        -- the work of those already filled (their counted rows, plus the compositing of a flat
        -- colour, which `paintAll` charges exactly so) exceeds `room`. Same masks, in the same
        -- order, when it never does. Task 13.54: each group is filled within what is left of
        -- `room` (`fillEdgesCountedR`, task 13.36): a group whose count alone exceeds it is not
        -- rasterized (all-zero mask, the same count), and no group follows it.
        groups.foldl (fun (acc : Array (Mask × Color × Comp × Nat) × Nat) g =>
          if room < acc.2 then acc else
          let f := fillEdgesCountedR (room - acc.2) (flatten cfg win g) .nonzero win cfg
          let rr := f.1.rect.inter win
          (acc.1.push (f.1, r.fill.color, r.fill.alpha, f.2),
            acc.2 + f.2 + (if flat then rr.width * rr.height else 0))) (#[], 0)
      else (#[], 0)
    -- Task 16.9c: the page rectangle of a pattern-painted fill (one mask, the whole path).
    let fillP : Option IRect := if flat then none else
      pc.map fun (c, w) => Tiling.combineRect (Tiling.edgesRect (flatten cfg w dp) w) c
    let fillM : List (Mask × Color × Comp × Nat × Option IRect) :=
      fillA.1.toList.map fun (mk, col, a, n) => (mk, col, a, n, fillP)
    -- Task 13.51: the stroke's outline is filled within what the fill left of `room` and its
    -- counted steps are charged (`runStroke`); no stroke once the fill alone exceeds `room`.
    -- Task 16.9c: a pattern-painted stroke carries the page rectangle of the stroker's outline.
    let strokeM : List (Mask × Color × Comp × Nat × Option IRect) :=
      if TextRenderMode.strokes r.renderMode then
        if room < fillA.2 then [] else
        let f := runStroke cfg view win r dp (room - fillA.2)
        let mkp := if !pf.isPattern r.stroke.color r.stroke.pattern then none else
          pc.map fun (c, w) => Tiling.combineRect (Tiling.edgesRect (runStrokeEdges cfg view r dp) w) c
        [(f.1, r.stroke.color, r.stroke.alpha, f.2, mkp)]
      else []
    (fillM ++ strokeM, cache)

/-- **Whole pages are untouched by task 16.9c**: without a page box (a whole page, or a buffer
of its own), no run mask carries a page rectangle, so `paintAll` calls the pattern painters
exactly as before. -/
theorem runMasks_page_none (cfg : Fill.Config) (view : Aff) (win : IRect) (pf : PageFonts)
    (cache : Cache) (r : GlyphRun) (clip : Content.Clip) (room : Nat) (h : cfg.page = none) :
    ∀ x ∈ (runMasks cfg view win pf cache r clip room).1, x.2.2.2.2 = none := by
  intro x hx
  unfold runMasks at hx
  simp only [h, Option.map_none, ite_self] at hx
  split at hx
  · simp at hx
  · split at hx
    · simp at hx
    · split at hx
      · simp at hx
      · simp only [List.mem_append, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩ | hx
        · rfl
        · revert hx
          repeat' split
          all_goals first
            | (intro hx; simp only [List.mem_singleton] at hx; subst hx; rfl)
            | (intro hx; simp at hx)

/-! ## 5. Pages -/

/-- Rendering state: the path renderer's state, the outline cache, the transparency state and
the Type 3 glyph cache. -/
structure TState where
  /-- Page buffer, clip cache, counted work. -/
  rs : Clip.RState
  /-- Outline cache. -/
  cache : Cache := {}
  /-- Transparency layers and soft masks (task 7.3c). -/
  tx : Transparency.TxState := {}
  /-- Page-wide Type 3 glyph bitmap cache (task 7.3l, bounded: `Type3.maxGlyphCache` entries,
  `Type3.maxGlyphCacheBytes` bytes). -/
  t3 : Type3.GlyphCache := Type3.GlyphCache.empty

/-- Paint a list of masks through one clip (cache and work of `clipMaskC` charged once). A
mask whose colour is a pattern colour that `look` resolves to a loaded shading pattern (task
7.3f: pattern-coloured text) is painted with the pattern through mask ∩ clip
(`Shading.paintPattern`); one that `tl` resolves to a loaded tiling pattern (task 7.3h2) is
painted with the tiling through mask ∩ clip (`Tiling.paintTilingMask`, cells by `paint`);
every other mask with its flat colour. A mask's rectangle on the whole page (`runMasks`, task
16.9c; `none` for a whole page) goes to both pattern painters, so a window paints what the
page does. -/
def paintAll (cfg : Fill.Config) (m : Aff) (W H : Nat)
    (look : Color → Option (Shading.Pattern × Matrix))
    (tl : Color → Option (Tiling.Tiling × Aff × Color)) (paint : Tiling.CellPainter)
    (cm : Option Mask) (cc : Clip.ClipCache)
    (s : Nat) (st : Clip.RState) : List (Mask × Color × Comp × Nat × Option IRect) → Clip.RState
  | [] => { st with cache := cc, steps := st.steps + s }
  | (mk, col, a, w, mkp) :: rest =>
    let st' := match look col with
      | some (pat, base) =>
        Shading.paintPattern cfg m W H st pat base (Clip.combine mk cm) a cc (s + w) mkp
      | none =>
        match tl col with
        | some (tp, pm, uc) =>
          Tiling.paintTilingMask paint m W H st tp pm uc cm mk a cc (s + w) cfg.page mkp
        | none => Clip.paintMask W H st cm mk col a cc (s + w)
    paintAll cfg m W H look tl paint cm cc 0 st' rest

/-- The shading pattern a glyph-run mask colour denotes: the fill's pattern use for the fill
colour, else the stroke's. -/
def runPattern (tbl : Shading.ShadingTable) (r : GlyphRun) (c : Color) :
    Option (Shading.Pattern × Matrix) :=
  tbl.patternOf c (if c = r.fill.color then r.fill.pattern else r.stroke.pattern)

/-- The tiling pattern a glyph-run mask colour denotes (task 7.3h2), as `runPattern`. -/
def runTiling (tbl : Tiling.TilingTable) (r : GlyphRun) (c : Color) :
    Option (Tiling.Tiling × Aff × Color) :=
  tbl.tileOf c (if c = r.fill.color then r.fill.pattern else r.stroke.pattern)

/-- Render one display item with the tiling cell painter `paint`: glyph runs here, images
(7.3b), shadings and pattern fills and strokes (7.3d, 7.3f), tiling-pattern fills, strokes and
text (7.3h1, 7.3h2), everything else by `Clip.renderItem`. -/
def renderItemWith (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) (paint : Tiling.CellPainter) (st : TState) : DisplayItem → TState
  | .glyphRun r clip =>
    if !r.renderMode.paints then st else
    match (pf.sources.get r.font).bind (·.t3) with
    | some f =>
      let q := Type3.renderRun cfg paint m W H (pf.fonts.get r.font) f st.rs st.t3 r clip
      { st with rs := q.1, t3 := q.2 }
    | .none =>
    let c := Clip.clipMaskC cfg m W H st.rs.room st.rs.cache clip
    let (ms, cache) :=
      runMasks cfg m (Clip.itemWindow W H c.1) pf st.cache r clip (st.rs.room - c.2.2)
    let rs := paintAll cfg m W H (runPattern pf.shadings r) (runTiling pf.tilings r) paint
      c.1 c.2.1 c.2.2 st.rs ms
    { st with rs, cache }
  | .image src ctm fill clip => { st with rs := Image.renderImage cfg m W H pf.images st.rs src ctm fill clip }
  | .shading name r ctm fill clip =>
    { st with rs := Shading.renderShading cfg m W H pf.shadings st.rs r name ctm fill.alpha clip }
  | .fillPath p rule style clip =>
    match pf.tilings.tileOf style.color style.pattern with
    | some (pat, pm, uc) =>
      let rs := Tiling.renderTilingFill cfg paint m W H st.rs pat pm uc p rule style.alpha clip
      { st with rs }
    | none => { st with rs := Shading.renderFill cfg m W H pf.shadings st.rs p rule style clip }
  | .strokePath p style clip =>
    match pf.tilings.tileOf style.color style.pattern with
    | some (pat, pm, uc) =>
      { st with rs := Tiling.renderTilingStroke cfg paint stroke m W H st.rs pat pm uc p style clip }
    | none =>
      { st with rs := Shading.renderStroke cfg m W H stroke pf.shadings st.rs p style clip }
  | it => { st with rs := Clip.renderItem cfg m W H stroke st.rs it }

/-- `paintAll` preserves the buffer size. -/
theorem paintAll_size (cfg : Fill.Config) (m : Aff) (W H : Nat)
    (look : Color → Option (Shading.Pattern × Matrix))
    (tl : Color → Option (Tiling.Tiling × Aff × Color)) (paint : Tiling.CellPainter)
    (cm : Option Mask) (cc : Clip.ClipCache) :
    ∀ (s : Nat) (st : Clip.RState) (l : List (Mask × Color × Comp × Nat × Option IRect)),
      (paintAll cfg m W H look tl paint cm cc s st l).buf.size = st.buf.size
  | _, _, [] => rfl
  | s, st, (mk, col, a, w, mkp) :: rest => by
    simp only [paintAll]
    rw [paintAll_size cfg m W H look tl paint cm cc 0 _ rest]
    split
    · exact Shading.paintPattern_size _ _ _ _ _ _ _ _ _ _ _ _
    · split
      · exact Tiling.paintTilingMask_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · simp only [Clip.paintMask, Clip.composite_size]

/-- One item preserves the buffer size, whatever the cell painter. -/
theorem renderItemWith_size (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) (paint : Tiling.CellPainter) (st : TState) (it : DisplayItem) :
    (renderItemWith cfg m W H stroke pf paint st it).rs.buf.size = st.rs.buf.size := by
  cases it with
  | glyphRun r clip =>
    simp only [renderItemWith]
    split
    · rfl
    · split
      · exact Type3.renderRun_size _ _ _ _ _ _ _ _ _ _ _
      · exact paintAll_size _ _ _ _ _ _ _ _ _ _ _ _
  | image src ctm fill clip =>
    simp only [renderItemWith]; exact Image.renderImage_size _ _ _ _ _ _ _ _ _ _
  | shading name r ctm fill clip =>
    simp only [renderItemWith]; exact Shading.renderShading_size _ _ _ _ _ _ _ _ _ _ _
  | fillPath p rule style clip =>
    simp only [renderItemWith]
    split
    · exact Tiling.renderTilingFill_size _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact Shading.renderFill_size _ _ _ _ _ _ _ _ _ _
  | strokePath p style clip =>
    simp only [renderItemWith]
    split
    · exact Tiling.renderTilingStroke_size _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact Shading.renderStroke_size _ _ _ _ _ _ _ _ _ _
  | _ => simp only [renderItemWith]; exact Clip.renderItem_size _ _ _ _ _ _ _

/-- `renderItemWith` keeps the transparency state. -/
theorem renderItemWith_tx (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) (paint : Tiling.CellPainter) (st : TState) (it : DisplayItem) :
    (renderItemWith cfg m W H stroke pf paint st it).tx = st.tx := by
  cases it <;> simp only [renderItemWith] <;> (try split) <;> (try split) <;> rfl

/-- The items an `sh` item is painted as (task 7.3f): with `Normal` blending and no soft mask,
itself; otherwise bracketed by a non-isolated, non-knockout transparency group of alpha 1
carrying the item's blend mode and soft mask, the item inside painted plainly with its `ca`.
The transparency driver composites that group exactly as it composites a fill with that
blend mode and soft mask (`Transparency.beginGroup` and `itemFx` both open one layer with the
same effect), since `Transparency.itemFx` does not look at `sh` items. -/
def liftShItem : DisplayItem → List DisplayItem
  | .shading n r ctm f clip =>
    if f.blend = .normal ∧ f.smask.isNone then [.shading n r ctm f clip]
    else [.groupBegin { blend := f.blend, smask := f.smask },
          .shading n r ctm { f with blend := .normal, smask := none } clip, .groupEnd]
  | it => [it]

/-- Apply `liftShItem` to a display list and, up to `fuel` levels, inside soft masks. -/
def liftSh : Nat → DisplayList → DisplayList
  | 0, items => items.foldl (fun acc it => Interp.pushAll acc (liftShItem it)) #[]
  | k + 1, items => items.foldl (fun acc it =>
      match it with
      | .softMask id info inner => acc.push (.softMask id info (liftSh k inner))
      | it => Interp.pushAll acc (liftShItem it)) #[]

/-- The transparency driver's view of `TState` for an item painter `paintItem` (task 7.3c;
task 7.3h2: shared by the page and the tiling cells). -/
def painterWith (cfg : Fill.Config) (m : Aff) (W H : Nat) (paintItem : TState → DisplayItem → TState) :
    Transparency.Painter TState where
  buf := (·.rs.buf)
  setBuf := fun st b => { st with rs := { st.rs with buf := b } }
  tx := (·.tx)
  setTx := fun st t => { st with tx := t }
  paint := paintItem
  bound := fun it => some (Clip.itemBound cfg m W H it)
  work := fun st => st.rs.steps
  charge := fun st n => { st with rs := { st.rs with steps := st.rs.steps + n } }
  stop := fun st => decide (st.rs.limit < st.rs.steps)

/-- **A full cell painter** (task 7.3h2) from an item painter: the cell's items (shadings
lifted, as on the page) through the transparency driver (`Transparency.renderTx`, a fresh
`TState` on the given buffer, the cell's own `w × h` layers and soft masks), each item painted
by `paintItem pb Tc w h`, `pb` the buffer's page box (task 16.9c, `Tiling.CellPainter`).
Returns the buffer and the counted work. -/
def cellRender (cfg : Fill.Config)
    (paintItem : Option IRect → Aff → Nat → Nat → TState → DisplayItem → TState) :
    Tiling.CellPainter := fun pb Tc w h b items =>
  let st := (liftSh Transparency.maxMaskDepth items).foldl
    (Transparency.renderTx (painterWith { cfg with page := pb } Tc w h (paintItem pb Tc w h)) w h
      Transparency.maxMaskDepth)
    { rs := { buf := b } }
  (st.rs.buf, st.rs.steps)

/-- **The cell painter at tiling depth `d`** (task 7.3h2): at depth `k + 1`, the cell's items
are painted with the full item painter (`renderItemWith`: paths, text, images, shadings,
transparency), whose own tiling patterns are painted at depth `k`; at depth 0, paths only
(`Tiling.pathPainter`: patterns there paint mid grey). Structural recursion on the depth. The
cell's items are painted with the buffer's page box as `Fill.Config.page` (task 16.9c: a part of
a larger layer, mode-B tiling cells and Type 3 glyph layers cut by a window). -/
def cellPainterD (cfg : Fill.Config) (stroke : Clip.StrokeFn) (pf : PageFonts) :
    Nat → Tiling.CellPainter
  | 0 => Tiling.pathPainter cfg
  | k + 1 => cellRender cfg fun pb Tc w h =>
    renderItemWith { cfg with page := pb } Tc w h stroke pf (cellPainterD cfg stroke pf k)

/-- Render one display item (`renderItemWith`, tiling cells painted at depth
`Tiling.maxTileDepth`), unless the render work allowance is spent (task 13.4b: `rs.steps >
rs.limit`; the state is returned as it is). -/
def renderItemG (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn) (pf : PageFonts)
    (st : TState) (it : DisplayItem) : TState :=
  if st.rs.limit < st.rs.steps then st else
  renderItemWith cfg m W H stroke pf (cellPainterD { cfg with page := none } stroke pf Tiling.maxTileDepth) st it

/-- One item preserves the buffer size. -/
theorem renderItemG_size (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) (st : TState) (it : DisplayItem) :
    (renderItemG cfg m W H stroke pf st it).rs.buf.size = st.rs.buf.size := by
  unfold renderItemG; split
  · rfl
  · exact renderItemWith_size _ _ _ _ _ _ _ _ _

/-- `renderItemG` keeps the transparency state. -/
theorem renderItemG_tx (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) (st : TState) (it : DisplayItem) :
    (renderItemG cfg m W H stroke pf st it).tx = st.tx := by
  unfold renderItemG; split
  · rfl
  · exact renderItemWith_tx _ _ _ _ _ _ _ _ _

/-- The transparency driver's view of `TState` (task 7.3c). -/
def painterG (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn) (pf : PageFonts) :
    Transparency.Painter TState :=
  painterWith cfg m W H (renderItemG cfg m W H stroke pf)

/-- `painterG` is lawful. -/
theorem painterG_lawful (cfg : Fill.Config) (m : Aff) (W H : Nat) (stroke : Clip.StrokeFn)
    (pf : PageFonts) : (painterG cfg m W H stroke pf).Lawful where
  buf_setBuf := fun _ _ => rfl
  tx_setBuf := fun _ _ => rfl
  buf_setTx := fun _ _ => rfl
  tx_setTx := fun _ _ => rfl
  paint_size := renderItemG_size cfg m W H stroke pf
  paint_tx := renderItemG_tx cfg m W H stroke pf

/-- **A cell painter keeps the cell buffer's size** (task 7.3h2; `4 · w · h` in, `4 · w · h`
out), at every depth. -/
theorem cellPainterD_size (cfg : Fill.Config) (stroke : Clip.StrokeFn) (pf : PageFonts) (d : Nat)
    (pb : Option IRect) (Tc : Aff) (w h : Nat) (b : ByteArray) (items : DisplayList)
    (hb : b.size = 4 * w * h) :
    (cellPainterD cfg stroke pf d pb Tc w h b items).1.size = 4 * w * h := by
  cases d with
  | zero =>
    simp only [cellPainterD, Tiling.pathPainter]
    rw [← Array.foldl_toList, Clip.foldl_renderItem_size]; exact hb
  | succ k =>
    simp only [cellPainterD, cellRender]
    exact Transparency.renderTx_items_size _
      ({ buf_setBuf := fun _ _ => rfl, tx_setBuf := fun _ _ => rfl, buf_setTx := fun _ _ => rfl,
         tx_setTx := fun _ _ => rfl,
         paint_size := renderItemWith_size { cfg with page := pb } Tc w h stroke pf _,
         paint_tx := renderItemWith_tx { cfg with page := pb } Tc w h stroke pf _ } :
        (painterWith { cfg with page := pb } Tc w h
          (renderItemWith { cfg with page := pb } Tc w h stroke pf (cellPainterD cfg stroke pf k))).Lawful)
      _ _ _ _ _ (by simp [painterWith]; exact hb) rfl

/-- **The page loop** (task 13.4b): the items from index `i` on (at most `n` of them) through
the transparency driver, stopping at the first item whose predecessors left the render work
allowance spent (`rs.steps > rs.limit`). The remaining items are not even visited, so a stopped
page costs nothing more. -/
def loopTx (P : Transparency.Painter TState) (W H f : Nat) (items : Array DisplayItem) :
    Nat → Nat → TState → TState
  | 0, _, s => s
  | n + 1, i, s =>
    if s.rs.limit < s.rs.steps then s else
    match items[i]? with
    | none => s
    | some it => loopTx P W H f items n (i + 1) (Transparency.renderTx P W H f s it)

/-- Close the open layers of a stopped page (task 13.4b), innermost first (`groupEnd`; at most
`n` times): the image of an incomplete page is its page buffer with the groups so far composited,
not the buffer of an open group. -/
def closeLayers (P : Transparency.Painter TState) (W H : Nat) : Nat → TState → TState
  | 0, s => s
  | n + 1, s =>
    if (P.tx s).stack.isEmpty then s else
    closeLayers P W H n (Transparency.renderTx P W H 0 s .groupEnd)

/-- Render a display list (paths and glyph runs) onto a white `W × H` page through `m`, under
the render work allowance `cfg.renderAllowance W H` (task 13.4b): the final state; the page is
**incomplete** when `rs.steps > rs.limit` (`TState.exceeded`), its open layers then closed. -/
def renderItems (cfg : Fill.Config) (m : Aff) (W H : Nat) (pf : PageFonts) (items : DisplayList)
    (stroke : Clip.StrokeFn := Clip.defaultStroke) : TState :=
  let its := liftSh Transparency.maxMaskDepth items
  let P := painterG cfg m W H stroke pf
  let s := loopTx P W H Transparency.maxMaskDepth its its.size 0
    { rs := { buf := Clip.whiteBuf W H, limit := cfg.renderAllowance W H } }
  if s.rs.limit < s.rs.steps then closeLayers P W H s.tx.stack.length s else s

/-- The render work allowance of the state is spent (task 13.4b): the page is incomplete. -/
def TState.exceeded (s : TState) : Bool := decide (s.rs.limit < s.rs.steps)

/-- The loop keeps the driver's invariant (page-size buffer and saved backdrops). -/
theorem loopTx_inv (P : Transparency.Painter TState) (hP : P.Lawful) (W H f : Nat)
    (items : Array DisplayItem) : ∀ (n i : Nat) (s : TState),
    Transparency.Inv P W H s → Transparency.Inv P W H (loopTx P W H f items n i s) := by
  intro n
  induction n with
  | zero => intro i s h; exact h
  | succ n ih =>
    intro i s h
    simp only [loopTx]
    split
    · exact h
    · split
      · exact h
      · exact ih _ _ (Transparency.renderTx_inv P hP W H f s _ h)

/-- Closing layers keeps the driver's invariant. -/
theorem closeLayers_inv (P : Transparency.Painter TState) (hP : P.Lawful) (W H : Nat) :
    ∀ (n : Nat) (s : TState), Transparency.Inv P W H s → Transparency.Inv P W H (closeLayers P W H n s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    simp only [closeLayers]
    split
    · exact h
    · exact ih _ (Transparency.renderTx_inv P hP W H 0 s _ h)

/-- A rendered page: the image (`4 · w · h` bytes) and whether the render work allowance was
spent (task 13.4b). `exceeded` pages are **incomplete**: the pixels painted before the
allowance ran out, with the open groups composited; nothing after that is drawn. -/
structure PageRender where
  /-- The pixels so far (all of them when `exceeded` is false). -/
  image : Clip.Image
  /-- The render work allowance was spent: the image is incomplete. -/
  exceeded : Bool

/-- **Render a page** (paths and text) at zoom `zoom` and user rotation `rot`, onto its
CropBox (as `Clip.renderPaths`, plus glyph runs), with the stop reason (task 13.4b). -/
def renderPageR (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation) (pf : PageFonts)
    (items : DisplayList) (cfg : Fill.Config := {}) (stroke : Clip.StrokeFn := Clip.defaultStroke) :
    PageRender :=
  let r := rotAdd page.rotate rot
  let bx := Box.ofRect page.cropBox
  let sz := Clip.pageSize cfg.maxPageSide zoom r bx
  let s := renderItems cfg (viewMatrix zoom r bx) sz.1 sz.2 pf items stroke
  ⟨⟨sz.1, sz.2, s.rs.buf⟩, s.exceeded⟩

/-- **Render a page** (paths and text): the image of `renderPageR`. **It is incomplete** when
the render work allowance was spent (`renderPageR … .exceeded`); `renderDocPage` and
`Api.renderPage` turn that into `limitExceeded .renderWork`. -/
def renderPage (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation) (pf : PageFonts)
    (items : DisplayList) (cfg : Fill.Config := {}) (stroke : Clip.StrokeFn := Clip.defaultStroke) :
    Clip.Image :=
  (renderPageR page zoom rot pf items cfg stroke).image

/-- **Buffer shape** of a rendered page, complete or not: `4 · w · h` bytes. -/
theorem renderPageR_size (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation) (pf : PageFonts)
    (items : DisplayList) (cfg : Fill.Config) (stroke : Clip.StrokeFn) :
    (renderPageR page zoom rot pf items cfg stroke).image.data.size =
      4 * (renderPageR page zoom rot pf items cfg stroke).image.w *
        (renderPageR page zoom rot pf items cfg stroke).image.h := by
  simp only [renderPageR, renderItems]
  have hP := painterG_lawful cfg (viewMatrix zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox))
    (Clip.pageSize cfg.maxPageSide zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)).1
    (Clip.pageSize cfg.maxPageSide zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)).2 stroke pf
  generalize (Clip.pageSize cfg.maxPageSide zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)) = sz at hP ⊢
  generalize (viewMatrix zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)) = m at hP ⊢
  have h0 : Transparency.Inv (painterG cfg m sz.1 sz.2 stroke pf) sz.1 sz.2
      ({ rs := { buf := Clip.whiteBuf sz.1 sz.2, limit := cfg.renderAllowance sz.1 sz.2 } } : TState) :=
    ⟨by simp only [painterG, painterWith]; exact Clip.whiteBuf_size _ _,
      by intro l hl; exact absurd hl (by simp [painterG, painterWith])⟩
  have h1 := loopTx_inv _ hP sz.1 sz.2 Transparency.maxMaskDepth (liftSh Transparency.maxMaskDepth items)
    (liftSh Transparency.maxMaskDepth items).size 0 _ h0
  generalize loopTx _ _ _ _ _ _ _ _ = s at h1 ⊢
  split
  · exact (closeLayers_inv _ hP _ _ _ _ h1).1
  · exact h1.1

/-- **Buffer shape** of `renderItems` (any size, any items; task 16.9's windows): the buffer
keeps `4 · W · H` bytes, also when the render work allowance stops it. -/
theorem renderItems_size (cfg : Fill.Config) (m : Aff) (W H : Nat) (pf : PageFonts)
    (items : DisplayList) (stroke : Clip.StrokeFn) :
    (renderItems cfg m W H pf items stroke).rs.buf.size = 4 * W * H := by
  simp only [renderItems]
  have hP := painterG_lawful cfg m W H stroke pf
  have h0 : Transparency.Inv (painterG cfg m W H stroke pf) W H
      ({ rs := { buf := Clip.whiteBuf W H, limit := cfg.renderAllowance W H } } : TState) :=
    ⟨by simp only [painterG, painterWith]; exact Clip.whiteBuf_size _ _,
      by intro l hl; exact absurd hl (by simp [painterG, painterWith])⟩
  have h1 := loopTx_inv _ hP W H Transparency.maxMaskDepth (liftSh Transparency.maxMaskDepth items)
    (liftSh Transparency.maxMaskDepth items).size 0 _ h0
  generalize loopTx _ _ _ _ _ _ _ _ = s at h1 ⊢
  split
  · exact (closeLayers_inv _ hP _ _ _ _ h1).1
  · exact h1.1

/-- **Buffer shape** of a rendered page: `4 · w · h` bytes. -/
theorem renderPage_size (page : Doc.Page) (zoom : Rat) (rot : Doc.Rotation) (pf : PageFonts)
    (items : DisplayList) (cfg : Fill.Config) (stroke : Clip.StrokeFn) :
    (renderPage page zoom rot pf items cfg stroke).data.size =
      4 * (renderPage page zoom rot pf items cfg stroke).w *
        (renderPage page zoom rot pf items cfg stroke).h :=
  renderPageR_size ..

/-- The 256 one-byte advances of a font, tabulated (`tabulateWidths`). -/
def widthTable (fi : FontInfo) : Array Fixed :=
  Array.ofFn (n := 256) fun i => fi.width [i.val.toUInt8]

/-- A font's advances through a precomputed table of its one-byte codes (same values: the
table entry of byte `b` is `fi.width [b]`). -/
def tabulatedFont (fi : FontInfo) (tbl : Array Fixed) : FontInfo :=
  { fi with width := fun c => match c with
    | [b] => tbl.getD b.toNat Fixed.zero
    | _ => fi.width c }

/-- The page's fonts with the advances of one-byte fonts tabulated once per page (task 7.9):
the glyph layout asks for an advance per glyph, and a font's `width` may be expensive per call
(a simple TrueType font whose `/Widths` leave codes unknown rebuilds its 256-code table on
every call, ~1 ms). Same advances. -/
def tabulateWidths (t : FontTable) : FontTable :=
  Text.KeyTable.ofList <| t.entries.map fun e => match e.2.split with
    | .one => (e.1, tabulatedFont e.2 (widthTable e.2))
    | _ => e

/-- The stroke geometries of a page's stroke items (task 7.9, `Stroke.GeoTable`; items nested in
soft masks too) for the view `view`. -/
def pageGeoTable (cfg : Fill.Config) (view : Aff) (items : DisplayList) : Stroke.GeoTable :=
  DisplayList.foldDeep (fun (t : Stroke.GeoTable) it => match it with
      | .strokePath _ s _ => t.add s
      | _ => t) Transparency.maxMaskDepth { view, cfg } items

/-- **Render a page of an opened document**, keeping the pixels of a page whose render work
allowance was spent (task 13.4b: `PageRender.exceeded`): decode its content, build the display
list with the fonts' advances (`Text.extractDocPage`), load the glyph programs, render. Total;
charges `budget` for every decoded stream. Content hidden by optional content (task 9.r11a; marked
content, XObjects and annotations with `/OC`) is not painted: under `oc` when given (a layers
panel's state), else under the document's default configuration (`Text.docOCState`). This
is `renderDocPagePartial` on the document as given (the object-stream window it holds). -/
@[noinline] def renderDocPagePartialW (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config := Fill.Config.ofLimits limits)
    (subst : Subst.SubstFonts := {}) (oc : Option Doc.OptionalContent.State := none) :
    (Except Error PageRender) × Filter.Budget :=
  -- Optional content (task 9.r11a): the given visibility state, else the document's default
  -- configuration; the same state for the page content, the annotations, the tiling cells and
  -- the Type 3 glyphs.
  let (ocs, budget) := Text.ocStateFor limits doc budget oc
  match Text.extractDocPage limits doc page budget {} (some ocs) with
  | (.error e, b) => (.error e, b)
  | (.ok pt, b) =>
    -- Annotation appearance streams (task 8.3), drawn after the page content in MuPDF order.
    -- They share the page's op/form budget (task 8.3b, `Annot.Budget.after`).
    let (ap, b) := Annot.docAnnots limits doc page pt.fonts (Annot.Budget.after limits pt) b
      (some ocs)
    let items := pt.items ++ ap.items
    let (srcs, b) := loadSources limits (Text.docSource limits doc) b (page.resources.getD []) 0 subst
    let (srcs, b) := ap.roots.foldl (fun (acc : SourceTable × Filter.Budget) r =>
      let (t, b) := loadSources limits (Text.docSource limits doc) acc.2 r.2 r.1 subst; (acc.1 ++ t, b)) (srcs, b)
    -- Tiling patterns (tasks 7.3h1, 7.3h2): the cells of the patterns that fills, strokes and
    -- glyph runs name (page and annotation items, inside soft masks too, nested patterns for
    -- `Tiling.maxTileDepth + 1` levels) are run under what the page content and the
    -- annotations left of the page's op/form budget (task 8.3b shared budget). Before a cell
    -- runs, the fonts of the pattern's resources are added (owner = the pattern's object
    -- number, as the runner keys direct fonts), so its text has real advances and outlines.
    let (tls, ft, b, _) := Tiling.loadTilingsWith
      (fun (ft : FontTable × SourceTable) => Text.textEnv limits (Text.docSource limits doc) ft.1 ocs)
      (fun ft b num res =>
        let (fonts, b) := Annot.loadAnnotFonts limits (Text.docSource limits doc) b ft.1 [(num, res)]
        let (t, b) := loadSources limits (Text.docSource limits doc) b res num subst
        ((fonts, ft.2 ++ t), b))
      (ap.fonts, srcs) b ()
      { ops := limits.maxOpsPerPage - pt.ops - ap.ops, forms := limits.maxFormsPerPage - pt.forms - ap.forms }
      (page.resources.getD []) items
    -- Type 3 fonts (task 7.3j): the charprocs of every Type 3 font of the page, the
    -- annotations and the tiling cells run once into glyph space, under what the tiling
    -- cells left of the shared op/form budget.
    let (srcs, b, _, _) := loadType3 (Text.textEnv limits (Text.docSource limits doc) ft.1 ocs) b ()
      tls.budget (page.resources.getD []) ft.2
    -- Images and shadings of the page, of every loaded cell (task 7.3h2) and of every Type 3
    -- glyph (task 7.3j).
    let all := items ++ tls.cellItems ++ type3Items srcs
    -- Tasks 7.10, 8.6: images drawn smaller than their size are decoded at their drawn size
    -- (`Image.imageExtents`: page and annotation uses through the page → device matrix; JPEGs
    -- at MuPDF's reduced scale, every image box-filtered to its placement target).
    let view := viewMatrix zoom (rotAdd page.rotate rot) (Box.ofRect page.cropBox)
    let exts := Image.imageExtents limits.maxXObjectDepth view items
      (tls.cellItems ++ type3Items srcs)
    let imageSource := Text.docSource limits doc
    let (imgs, b) := Image.loadImages limits imageSource b (page.resources.getD []) all exts .document
    let (imgs, b) := imgs.loadInlineJPXFrom imageSource b (some view) items
    let (imgs, b) := imgs.loadInlineJPXFrom imageSource b none (tls.cellItems ++ type3Items srcs)
    let (shs, b) := Shading.loadShadings limits (Text.docSource limits doc) b (page.resources.getD []) all
    (.ok (renderPageR page zoom rot
      { fonts := tabulateWidths ft.1, sources := srcs, images := imgs, shadings := shs, tilings := tls
        fallback := hailMarySource subst } items cfg (Clip.tableStroke (pageGeoTable cfg view items))), b)

/-- **Render a page of an opened document**, keeping the pixels of a page whose render work
allowance was spent (`renderDocPagePartialW`), on the document with an object-stream call window
(`Doc.Doc.withWindow`, task 13.57: the caller's when it opened one), so that the text pass, the
annotations and every resource loader of the render share one window and an object-stream
container is decoded at most once per render. -/
def renderDocPagePartial (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config := Fill.Config.ofLimits limits)
    (subst : Subst.SubstFonts := {}) (oc : Option Doc.OptionalContent.State := none) :
    (Except Error PageRender) × Filter.Budget :=
  renderDocPagePartialW limits doc.withWindow page zoom rot budget cfg subst oc

/-- **Render a page of an opened document** (as `renderDocPagePartial`), complete or an error:
a page whose render work allowance was spent (task 13.4b) is `limitExceeded .renderWork`, the
pixels so far being left to `renderDocPagePartial`. A page that returns `ok` is complete. -/
def renderDocPage (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config := Fill.Config.ofLimits limits)
    (subst : Subst.SubstFonts := {}) (oc : Option Doc.OptionalContent.State := none) :
    (Except Error Clip.Image) × Filter.Budget :=
  match renderDocPagePartial limits doc page zoom rot budget cfg subst oc with
  | (.ok r, b) => if r.exceeded then (.error (.limitExceeded .renderWork), b) else (.ok r.image, b)
  | (.error e, b) => (.error e, b)

/-- **Buffer shape** of a page of an opened document, complete or incomplete: `4 · w · h` bytes. -/
theorem renderDocPagePartial_size (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config)
    (subst : Subst.SubstFonts) (oc : Option Doc.OptionalContent.State) (r : PageRender)
    (b : Filter.Budget)
    (h : renderDocPagePartial limits doc page zoom rot budget cfg subst oc = (.ok r, b)) :
    r.image.data.size = 4 * r.image.w * r.image.h := by
  unfold renderDocPagePartial at h
  rw [Doc.Doc.withWindow_eq] at h
  unfold renderDocPagePartialW at h
  generalize Text.ocStateFor limits doc budget oc = q at h
  obtain ⟨ocs, b0⟩ := q
  cases hx : Text.extractDocPage limits doc page b0 {} (some ocs) with
  | mk r0 b1 =>
    cases r0 with
    | error e => simp [hx] at h
    | ok pt =>
      simp only [hx, Prod.mk.injEq, Except.ok.injEq] at h
      rw [← h.1]
      exact renderPageR_size ..

/-- **A page that `renderDocPage` returns has `4 · w · h` bytes** (and is complete). -/
theorem renderDocPage_size (limits : Limits) (doc : Doc.Doc) (page : Doc.Page) (zoom : Rat)
    (rot : Doc.Rotation) (budget : Filter.Budget) (cfg : Fill.Config)
    (subst : Subst.SubstFonts) (oc : Option Doc.OptionalContent.State) (img : Clip.Image)
    (b : Filter.Budget)
    (h : renderDocPage limits doc page zoom rot budget cfg subst oc = (.ok img, b)) :
    img.data.size = 4 * img.w * img.h := by
  unfold renderDocPage at h
  cases hr : renderDocPagePartial limits doc page zoom rot budget cfg subst oc with
  | mk r b1 =>
    rw [hr] at h
    cases r with
    | error e => simp at h
    | ok r =>
      simp only at h
      split at h
      · simp at h
      · simp only [Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.1]
        exact renderDocPagePartial_size _ _ _ _ _ _ _ _ _ _ _ hr

/-! ## 6. Checks -/

private def pt (x y : Int) : Point := ⟨Fixed.ofInt x, Fixed.ofInt y⟩

-- A unit-square outline scaled ×10 into device pixels: exactly 100 px.
#guard
  match Outline.ofArray #[.moveTo (pt 0 0), .lineTo (pt 1 0), .lineTo (pt 1 1), .lineTo (pt 0 1),
    .close] with
  | some o => (fillDPath (outlineToD 1073741824 (Aff.scale 10 10) o) .nonzero ⟨0, 0, 20, 20⟩).total
      == 100 * 255
  | none => false
-- A quadratic (parabola) segment: the area under it is 2/3 of its box (within 1%).
#guard
  match Outline.ofArray #[.moveTo (pt 0 0), .quadTo (pt 1 2) (pt 2 0), .close] with
  | some o =>
    let t := (fillDPath (outlineToD 1073741824 (Aff.scale 10 10) o) .nonzero ⟨0, 0, 40, 40⟩).total
    -- area 2/3 · 20 · 10 = 133.3 px
    13333 * 255 * 99 ≤ t * 10000 && t * 10000 ≤ 13333 * 255 * 101
  | none => false
#guard (Cache.insert {} (.res 0 ⟨[]⟩, .gid 1) none).entries.length == 1
#guard TextRenderMode.fills .fillStrokeClip && !TextRenderMode.fills .stroke &&
  TextRenderMode.strokes .fillStroke && !TextRenderMode.strokes .invisible

private def shStyled (b : BlendMode) : DisplayItem :=
  .shading (Name.ofString "S") .page Matrix.identity
    { color := .gray Comp.zero, alpha := Comp.one, blend := b } []
#guard (liftSh 1 #[shStyled .multiply]).toList.map DisplayItem.kind ==
  ["groupBegin", "shading", "groupEnd"]
#guard (liftSh 1 #[shStyled .normal]).toList.map DisplayItem.kind == ["shading"]
#guard (match (liftSh 1 #[.softMask 0 { kind := .alpha } #[shStyled .screen]]).toList with
  | [.softMask _ _ inner] => inner.size == 3
  | _ => false)
end SafePdf.Core.Raster.Glyph
