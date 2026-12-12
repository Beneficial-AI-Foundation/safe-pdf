import SafePdf.Core.Write.Incremental
import SafePdf.Core.Annot

/-!
# Annotation dictionaries for user marks (Plan.md §4 S8/C7, §6 Phase 9 "Persistence — annotations inside the PDF"; task 9.5b)

Turns the reader's marks (highlights and notes, task 9.4) into standard PDF annotation
dictionaries (ISO 32000-2 §12.5) with generated appearance streams, ready for the
incremental-update writer `Core.Write.Incremental.writeAnnots` (task 9.5a). Pure and total;
Core does not import the shell, so the shell converts its `Shell.App.Marks.Mark`s into the
small record `Mark` below (task 9.5c). Core has no clock: the caller supplies the date.

## The mark record (`Mark`)

Page index, kind (`highlight` | `note`), quads in PDF page space (`Quad`: upper-left,
upper-right, lower-left, lower-right), a rectangle (a note's icon box; a highlight's
fallback), an RGB colour in `[0, 1]`, an opacity, the comment text, the stable id (`/NM` is
`safepdf-mark-ID`, `nmOf`, the prefix of `Shell.App.Marks.nmPrefix`), the PDF date string
(`D:YYYYMMDDHHmmSSOHH'mm`) and an optional author.

## What is written (rules A1–A9)

* A1. **Highlight** (§12.5.6.10): `/Type /Annot /Subtype /Highlight /Rect /NM`, then
  `/QuadPoints` (per quad `x1 y1 x2 y2 x3 y3 x4 y4` = upper-left, upper-right, lower-left,
  lower-right: the order Acrobat and pdf.js write and read, and `Core.Annot.quadsOf`
  reads), `/C [r g b]`, `/CA` only when the opacity is below 1, `/F 4` (Print), `/Border
  [0 0 0]` (as pdf.js), `/M` and `/CreationDate` (the caller's date), `/T` when an author is
  given, `/Contents` when the comment is not empty, `/Popup` (see A3), `/P` (the page) and
  `/AP << /N … >>`. `/Rect` is the union of the quads, rounded outwards (A7), so it
  contains every rounded quad point.
* A2. **Note** (§12.5.6.4, `/Subtype /Text`): `/Rect` = the icon box, `/Contents` (always,
  possibly empty), `/Name /Comment`, `/C`, `/F 4`, `/M`, `/CreationDate`, `/T`, `/Open
  false`, `/P`, `/AP`. **Anchor**: a note attached to a text selection keeps its quads in
  `/QuadPoints`. That key is not defined for `/Text` (Table 172); readers ignore it (§7.3.7:
  unknown keys are ignored), task 9.5c reads it back to restore the anchor.
* A3. **"Highlight with comment"** follows what pdf.js writes (`src/core/annotation.js`,
  `MarkupAnnotation.createNewAnnotation` and `PopupAnnotation.createNewDict`, fetched
  2026-11-20): a highlight whose comment is not empty carries `/Contents` and `/Popup R`, and
  a second annotation `/Type /Annot /Subtype /Popup /Open false /Rect … /Parent R` (the
  highlight) follows it in `/Annots`; pdf.js uses neither a separate `/Text` nor `/IRT` for
  it. Our popup also gets `/NM safepdf-mark-ID-popup` (so every dictionary we write has an
  `/NM`; `Shell.App.Marks.idOfNm` returns `none` for it) and `/F 4`. `/Popup` annotations
  have no appearance and are never drawn (`Core.Annot.collect`, MuPDF).
* A4. **Highlight appearance** (as pdf.js `HighlightAnnotation.createNewAppearanceStream`):
  a form XObject `/Type /XObject /Subtype /Form /FormType 1 /BBox` = `/Rect`, `/Matrix` the
  identity (so the §12.5.5 matrix A is the identity), `/Resources << /ExtGState << /R0
  << /Type /ExtGState /BM /Multiply >> >> >>` (plus `/CA`, `/ca` when the opacity is below
  1); content `r g b rg /R0 gs`, then per quad `ul m ur l lr l ll l h`, then `f`.
  Multiply keeps black text black and tints the white paper.
* A5. **Note appearance** (task 16.1(b)): a rounded sticky note — a rounded square with its
  upper-right corner folded, filled with the colour, outlined in `#3b3b44`, the fold in a
  darker shade, two dark text lines (`noteIcon`, from the one geometry `noteGlyph` that the
  shells draw too) — in `/BBox [0 0 14 14]` (`noteSide`) with the identity `/Matrix`;
  §12.5.5 maps that box onto `/Rect`. (Before Phase 16: a speech bubble in a 20 × 20 box.)
* A6. **Text strings** (§7.9.2.2; `textBytes`): bytes of the string when every character is
  printable ASCII, TAB, LF or CR (the same bytes in PDFDocEncoding), else `FE FF` and
  UTF-16BE (`utf16be`, surrogate pairs above U+FFFF), as pdf.js `stringToAsciiOrUTF16BE`.
  `utf16_utf16be` proves that `Font.CMap.utf16` (the text-string decoder of
  `Core.Annot.textOf`) reads the UTF-16 form back exactly.
* A7. **Numbers** are written as decimals: coordinates rounded to 1/1000 (`/Rect` floor for
  the lower-left, ceiling for the upper-right corner), colours and opacities clamped to
  `[0, 1]` and rounded to 1/10000; always canonical (`decRound_canonical`).
* A8. **Object numbers** (`build`): marks are grouped by page in order of first occurrence;
  the annotations of all pages are numbered from `Incremental.firstNew doc` (the document's
  `/Size`, raised above every object number the file defines or refers to; task 13.44) in
  that order (a highlight with comment takes two: highlight, popup), exactly as
  `writeAnnots` numbers them (rule W3); the appearance streams follow in the same mark order (rule W9). `/P` is
  the page's own object reference from `Doc.pages`.
* A9. **Validation**: a page index out of range is `Error.malformed`; a highlight without
  quads is `Error.malformed`. The writer then checks every dictionary (canonical, references
  in range) and re-parses the result strictly (rules W2, W8).
* A10. **Edits of marks already in the file** (task 9.5g; `buildEdits`, `writeEdits`, writer
  rule W11). An `EditSet` holds new marks (`adds`, written as by A8), **superseded** marks
  (`SupMark`: the new mark record, the object `(num, gen)` of its annotation in the file, and
  its existing `/Popup` object if any) and **removed** annotations (`removes`: page index and
  object). A superseded mark's dictionary is built as for a new one (same `/NM`, so the
  shell finds it again) under its own number and generation, `/M` = the caller's date,
  `/CreationDate` = `Mark.created` (the original's, when the caller passes it), and a fresh
  appearance stream (a new auxiliary object, numbered after those of the added marks, in
  `sups` order; the old stream stays in the earlier revision). Its popup (A3): a highlight
  that keeps a comment and has a popup object supersedes that popup too (new `/NM`, `/M`); one
  that gains a comment gets a **new** popup object, appended to its page's `/Annots` after the
  page's added marks; one that loses its comment drops `/Contents` and `/Popup` and its popup
  reference is **removed** from the page's `/Annots`. Deleting a highlight with a comment is
  the caller's `removes` entries for both the highlight and its popup (`SupMark` /
  `removeMark`). Pages are touched (rewritten, W4) only when something is added to or removed
  from their `/Annots`; pure supersessions leave the page dictionary alone.
* A11. **Comment ids** (task 9.5g): the shell keeps a highlight's comment as a separate note
  mark with its own id. When `Mark.commentId` is set, the popup's `/NM` is
  `safepdf-mark-ID-popup-CID` (still not a mark name for `Shell.App.Marks.idOfNm`), so the
  comment note gets its id back on reopen; without it, `safepdf-mark-ID-popup` as before.
* A12. **Free text** (task 9.9, §12.5.6.6, as pdf.js `FreeTextAnnotation.createNewDict`):
  `/Subtype /FreeText`, `/Rect` = the text box (`freeTextBox`: upper-left corner at
  `Mark.rect`'s `(x0, y1)`, `ftPad` around the lines, line height `lineFactor` × size — pdf.js
  `LINE_FACTOR` 1.35 —, width the longest line in Helvetica's AFM widths), then `/Contents`
  (rule A6: ASCII, else UTF-16BE), `/DA (/Helv SIZE Tf R G B rg)`, `/F 4`, `/Border [0 0 0]`,
  `/M`, `/CreationDate`, `/T` (author), `/P`, `/AP`. No `/C` (pdf.js writes none; the colour
  is the text colour in `/DA`).
* A13. **Free-text appearance**: a form with `/Resources << /Font << /Helv << /Type /Font
  /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >> >> >>` (a standard-14
  font, nothing embedded), clipped to the box, one `Tj` per line from the first baseline
  `ftPad + size` below the top. **Characters outside WinAnsi** (Windows-1252,
  `Core.Annot.win1252`) are drawn as `·` (0xB7, MuPDF's replacement `Annot.code1252`), so the
  appearance shows a visible gap where Helvetica has no glyph; the exact text is always in
  `/Contents` (UTF-16BE when needed), which is what readers extract, edit and what we read
  back. pdf.js in that case writes no appearance at all and relies on the reader's own fonts;
  we keep an appearance so viewers that do not synthesise FreeText still draw the text.
* A14. **Ink** (§12.5.6.13, as pdf.js `InkAnnotation.createNewDict`): `/Subtype /Ink`,
  `/Rect` = the strokes' bounding box grown by the line width (`inkBox`), then `/InkList`
  (one array `x1 y1 x2 y2 …` per stroke, in stroke order: `inkListObj`, theorems
  `inkListObj_length`, `strokeNums_length`), `/BS << /W w >>`, `/C`, `/CA` below opacity 1,
  `/F 4`, `/M`, `/CreationDate`, `/T`, `/P`, `/AP`. A mark has at least one stroke and every
  stroke at least one point (A9: else `Error.malformed`).
* A15. **Ink appearance** (as pdf.js `InkAnnotation.createNewAppearanceStream`): `w w 1 J 1 j`
  (round caps and joins), `r g b RG`, `/R0 gs` with `/CA`/`/ca` below opacity 1, each stroke
  `m` then `l` per further point (a one-point stroke repeats its point: a round dot), `S`.
* A16. **The readers' cap** (task 13.42, fuzz finding F5): every reader of this code base
  (`Api.pageAnnotations`, the renderer's annotation pass, `Shell.App.Save.readMarks`) looks at
  the first `Annot.maxAnnots` (4,096) elements of a page's `/Annots` only. `writeMarks` and
  `writeEdits` refuse (`Error.limitExceeded .objects`) an update that would leave a page that
  gains annotations with more elements than that (`capProblem`: the page's original list
  without the removed references, plus the added dictionaries — popups included); a page that
  only loses annotations is never refused. So writer and readers share one cap:
  `Spec.WriteCap.writeMarks_cap` / `writeEdits_cap` prove that after a successful write every
  new annotation reference lies within the first `Annot.maxAnnots` elements of its page's
  list as the strict parser reads it back. The shells check the same arithmetic (`fitsCap`) at
  add time, so the user learns it when adding a mark, not at Save.
-/

namespace SafePdf.Core.Write.Annots

open SafePdf SafePdf.Core
open SafePdf.Core.Write.Incremental (Marks AuxStream)

/-! ## Names -/

/-- A name from a string. -/
def nm (s : String) : Name := Name.ofString s

/-- `/Type` (spelled as bytes so that key inequalities are decidable by `decide`). -/
def kType : Name := ⟨[84, 121, 112, 101]⟩
/-- `/Subtype`. -/
def kSubtype : Name := ⟨[83, 117, 98, 116, 121, 112, 101]⟩
/-- `/Rect`. -/
def kRect : Name := ⟨[82, 101, 99, 116]⟩
/-- `/NM`. -/
def kNM : Name := ⟨[78, 77]⟩

#guard kType == nm "Type" && kSubtype == nm "Subtype" && kRect == nm "Rect" && kNM == nm "NM"
/-- `/QuadPoints`. -/
def kQuadPoints : Name := nm "QuadPoints"
/-- `/C`. -/
def kC : Name := nm "C"
/-- `/Contents` (as bytes, so key inequalities are decidable). -/
def kContents : Name := ⟨[67, 111, 110, 116, 101, 110, 116, 115]⟩
/-- `/InkList` (as bytes). -/
def kInkList : Name := ⟨[73, 110, 107, 76, 105, 115, 116]⟩
/-- `/DA` (as bytes). -/
def kDA : Name := ⟨[68, 65]⟩

#guard kContents == nm "Contents" && kInkList == nm "InkList" && kDA == nm "DA"
/-- `/AP`. -/
def kAP : Name := nm "AP"
/-- `/Annot`. -/
def vAnnot : Name := nm "Annot"

/-! ## Text strings (rule A6) -/

/-- The UTF-16BE code units of a character, as bytes (a surrogate pair above U+FFFF). -/
def unit16 (c : Char) : List UInt8 :=
  let u := c.toNat
  if u < 65536 then [UInt8.ofNat (u / 256), UInt8.ofNat (u % 256)]
  else
    let v := u - 65536
    let hi := 55296 + v / 1024
    let lo := 56320 + v % 1024
    [UInt8.ofNat (hi / 256), UInt8.ofNat (hi % 256), UInt8.ofNat (lo / 256),
      UInt8.ofNat (lo % 256)]

/-- UTF-16BE of a list of characters (no byte-order mark). -/
def utf16be : List Char → List UInt8
  | [] => []
  | c :: cs => unit16 c ++ utf16be cs

/-- Whether a character is written as itself (printable ASCII, TAB, LF, CR). -/
def plainChar (c : Char) : Bool :=
  (32 ≤ c.toNat && c.toNat ≤ 126) || c.toNat == 9 || c.toNat == 10 || c.toNat == 13

/-- **A text string** (rule A6): ASCII bytes, or `FE FF` and UTF-16BE. -/
def textBytes (s : String) : List UInt8 :=
  if s.toList.all plainChar then s.toList.map fun c => UInt8.ofNat c.toNat
  else [0xFE, 0xFF] ++ utf16be s.toList

/-- A character's code is a Unicode scalar value. -/
theorem char_valid (c : Char) : c.toNat < 55296 ∨ (57343 < c.toNat ∧ c.toNat < 1114112) := by
  have h := c.valid
  unfold UInt32.isValidChar at h
  exact h

/-- `UInt8.ofNat` keeps the low byte. -/
theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

/-- Selecting the true branch of an `if`. -/
theorem ite_pos' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

/-- Two bytes of a 16-bit value put back together. -/
theorem split16 {w : Nat} (h : w < 65536) : w / 256 % 256 * 256 + w % 256 % 256 = w := by
  omega

/-- The decoder reads one encoded character back. -/
theorem utf16_unit16 (c : Char) (rest : List UInt8) :
    Font.CMap.utf16 (unit16 c ++ rest) = c :: Font.CMap.utf16 rest := by
  have hv := char_valid c
  unfold unit16
  dsimp only
  split
  · rename_i hlt
    rw [Font.CMap.utf16.eq_def]
    simp only [List.cons_append, List.nil_append, uint8_ofNat_toNat]
    rw [split16 hlt]
    have h1 : ¬ (55296 ≤ c.toNat ∧ c.toNat ≤ 56319) := by omega
    have h2 : ¬ (56320 ≤ c.toNat ∧ c.toNat ≤ 57343) := by omega
    simp only [h1, h2, ↓reduceIte, Char.ofNat_toNat]
  · rename_i hge
    rw [Font.CMap.utf16.eq_def]
    simp only [List.cons_append, List.nil_append, uint8_ofNat_toNat]
    have e1 : (55296 + (c.toNat - 65536) / 1024) / 256 % 256 * 256 +
        (55296 + (c.toNat - 65536) / 1024) % 256 % 256 = 55296 + (c.toNat - 65536) / 1024 :=
      split16 (by omega)
    have e2 : (56320 + (c.toNat - 65536) % 1024) / 256 % 256 * 256 +
        (56320 + (c.toNat - 65536) % 1024) % 256 % 256 = 56320 + (c.toNat - 65536) % 1024 :=
      split16 (Nat.add_lt_of_lt_sub' (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)))
    have h1 : 55296 ≤ 55296 + (c.toNat - 65536) / 1024 ∧
        55296 + (c.toNat - 65536) / 1024 ≤ 56319 := by omega
    have h2 : 56320 ≤ 56320 + (c.toNat - 65536) % 1024 ∧
        56320 + (c.toNat - 65536) % 1024 ≤ 57343 := by omega
    have e3 : 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
        (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat := by omega
    rw [e1, e2, ite_pos' h1, ite_pos' h2, e3, Char.ofNat_toNat]

/-- **UTF-16 round trip**: the text-string decoder reads `utf16be` back exactly. -/
theorem utf16_utf16be (cs : List Char) : Font.CMap.utf16 (utf16be cs) = cs := by
  induction cs with
  | nil => simp [utf16be, Font.CMap.utf16]
  | cons c cs ih => rw [utf16be, utf16_unit16, ih]

/-- **Text-string round trip, UTF-16 form**: a string with a character outside the plain
ASCII set is written as `FE FF` + UTF-16BE, and `Core.Annot.textOf` (MuPDF's
`pdf_to_text_string`) reads it back exactly. -/
theorem textOf_textBytes_utf16 (s : String) (h : s.toList.all plainChar = false) :
    Annot.textOf (textBytes s) = s.toList := by
  simp only [textBytes, h, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  simp only [Annot.textOf, utf16_utf16be]

/-! ## Numbers (rule A7) -/

/-- `q` rounded half up to `places` decimals, canonical. -/
def decRound (places : Nat) (q : Rat) : Decimal :=
  Decimal.normalize ⟨(q * (10 ^ places : Nat) + 1 / 2).floor, places⟩

/-- `q` rounded down to `places` decimals. -/
def decFloor (places : Nat) (q : Rat) : Decimal :=
  Decimal.normalize ⟨(q * (10 ^ places : Nat)).floor, places⟩

/-- `q` rounded up to `places` decimals. -/
def decCeil (places : Nat) (q : Rat) : Decimal :=
  Decimal.normalize ⟨(q * (10 ^ places : Nat)).ceil, places⟩

/-- Every number we write is canonical (the printer's round-trip hypothesis). -/
theorem decRound_canonical (p : Nat) (q : Rat) : (decRound p q).IsCanonical :=
  Decimal.normalize_isCanonical _

/-- A coordinate (1/1000). -/
def coord (q : Rat) : PdfObject := .real (decRound 3 q)

/-- A value clamped into `[0, 1]`. -/
def unitClamp (q : Rat) : Rat := max 0 (min 1 q)

/-- A colour component or opacity (1/10000, clamped to `[0, 1]`). -/
def unitNum (q : Rat) : PdfObject := .real (decRound 4 (unitClamp q))

/-! ## The mark record -/

/-- A quadrilateral in page space: upper-left, upper-right, lower-left, lower-right. -/
structure Quad where
  /-- Upper-left corner. -/
  ul : Rat × Rat
  /-- Upper-right corner. -/
  ur : Rat × Rat
  /-- Lower-left corner. -/
  ll : Rat × Rat
  /-- Lower-right corner. -/
  lr : Rat × Rat
  deriving Repr, Inhabited, DecidableEq

/-- The quad of an axis-aligned box `[x0, x1] × [y0, y1]`. -/
def Quad.ofBox (x0 y0 x1 y1 : Rat) : Quad := ⟨(x0, y1), (x1, y1), (x0, y0), (x1, y0)⟩

/-- The eight `/QuadPoints` numbers of a quad, in the A1 order. -/
def Quad.points (q : Quad) : List Rat :=
  [q.ul.1, q.ul.2, q.ur.1, q.ur.2, q.ll.1, q.ll.2, q.lr.1, q.lr.2]

/-- A quad as `Core.Annot` reads it. -/
def Quad.toAnnot (q : Quad) : Annot.Quad := (q.ul, q.ur, q.ll, q.lr)

/-- A rectangle in page space. -/
structure Rect where
  /-- Left. -/
  x0 : Rat
  /-- Bottom. -/
  y0 : Rat
  /-- Right. -/
  x1 : Rat
  /-- Top. -/
  y1 : Rat
  deriving Repr, Inhabited, DecidableEq

/-- The kind of a mark. -/
inductive Kind where
  /-- A highlight over the quads. -/
  | highlight
  /-- A note (`/Text` icon at `Mark.rect`), anchored to the quads when there are any. -/
  | note
  /-- Free text (`/FreeText`, rule A12): `Mark.contents` in Helvetica at `Mark.fontSize`,
  upper-left corner at `Mark.rect`'s `(x0, y1)`. -/
  | freeText
  /-- Ink (`/Ink`, rule A14): the strokes `Mark.strokes`, `Mark.lineWidth` wide. -/
  | ink
  deriving Repr, Inhabited, DecidableEq

/-- **A user mark** as Core sees it (the shell converts its marks into these, task 9.5c). -/
structure Mark where
  /-- Page index (0-based). -/
  page : Nat
  /-- Highlight or note. -/
  kind : Kind
  /-- Quads in page space (a highlight's area; a note's anchor, possibly none). -/
  quads : List Quad
  /-- A note's icon box (page space); a highlight's `/Rect` when it has no quads. -/
  rect : Rect
  /-- Colour, components in `[0, 1]`. -/
  color : Rat × Rat × Rat
  /-- Opacity in `[0, 1]` (`/CA` written only below 1). -/
  opacity : Rat := 1
  /-- Comment text (a note's text; a highlight's comment, empty for none). -/
  contents : String := ""
  /-- Stable id (`/NM` = `safepdf-mark-ID`). -/
  id : Nat
  /-- PDF date string (`D:YYYYMMDDHHmmSSOHH'mm`), supplied by the caller. -/
  date : String
  /-- Author (`/T`), empty for none. -/
  author : String := ""
  /-- The `/CreationDate` to keep (rule A10, a superseded mark), empty for `date`. -/
  created : String := ""
  /-- The id of the comment note this highlight's popup stands for (rule A11). -/
  commentId : Option Nat := none
  /-- The popup's `/Rect` (rule A3): `none` for the highlight's own rect; a highlight whose
  comment icon the reader moved (task 16.2) gives the icon's box, where readers then open the
  popup and where the shell reads the icon's place back. -/
  popupRect : Option Rect := none
  /-- Font size of a free-text mark (rule A12). -/
  fontSize : Rat := 10
  /-- The strokes of an ink mark (rule A14): points in page space, in drawing order. -/
  strokes : List (List (Rat × Rat)) := []
  /-- Line width of an ink mark (`/BS /W`). -/
  lineWidth : Rat := 1
  deriving Repr, Inhabited

/-- Prefix of our `/NM` names (equal to `Shell.App.Marks.nmPrefix`). -/
def nmPrefix : String := "safepdf-mark-"

/-- The `/NM` of mark id `id`. -/
def nmOf (id : Nat) : String := nmPrefix ++ toString id

/-- Whether the mark gets a `/Popup` (rule A3: a highlight with a comment). -/
def Mark.hasPopup (m : Mark) : Bool := m.kind == .highlight && !m.contents.isEmpty

/-- How many annotation dictionaries the mark yields (1, or 2 with a popup). -/
def Mark.slots (m : Mark) : Nat := if m.hasPopup then 2 else 1

/-- The union of the quads' corners (`none` without quads). -/
def quadsBox : List Quad → Option Rect
  | [] => none
  | q :: qs =>
    let r := quadsBox qs
    let xs := [q.ul.1, q.ur.1, q.ll.1, q.lr.1]
    let ys := [q.ul.2, q.ur.2, q.ll.2, q.lr.2]
    let x0 := xs.foldl min q.ul.1
    let x1 := xs.foldl max q.ul.1
    let y0 := ys.foldl min q.ul.2
    let y1 := ys.foldl max q.ul.2
    match r with
    | none => some ⟨x0, y0, x1, y1⟩
    | some b => some ⟨min x0 b.x0, min y0 b.y0, max x1 b.x1, max y1 b.y1⟩

/-! ## Free-text layout and ink boxes (rules A12, A14) -/

/-- Line height per unit of font size (pdf.js `LINE_FACTOR`). -/
def lineFactor : Rat := 135 / 100

/-- Padding between the free-text box and its text (pdf.js `--freetext-padding`, 2 px at
100 %). -/
def ftPad : Rat := 2

/-- The character drawn for `c` (rule A13): itself in Windows-1252, else `·`. -/
def drawnChar (c : Char) : Char := if (Annot.win1252 c).isSome then c else '·'

/-- Advance of `c` in Helvetica, in em (Adobe AFM widths, `Core.Font.Std14`). -/
def helvAdvance (c : Char) : Rat := Annot.charWidth .helvetica (drawnChar c)

/-- The lines of a free text (line feeds; carriage returns dropped). -/
def textLines (s : String) : List (List Char) :=
  (s.toList.filter (· != '\r')).splitOn '\n'

/-- Width of a line in em. -/
def lineEm (l : List Char) : Rat := (l.map helvAdvance).sum

/-- **The free-text box** (rule A12) with upper-left corner `(x, yTop)` for `text` at font
size `size`: the longest line (at least one em) and the lines' height, `ftPad` around. -/
def freeTextBox (x yTop size : Rat) (text : String) : Rect :=
  let ls := textLines text
  let w := max size (((ls.map lineEm).foldl max 0) * size)
  let h := (ls.length : Rat) * lineFactor * size
  ⟨x, yTop - h - 2 * ftPad, x + w + 2 * ftPad, yTop⟩

/-- The bounding box of the points of some strokes (`none` without points). -/
def pointsBox (ps : List (Rat × Rat)) : Option Rect :=
  ps.foldl (fun acc p => match acc with
    | none => some ⟨p.1, p.2, p.1, p.2⟩
    | some b => some ⟨min b.x0 p.1, min b.y0 p.2, max b.x1 p.1, max b.y1 p.2⟩) none

/-- **The ink box** (rule A14): the strokes' bounding box grown by the line width on every
side (round caps reach half of it). -/
def inkBox (strokes : List (List (Rat × Rat))) (w : Rat) : Option Rect :=
  (pointsBox strokes.flatten).map fun b => ⟨b.x0 - w, b.y0 - w, b.x1 + w, b.y1 + w⟩

/-- The annotation rectangle (rule A1: a highlight's quads; a note's `rect`; free text: its
box at `rect`'s upper-left corner, A12; ink: its strokes' box, A14). -/
def Mark.annotRect (m : Mark) : Rect :=
  match m.kind with
  | .highlight => (quadsBox m.quads).getD m.rect
  | .note => m.rect
  | .freeText => freeTextBox m.rect.x0 m.rect.y1 m.fontSize m.contents
  | .ink => (inkBox m.strokes m.lineWidth).getD m.rect

/-- `/Rect`, rounded outwards (rule A7). -/
def rectObj (r : Rect) : PdfObject :=
  .array [.real (decFloor 3 (min r.x0 r.x1)), .real (decFloor 3 (min r.y0 r.y1)),
    .real (decCeil 3 (max r.x0 r.x1)), .real (decCeil 3 (max r.y0 r.y1))]

/-- The `/QuadPoints` numbers of the quads. -/
def quadPoints (qs : List Quad) : List Rat := qs.flatMap Quad.points

/-- `/QuadPoints`: eight coordinates per quad. -/
def quadPointsObj (qs : List Quad) : PdfObject := .array ((quadPoints qs).map coord)

/-- `/C`. -/
def colorObj (c : Rat × Rat × Rat) : PdfObject :=
  .array [unitNum c.1, unitNum c.2.1, unitNum c.2.2]

/-- A string object of ASCII text. -/
def asciiStr (s : String) : PdfObject := .string s.toUTF8

/-- The bytes of a string (UTF-8; ASCII for the constants used here). -/
def ascii' (s : String) : List UInt8 := s.toUTF8.toList

/-! ## Annotation dictionaries (rules A1–A3) -/

/-- **Every annotation dictionary starts with** `/Type /Annot /Subtype s /Rect r /NM n`. -/
def mkAnnot (sub : String) (rect : PdfObject) (nmStr : String) (rest : Dict) : Dict :=
  (kType, .name vAnnot) :: (kSubtype, .name (nm sub)) :: (kRect, rect) ::
    (kNM, .string (textBytes nmStr).toByteArray) :: rest

/-- What every dictionary we emit looks like (the head of `mkAnnot`). -/
def IsAnnot (d : Dict) : Prop :=
  ∃ sub rect n rest, d = (kType, .name vAnnot) :: (kSubtype, .name sub) :: (kRect, rect) ::
    (kNM, .string n) :: rest

/-- `mkAnnot` gives an `IsAnnot`. -/
theorem mkAnnot_isAnnot (sub : String) (rect : PdfObject) (n : String) (rest : Dict) :
    IsAnnot (mkAnnot sub rect n rest) := ⟨_, _, _, _, rfl⟩

/-- An optional entry. -/
def opt (b : Bool) (k : String) (v : PdfObject) : Dict := if b then [(nm k, v)] else []

/-- The entries common to highlights and notes (`/C`, `/CA`, `/F`, dates, author). -/
def common (m : Mark) : Dict :=
  [(kC, colorObj m.color)] ++ opt (decide (m.opacity < 1)) "CA" (unitNum m.opacity) ++
    [(nm "F", .int 4)] ++
    [(nm "M", asciiStr m.date),
      (nm "CreationDate", asciiStr (if m.created.isEmpty then m.date else m.created))] ++
    opt (!m.author.isEmpty) "T" (.string (textBytes m.author).toByteArray)

/-- The highlight dictionary (rule A1) with popup reference `popup` (used when the mark has
a comment), appearance stream `ap`, page reference `page`. -/
def highlightDictP (m : Mark) (popup : PdfObject) (ap : Nat) (page : PdfObject) : Dict :=
  mkAnnot "Highlight" (rectObj m.annotRect) (nmOf m.id) <|
    [(kQuadPoints, quadPointsObj m.quads)] ++ common m ++
    [(nm "Border", .array [.int 0, .int 0, .int 0])] ++
    opt m.hasPopup "Contents" (.string (textBytes m.contents).toByteArray) ++
    opt m.hasPopup "Popup" popup ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])]

/-- The highlight dictionary (rule A1); `num` its own number, `ap` its appearance stream's,
`page` the page reference. -/
def highlightDict (m : Mark) (num ap : Nat) (page : PdfObject) : Dict :=
  highlightDictP m (.ref (num + 1) 0) ap page

/-- The popup's `/NM` (rules A3, A11). -/
def popupNm (m : Mark) : String :=
  nmOf m.id ++ "-popup" ++ match m.commentId with
    | some c => "-" ++ toString c
    | none => ""

/-- The popup of a highlight with comment (rule A3), with parent reference `parent`. -/
def popupDictP (m : Mark) (parent : PdfObject) (page : PdfObject) : Dict :=
  mkAnnot "Popup" (rectObj (m.popupRect.getD m.annotRect)) (popupNm m)
    [(nm "Parent", parent), (nm "Open", .bool false), (nm "F", .int 4),
      (nm "M", asciiStr m.date), (nm "P", page)]

/-- The popup of a highlight with comment (rule A3); `parent` the highlight's number. -/
def popupDict (m : Mark) (parent : Nat) (page : PdfObject) : Dict :=
  popupDictP m (.ref parent 0) page

/-- The note dictionary (rule A2). -/
def noteDict (m : Mark) (ap : Nat) (page : PdfObject) : Dict :=
  mkAnnot "Text" (rectObj m.annotRect) (nmOf m.id) <|
    [(kContents, .string (textBytes m.contents).toByteArray), (nm "Name", .name (nm "Comment"))] ++
    common m ++ [(nm "Open", .bool false)] ++
    opt (!m.quads.isEmpty) "QuadPoints" (quadPointsObj m.quads) ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])]

/-- The bytes of a colour's three components, separated by spaces. -/
def compBytes (c : Rat × Rat × Rat) : List UInt8 :=
  Print.printObj (unitNum c.1) ++ [32] ++ Print.printObj (unitNum c.2.1) ++ [32] ++
    Print.printObj (unitNum c.2.2)

/-- `/DA` of a free text (rule A12): `/Helv SIZE Tf R G B rg`. -/
def daBytes (m : Mark) : List UInt8 :=
  ascii' "/Helv " ++ Print.printObj (coord m.fontSize) ++ ascii' " Tf " ++ compBytes m.color ++
    ascii' " rg"

/-- The free-text dictionary (rule A12); `/Contents` comes first after the head. -/
def freeTextDict (m : Mark) (ap : Nat) (page : PdfObject) : Dict :=
  mkAnnot "FreeText" (rectObj m.annotRect) (nmOf m.id) <|
    [(kContents, .string (textBytes m.contents).toByteArray), (kDA, .string (daBytes m).toByteArray),
      (nm "F", .int 4), (nm "Border", .array [.int 0, .int 0, .int 0]),
      (nm "M", asciiStr m.date),
      (nm "CreationDate", asciiStr (if m.created.isEmpty then m.date else m.created))] ++
    opt (!m.author.isEmpty) "T" (.string (textBytes m.author).toByteArray) ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])]

/-- The numbers of one stroke: `x1 y1 x2 y2 …` (rule A14). -/
def strokeNums (s : List (Rat × Rat)) : List PdfObject := s.flatMap fun p => [coord p.1, coord p.2]

/-- `/InkList`: one array per stroke, in order (rule A14). -/
def inkListObj (strokes : List (List (Rat × Rat))) : List PdfObject :=
  strokes.map fun s => .array (strokeNums s)

/-- The ink dictionary (rule A14); `/InkList` comes first after the head. -/
def inkDict (m : Mark) (ap : Nat) (page : PdfObject) : Dict :=
  mkAnnot "Ink" (rectObj m.annotRect) (nmOf m.id) <|
    [(kInkList, .array (inkListObj m.strokes)),
      (nm "BS", .dict [(nm "W", coord m.lineWidth)])] ++ common m ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])]

/-- The annotation dictionaries of one mark (`num` its first number). -/
def annotDicts (m : Mark) (num ap : Nat) (page : PdfObject) : List Dict :=
  match m.kind with
  | .highlight =>
    if m.hasPopup then [highlightDict m num ap page, popupDict m num page]
    else [highlightDict m num ap page]
  | .note => [noteDict m ap page]
  | .freeText => [freeTextDict m ap page]
  | .ink => [inkDict m ap page]

/-- A mark yields `slots` dictionaries (the numbering of rule A8 relies on it). -/
theorem annotDicts_length (m : Mark) (num ap : Nat) (page : PdfObject) :
    (annotDicts m num ap page).length = m.slots := by
  unfold annotDicts Mark.slots Mark.hasPopup
  cases hk : m.kind <;> simp <;> split <;> rfl

/-- **Every annotation dictionary we emit starts with `/Type /Annot`, `/Subtype`, `/Rect`,
`/NM`.** -/
theorem annotDicts_isAnnot (m : Mark) (num ap : Nat) (page : PdfObject) :
    ∀ d ∈ annotDicts m num ap page, IsAnnot d := by
  intro d hd
  unfold annotDicts at hd
  split at hd
  · split at hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact mkAnnot_isAnnot _ _ _ _
      · exact mkAnnot_isAnnot _ _ _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact mkAnnot_isAnnot _ _ _ _
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact mkAnnot_isAnnot _ _ _ _

/-- Looking up a key in an `IsAnnot` dictionary's head. -/
theorem IsAnnot.lookup {d : Dict} (h : IsAnnot d) :
    (Dict.lookup d kType = some (.name vAnnot)) ∧
    (∃ s, Dict.lookup d kSubtype = some (.name s)) ∧
    (∃ r, Dict.lookup d kRect = some r) ∧
    (∃ n, Dict.lookup d kNM = some (.string n)) := by
  obtain ⟨sub, rect, n, rest, rfl⟩ := h
  have h1 : kType ≠ kSubtype := by decide
  have h2 : kType ≠ kRect := by decide
  have h3 : kSubtype ≠ kRect := by decide
  have h4 : kType ≠ kNM := by decide
  have h5 : kSubtype ≠ kNM := by decide
  have h6 : kRect ≠ kNM := by decide
  refine ⟨by simp [Dict.lookup], ⟨sub, ?_⟩, ⟨rect, ?_⟩, ⟨n, ?_⟩⟩ <;>
    simp [Dict.lookup, h1, h2, h3, h4, h5, h6]

/-! ## Appearance streams (rules A4, A5) -/

/-- ASCII bytes. -/
def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-- A content-stream operation: the operands (printed by `Print.printObj`), then the
operator, then LF. -/
def op (args : List PdfObject) (o : String) : List UInt8 :=
  args.flatMap (fun a => Print.printObj a ++ [32]) ++ ascii o ++ [10]

/-- The fill colour operation. -/
def fillColor (c : Rat × Rat × Rat) : List UInt8 :=
  op [unitNum c.1, unitNum c.2.1, unitNum c.2.2] "rg"

/-- A point's two coordinates. -/
def pt (p : Rat × Rat) : List PdfObject := [coord p.1, coord p.2]

/-- One quad as a closed path: ul → ur → lr → ll. -/
def quadPath (q : Quad) : List UInt8 :=
  op (pt q.ul) "m" ++ op (pt q.ur) "l" ++ op (pt q.lr) "l" ++ op (pt q.ll) "l" ++ op [] "h"

/-- The highlight content stream (rule A4). -/
def highlightContent (m : Mark) : List UInt8 :=
  fillColor m.color ++ op [.name (nm "R0")] "gs" ++ m.quads.flatMap quadPath ++ op [] "f"

/-- The identity matrix. -/
def identity : PdfObject := .array [.int 1, .int 0, .int 0, .int 1, .int 0, .int 0]

/-- A form XObject dictionary. -/
def formDict (bbox : PdfObject) (res : Dict) : Dict :=
  [(kType, .name (nm "XObject")), (kSubtype, .name (nm "Form")), (nm "FormType", .int 1),
    (nm "BBox", bbox), (nm "Matrix", identity), (nm "Resources", .dict res)]

/-- The highlight appearance stream (rule A4). -/
def highlightAp (m : Mark) : AuxStream :=
  let gs : Dict := [(kType, .name (nm "ExtGState")), (nm "BM", .name (nm "Multiply"))] ++
    (if m.opacity < 1 then [(nm "CA", unitNum m.opacity), (nm "ca", unitNum m.opacity)]
     else [])
  ⟨formDict (rectObj m.annotRect) [(nm "ExtGState", .dict [(nm "R0", .dict gs)])],
    highlightContent m⟩

/-- Side of the note icon in page units (rule A5, task 16.1(b)): the appearance's `/BBox` is
`[0 0 noteSide noteSide]`, and the shells draw the icon `noteSide` × `noteSide` page units. -/
def noteSide : Rat := 14

/-- A path segment of the note glyph, in the icon's box `[0, noteSide]²` with y up (PDF
space). -/
inductive GlyphSeg where
  /-- Start a subpath at `(x, y)`. -/
  | move (x y : Rat)
  /-- A straight line to `(x, y)`. -/
  | line (x y : Rat)
  /-- A cubic Bézier curve with control points `(x1, y1)`, `(x2, y2)` to `(x, y)`. -/
  | curve (x1 y1 x2 y2 x y : Rat)
  /-- Close the subpath. -/
  | close
  deriving Repr, Inhabited, DecidableEq

/-- **The note glyph** (rule A5, task 16.1(b)): the one geometry of the note icon, drawn by
the saved appearance (`noteIcon`), the Tk viewer and the macOS app. Coordinates in the box
`[0, noteSide]²`, y up. -/
structure NoteGlyph where
  /-- The body: a rounded square with its upper-right corner cut off by the fold. Filled with
  the note's colour, outlined. -/
  body : List GlyphSeg
  /-- The folded corner (a triangle), filled with a darker shade of the colour, outlined. -/
  fold : List GlyphSeg
  /-- The "text" lines, each from one point to another, stroked dark. -/
  lines : List ((Rat × Rat) × (Rat × Rat))
  /-- Outline width (page units at `noteSide`). -/
  outline : Rat
  /-- Width of the text lines. -/
  lineWidth : Rat
  /-- The outline and line colour (`#3b3b44`), RGB components in `[0, 1]`. -/
  ink : Rat × Rat × Rat
  /-- The fold's shade: the fold is filled with the note colour times this factor. -/
  foldShade : Rat
  deriving Repr, Inhabited

/-- The rounded sticky note in a 14 × 14 box: outline inset by half its width (`1/2`), corner
radius `5/2` (0.18 of the side), fold `4` (0.3 of the side); the Bézier handles of the
rounded corners are `11/10` from the corner along each side (≈ 0.447 · radius, the circular
arc approximation). -/
def noteGlyph : NoteGlyph :=
  let lo : Rat := 1 / 2
  let hi : Rat := 27 / 2
  let r : Rat := 5 / 2
  let k : Rat := 11 / 10
  let f : Rat := 4
  { body := [.move (lo + r) lo, .line (hi - r) lo, .curve (hi - k) lo hi (lo + k) hi (lo + r),
             .line hi (hi - f), .line (hi - f) hi, .line (lo + r) hi,
             .curve (lo + k) hi lo (hi - k) lo (hi - r), .line lo (lo + r),
             .curve lo (lo + k) (lo + k) lo (lo + r) lo, .close]
    fold := [.move (hi - f) hi, .line (hi - f) (hi - f), .line hi (hi - f), .close]
    lines := [((3, 15 / 2), (17 / 2, 15 / 2)), ((3, 9 / 2), (11, 9 / 2))]
    outline := 1
    lineWidth := 6 / 5
    ink := (59 / 255, 59 / 255, 68 / 255)
    foldShade := 3 / 4 }

/-- The glyph's path segments as content-stream operators (`m`, `l`, `c`, `h`). -/
def glyphPath (segs : List GlyphSeg) : List UInt8 :=
  segs.flatMap fun
    | .move x y => op [coord x, coord y] "m"
    | .line x y => op [coord x, coord y] "l"
    | .curve x1 y1 x2 y2 x y => op [coord x1, coord y1, coord x2, coord y2, coord x, coord y] "c"
    | .close => op [] "h"

/-- **The note icon** in the `noteSide` box (rule A5): `noteGlyph` filled with the mark's
colour `c` (the fold `foldShade` darker), outlined, and its text lines. -/
def noteIcon (c : Rat × Rat × Rat) : List UInt8 :=
  let g := noteGlyph
  let sh (v : Rat) : Rat := v * g.foldShade
  op [unitNum g.ink.1, unitNum g.ink.2.1, unitNum g.ink.2.2] "RG" ++
    op [coord g.outline] "w" ++ op [.int 1] "j" ++
    fillColor c ++ glyphPath g.body ++ op [] "B" ++
    fillColor (sh c.1, sh c.2.1, sh c.2.2) ++ glyphPath g.fold ++ op [] "B" ++
    op [coord g.lineWidth] "w" ++ op [.int 1] "J" ++
    g.lines.flatMap (fun (a, b) => op (pt a) "m" ++ op (pt b) "l") ++ op [] "S"

/-- The note appearance stream (rule A5). -/
def noteAp (m : Mark) : AuxStream :=
  ⟨formDict (.array [.int 0, .int 0, .int 14, .int 14]) [], noteIcon m.color⟩

/-- The appearance's box is the glyph's box. -/
theorem noteSide_eq : noteSide = 14 := rfl

/-- The free-text content stream (rule A13): clip to the box, then one `Tj` per line. -/
def freeTextContent (m : Mark) : List UInt8 :=
  let r := m.annotRect
  let lh := lineFactor * m.fontSize
  let lines := textLines m.contents
  let first := op [coord (r.x0 + ftPad), coord (r.y1 - ftPad - m.fontSize)] "Td"
  let lineOps := (lines.zip (List.range lines.length)).flatMap fun (l, i) =>
    (if i == 0 then first else op [coord 0, coord (-lh)] "Td") ++
      ascii (Annot.litStr (l.map drawnChar)) ++ ascii " Tj\n"
  op [] "q" ++ op [coord r.x0, coord r.y0, coord (r.x1 - r.x0), coord (r.y1 - r.y0)] "re" ++
    op [] "W" ++ op [] "n" ++ op [] "BT" ++ fillColor m.color ++
    op [.name (nm "Helv"), coord m.fontSize] "Tf" ++ lineOps ++ op [] "ET" ++ op [] "Q"

/-- The Helvetica font resource of a free-text appearance (rule A13). -/
def helvFont : PdfObject :=
  .dict [(kType, .name (nm "Font")), (kSubtype, .name (nm "Type1")),
    (nm "BaseFont", .name (nm "Helvetica")), (nm "Encoding", .name (nm "WinAnsiEncoding"))]

/-- The free-text appearance stream (rule A13). -/
def freeTextAp (m : Mark) : AuxStream :=
  ⟨formDict (rectObj m.annotRect) [(nm "Font", .dict [(nm "Helv", helvFont)])],
    freeTextContent m⟩

/-- One stroke as a path: `m`, then `l` to every further point (a one-point stroke repeats
its point, which round caps draw as a dot). -/
def strokePath : List (Rat × Rat) → List UInt8
  | [] => []
  | [p] => op (pt p) "m" ++ op (pt p) "l"
  | p :: ps => op (pt p) "m" ++ ps.flatMap fun q => op (pt q) "l"

/-- The ink content stream (rule A15). -/
def inkContent (m : Mark) : List UInt8 :=
  op [coord m.lineWidth] "w" ++ op [.int 1] "J" ++ op [.int 1] "j" ++
    op [unitNum m.color.1, unitNum m.color.2.1, unitNum m.color.2.2] "RG" ++
    (if m.opacity < 1 then op [.name (nm "R0")] "gs" else []) ++
    m.strokes.flatMap fun st => strokePath st ++ op [] "S"

/-- The ink appearance stream (rule A15). -/
def inkAp (m : Mark) : AuxStream :=
  let res : Dict := if m.opacity < 1 then
      [(nm "ExtGState", .dict [(nm "R0", .dict [(kType, .name (nm "ExtGState")),
        (nm "CA", unitNum m.opacity), (nm "ca", unitNum m.opacity)])])]
    else []
  ⟨formDict (rectObj m.annotRect) res, inkContent m⟩

/-- The appearance stream of a mark. -/
def apOf (m : Mark) : AuxStream :=
  match m.kind with
  | .highlight => highlightAp m
  | .note => noteAp m
  | .freeText => freeTextAp m
  | .ink => inkAp m

/-- Why a mark cannot be written (rule A9), if it cannot: a highlight without quads, an ink
mark without strokes or with an empty stroke. -/
def Mark.invalid (m : Mark) : Option String :=
  match m.kind with
  | .highlight => if m.quads.isEmpty then some "highlight without quads" else none
  | .ink =>
    if m.strokes.isEmpty then some "ink without strokes"
    else if m.strokes.any List.isEmpty then some "ink stroke without points" else none
  | _ => none

/-! ## Building the writer's input (rules A8, A9) -/

/-- Page indices in order of first occurrence. -/
def pageOrder : List Mark → List Nat
  | [] => []
  | m :: ms => let r := pageOrder ms; m.page :: r.filter (· != m.page)

/-- The marks grouped by page (rule A8). -/
def grouped (ms : List Mark) : List (Nat × List Mark) :=
  (pageOrder ms).map fun p => (p, ms.filter (·.page == p))

/-- Distinct elements in order of first occurrence. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (dedup xs).filter (· != x)

/-! ### Linear-logarithmic grouping (task 13.60)

`dedup`, `pageOrder` and `grouped` filter the whole list once per element or per page, which is
quadratic in the number of distinct pages (16,000 marks over 7,500 pages: 0.6 s of
`writeMarks`, 10 s at 65,536 pages). The compiled code runs the versions below instead
(`@[csimp]`): a set of the pages seen and one bucket per page in a tree map. They are proved
equal to the definitions, which stay the specification. -/

/-- `dedup` with the set `seen` of elements met so far and the result so far `acc` (reversed),
tail-recursive. -/
def dedupTR (seen : Std.TreeMap Nat Unit compare) (acc : List Nat) : List Nat → List Nat
  | [] => acc.reverse
  | x :: xs =>
    if seen.contains x then dedupTR seen acc xs else dedupTR (seen.insert x ()) (x :: acc) xs

/-- `dedupTR` is `dedup` without the elements already seen, after the accumulator. -/
theorem dedupTR_eq : ∀ (l : List Nat) (seen : Std.TreeMap Nat Unit compare) (acc : List Nat),
    dedupTR seen acc l = acc.reverse ++ (dedup l).filter (fun p => !seen.contains p)
  | [], _, _ => by simp [dedupTR, dedup]
  | x :: xs, seen, acc => by
    unfold dedupTR
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte, dedupTR_eq xs seen acc, dedup, List.filter_cons,
        Bool.not_true, Bool.false_eq_true, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a _
      by_cases ha : a = x
      · subst ha; simp [hx]
      · simp [ha]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, dedupTR_eq xs _ (x :: acc), dedup,
        List.filter_cons, Bool.not_false, List.filter_filter, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      congr 2
      apply List.filter_congr
      intro a _
      simp only [Std.TreeMap.contains_insert]
      by_cases ha : a = x
      · subst ha; simp
      · have hc : (compare x a == Ordering.eq) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Nat.compare_eq_eq]
          exact fun h => ha h.symm
        simp [hc, ha]

/-- `dedup` as the compiled code runs it: `dedupTR` from an empty set. -/
def dedupFast (l : List Nat) : List Nat := dedupTR ∅ [] l

/-- **`dedupFast` is `dedup`.** -/
@[csimp] theorem dedup_eq_dedupFast : @dedup = @dedupFast := by
  funext l
  simp only [dedupFast, dedupTR_eq, Std.TreeMap.contains_emptyc, Bool.not_false, List.reverse_nil,
    List.nil_append]
  exact (List.filter_eq_self.2 (fun _ _ => rfl)).symm

/-- `pageOrder` is `dedup` of the pages. -/
theorem pageOrder_eq_dedup : ∀ ms : List Mark, pageOrder ms = dedup (ms.map (·.page))
  | [] => rfl
  | m :: ms => by simp [pageOrder, dedup, pageOrder_eq_dedup ms]

/-- `pageOrder` as the compiled code runs it. -/
def pageOrderFast (ms : List Mark) : List Nat := dedupFast (ms.map (·.page))

/-- **`pageOrderFast` is `pageOrder`.** -/
@[csimp] theorem pageOrder_eq_pageOrderFast : @pageOrder = @pageOrderFast := by
  funext ms
  rw [pageOrder_eq_dedup, pageOrderFast, ← dedup_eq_dedupFast]

/-- The marks by page: each page's marks in reverse order. -/
def buckets (ms : List Mark) : Std.TreeMap Nat (List Mark) compare :=
  ms.foldl (fun b m => b.insert m.page (m :: b.getD m.page [])) ∅

/-- A bucket after a fold over `l`: the page's marks of `l`, reversed, before the bucket's
start. -/
theorem foldl_buckets_getD (p : Nat) : ∀ (l : List Mark) (b : Std.TreeMap Nat (List Mark) compare),
    (l.foldl (fun b m => b.insert m.page (m :: b.getD m.page [])) b).getD p [] =
      (l.filter (·.page == p)).reverse ++ b.getD p []
  | [], _ => rfl
  | m :: l, b => by
    simp only [List.foldl_cons, foldl_buckets_getD p l, List.filter_cons]
    rw [Std.TreeMap.getD_insert]
    by_cases hm : m.page = p
    · subst hm
      simp
    · have hc : compare m.page p ≠ Ordering.eq := by
        rw [ne_eq, Nat.compare_eq_eq]
        exact hm
      simp [hc, hm]

/-- The bucket of page `p` is its marks, reversed. -/
theorem buckets_getD (ms : List Mark) (p : Nat) :
    (buckets ms).getD p [] = (ms.filter (·.page == p)).reverse := by
  unfold buckets
  rw [foldl_buckets_getD]
  simp [Std.TreeMap.getD_emptyc]

/-- The groups of the pages `order` from the buckets `b`. Not inlined, so that `b` is built
once, before the call, not inside the closure (13.28). -/
@[noinline] def groupsOf (b : Std.TreeMap Nat (List Mark) compare) (order : List Nat) :
    List (Nat × List Mark) :=
  order.map fun p => (p, (b.getD p []).reverse)

/-- `grouped` as the compiled code runs it. -/
def groupedFast (ms : List Mark) : List (Nat × List Mark) :=
  groupsOf (buckets ms) (pageOrderFast ms)

/-- **`groupedFast` is `grouped`.** -/
@[csimp] theorem grouped_eq_groupedFast : @grouped = @groupedFast := by
  funext ms
  simp only [grouped, groupedFast, groupsOf, buckets_getD, List.reverse_reverse,
    ← pageOrder_eq_pageOrderFast]

/-- The page reference of page index `i`. -/
def pageRef (doc : Doc.Doc) (i : Nat) : Except Error PdfObject :=
  match doc.pages[i]? with
  | some p => .ok (.ref p.num p.gen)
  | none => .error (.malformed 0 s!"mark on page index {i}, out of range")

/-- The dictionaries of a page's marks, numbered from `num`, appearance streams from `ap`. -/
def pageDicts (page : PdfObject) : Nat → Nat → List Mark → List Dict
  | _, _, [] => []
  | num, ap, m :: ms => annotDicts m num ap page ++ pageDicts page (num + m.slots) (ap + 1) ms

/-- Total number of annotation dictionaries of some marks. -/
def slotCount (ms : List Mark) : Nat := (ms.map Mark.slots).sum

/-- Build every page's list from `num` / `ap` on. -/
def buildPages (doc : Doc.Doc) : Nat → Nat → List (Nat × List Mark) →
    Except Error (List (Nat × List Dict))
  | _, _, [] => .ok []
  | num, ap, (p, ms) :: rest =>
    match pageRef doc p with
    | .error e => .error e
    | .ok r =>
      match buildPages doc (num + slotCount ms) (ap + ms.length) rest with
      | .error e => .error e
      | .ok xs => .ok ((p, pageDicts r num ap ms) :: xs)

/-- The writer's input for `marks` numbered from `base` (task 13.60: `build` with the first new
object number given, so that `writeMarks` computes it once). Whether it succeeds, with which
error, and the shape of its pages (page indices, dictionary counts) do not depend on `base`
(`buildAt_shape`). -/
def buildAt (doc : Doc.Doc) (base : Nat) (marks : List Mark) :
    Except Error (Marks × List AuxStream) :=
  match marks.findSome? Mark.invalid with
  | some why => .error (.malformed 0 why)
  | none =>
    let gs := grouped marks
    let flat := gs.flatMap Prod.snd
    match buildPages doc base (base + slotCount flat) gs with
    | .error e => .error e
    | .ok pages => .ok (pages, flat.map apOf)

/-- **The writer's input for `marks`** (rules A1–A9): per page the annotation dictionaries,
and the appearance streams, numbered as `writeAnnots` will number them for `doc` (from
`Incremental.firstNew doc`). -/
def build (doc : Doc.Doc) (marks : List Mark) : Except Error (Marks × List AuxStream) :=
  buildAt doc (Incremental.firstNew doc) marks

/-! ## The readers' annotation cap (rule A16; task 13.42, fuzz finding F5) -/

/-- **Whether a page holding `existing` annotation-list elements has room for `added` more**
under the readers' cap `Annot.maxAnnots` (rule A16). Pure arithmetic: the shells' add-time
check (`Shell.App.Marks.Store.overCap`, the Tk viewer, the macOS C API) and the writer's
(`capProblem`) both use it. -/
def fitsCap (existing added : Nat) : Bool := decide (existing + added ≤ Annot.maxAnnots)

/-- `fitsCap` as a proposition. -/
theorem fitsCap_iff (existing added : Nat) :
    fitsCap existing added = true ↔ existing + added ≤ Annot.maxAnnots := by
  simp [fitsCap]

/-- How many annotation-list elements page edit `pe`'s page holds after the update (rule
A16): its original list (`Incremental.annotItems` of the page dictionary, the list the writer
extends, rule W4) without the removed references, plus the added dictionaries; `none` when the
page or its list cannot be read (the writer then refuses on its own). The page dictionary and an
indirect `/Annots` array are fetched through the document's cached fetch (`Doc.getObjectC`,
`Incremental.annotItemsC`, equal to the file's, `Doc.getObjectC_eq`, `annotItemsC_eq`; task
13.66: with the file's plain fetch an indirect `/Annots` in an object stream decoded the
container once per page, so the cap check was quadratic in the pages). -/
def editCount (limits : Limits) (doc : Doc.Doc) (pe : Incremental.PageEdit) : Option Nat :=
  match doc.pages[pe.index]? with
  | none => none
  | some p =>
    match doc.getObjectC limits p.num p.gen with
    | .ok (.obj (.dict pd)) =>
      match Incremental.annotItemsC doc limits pd with
      | .ok old =>
        some ((old.filter fun o => decide (o ∉ Incremental.refObjs pe.remove)).length +
          pe.add.length)
      | .error _ => none
    | _ => none

/-- The cap check of one page edit (rule A16): `(page index, count)` when `pe` adds
annotations and would leave its page above `Annot.maxAnnots`, else `none`. -/
def capStep (limits : Limits) (doc : Doc.Doc) (pe : Incremental.PageEdit) : Option (Nat × Nat) :=
  if pe.add.isEmpty then none
  else match editCount limits doc pe with
    | some n => if n ≤ Annot.maxAnnots then none else some (pe.index, n)
    | none => none

/-- **The cap check of an update** (rule A16): the first page edit that adds annotations and
would leave its page with more than `Annot.maxAnnots` annotation-list elements, as `(page
index, count)`; `none` when every page that gains annotations stays within the cap. Pages that
only lose annotations are never refused (a page already above the cap may be thinned out).
The page fetches run on the document with a fresh object-stream call window
(`Doc.Doc.withWindow`, task 13.53) and the cached fetch (`editCount`): with the file's plain
fetch, pages in an object stream decoded the container once per page, which doubled
`writeMarks` on `Tests/adversarial/objstm-pages.pdf` (7,500 pages in one object stream) with
16,000 marks; `capProblem_eq`. -/
def capProblem (limits : Limits) (doc : Doc.Doc) (edits : Incremental.Edits) :
    Option (Nat × Nat) :=
  capProblemOn limits doc.withWindow edits
where
  /-- The check on the document it is given. Not inlined (task 13.60), so that the windowed
  document is made once, before the call, and not rebuilt inside the closure per page edit
  (13.28). -/
  @[noinline] capProblemOn (limits : Limits) (doc : Doc.Doc) (edits : Incremental.Edits) :
      Option (Nat × Nat) :=
    edits.findSome? (capStep limits doc)

/-- `capProblem` is the check on the document itself (the call window changes nothing,
`Doc.Doc.withWindow_eq`). -/
theorem capProblem_eq (limits : Limits) (doc : Doc.Doc) (edits : Incremental.Edits) :
    capProblem limits doc edits = edits.findSome? (capStep limits doc) := by
  unfold capProblem capProblem.capProblemOn
  rw [Doc.Doc.withWindow_eq]

/-- The refusal text of the cap check (rule A16) for page index `p` with `n` annotations. -/
def capText (p n : Nat) : String :=
  s!"page {p + 1} would hold {n} annotations, more than the {Annot.maxAnnots} that PDF readers \
    here look at, so the last ones would not read back"

/-- The page indices and dictionary counts `buildPages` gives for the groups, without building
the dictionaries (task 13.60), and its error (`buildPages_shapePages`). -/
def shapePages (doc : Doc.Doc) : List (Nat × List Mark) → Except Error (List (Nat × Nat))
  | [] => .ok []
  | (p, ms) :: rest =>
    match pageRef doc p with
    | .error e => .error e
    | .ok _ =>
      match shapePages doc rest with
      | .error e => .error e
      | .ok xs => .ok ((p, slotCount ms) :: xs)

/-- The page indices and dictionary counts `build` gives for `marks`, or its error, without
building the dictionaries (task 13.60, `buildAt_buildShape`). -/
def buildShape (doc : Doc.Doc) (marks : List Mark) : Except Error (List (Nat × Nat)) :=
  match marks.findSome? Mark.invalid with
  | some why => .error (.malformed 0 why)
  | none => shapePages doc (grouped marks)

/-- Add-only page edits of the given shape (page index, number of dictionaries), with empty
dictionaries: what the cap check reads of the built edits (`shapeEdits_editShape`). -/
def shapeEdits (sh : List (Nat × Nat)) : Incremental.Edits :=
  sh.map fun x => ⟨x.1, [], List.replicate x.2 []⟩

/-- `writeMarks` on the document it is given (task 13.60). The cap check runs first, on the
shape of the build (`buildShape`, `shapeEdits`: the cap check reads only page indices, removed
references and dictionary counts, `capProblem_congr`), so a refused write costs no `firstNew`
pass and no dictionary is built for it; then `firstNew` is computed once, for the numbering and
for the plan (`Incremental.writeUpdateAt`). Not inlined, so that the windowed document
`writeMarks` passes is made once, before the call (13.28). -/
@[noinline] def writeMarksOn (limits : Limits) (doc : Doc.Doc) (marks : List Mark)
    (ivSeed : ByteArray) : Except Error ByteArray :=
  match buildShape doc marks with
  | .error e => .error e
  | .ok sh =>
    match capProblem limits doc (shapeEdits sh) with
    | some _ => .error (.limitExceeded .objects)
    | none =>
      let base := Incremental.firstNew doc
      match buildAt doc base marks with
      | .error e => .error e
      | .ok (ms, aux) =>
        Incremental.writeUpdateAt limits doc base rfl (ms.map Incremental.PageEdit.ofMarks) []
          aux ivSeed

/-- **Write `marks` into `doc`** as an incremental update (tasks 9.5a + 9.5b); `ivSeed` as
for `writeEdits`. A page that would end with more than `Annot.maxAnnots` annotations is
refused (`Error.limitExceeded .objects`, rule A16, `capProblem`; theorem
`Spec.WriteCap.writeMarks_cap`). Runs on the document with a fresh object-stream call window
(`Doc.Doc.withWindow`; task 13.60: the cap check, the numbering and the plan share it); it is
the build, the cap check and `Incremental.writeAnnots` on the document itself
(`writeMarks_eq`). -/
def writeMarks (limits : Limits) (doc : Doc.Doc) (marks : List Mark)
    (ivSeed : ByteArray := ByteArray.empty) : Except Error ByteArray :=
  writeMarksOn limits doc.withWindow marks ivSeed

/-! ## Edits of saved marks (rules A10, A11; task 9.5g) -/

/-- A mark whose annotation is already in the file, to be superseded (rule A10). -/
structure SupMark where
  /-- The new mark record (same id). -/
  mark : Mark
  /-- The annotation object `(num, gen)` in the file. -/
  ref : Nat × Nat
  /-- Its existing `/Popup` object, if any. -/
  popup : Option (Nat × Nat) := none
  deriving Repr, Inhabited

/-- Whether the superseded highlight needs a new popup object (it gains a comment). -/
def SupMark.freshPopup (s : SupMark) : Bool := s.mark.hasPopup && s.popup.isNone

/-- The popup to remove from the page (the highlight loses its comment). -/
def SupMark.dropPopup (s : SupMark) : Option (Nat × Nat) :=
  if s.mark.hasPopup then none else s.popup

/-- The changes of one save (rule A10). -/
structure EditSet where
  /-- New marks. -/
  adds : List Mark := []
  /-- Marks already in the file, rewritten. -/
  sups : List SupMark := []
  /-- Annotations removed: page index and object `(num, gen)`. -/
  removes : List (Nat × Nat × Nat) := []
  deriving Repr, Inhabited

/-- The `removes` entries deleting a mark stored at `ref` with popup `popup` on page `page`
(rule A10: a highlight's popup goes with it). -/
def removeMark (page : Nat) (ref : Nat × Nat) (popup : Option (Nat × Nat)) :
    List (Nat × Nat × Nat) :=
  (page, ref.1, ref.2) :: (popup.map fun r => (page, r.1, r.2)).toList

/-- The pages whose `/Annots` change (rule A10), in order of first occurrence. -/
def EditSet.pages (e : EditSet) : List Nat :=
  dedup (e.adds.map (·.page) ++
    (e.sups.filter fun s => s.freshPopup || s.dropPopup.isSome).map (·.mark.page) ++
    e.removes.map (·.1))

/-- Number a list from `n`. -/
def numbered {α : Type} : Nat → List α → List (α × Nat)
  | _, [] => []
  | n, a :: as => (a, n) :: numbered (n + 1) as

/-- The page edits of `pages` (rule A10): added marks' dictionaries numbered from `num`
(appearance streams from `ap`), then new popups of superseded highlights; removed references
(explicit ones, then popups dropped). Also returns the fresh popup number of each superseded
highlight that gains one. -/
def editPages (doc : Doc.Doc) (e : EditSet) : Nat → Nat → List Nat →
    Except Error (Incremental.Edits × List ((Nat × Nat) × Nat))
  | _, _, [] => .ok ([], [])
  | num, ap, p :: rest =>
    match pageRef doc p with
    | .error err => .error err
    | .ok r =>
      let ms := e.adds.filter (·.page == p)
      let n1 := num + slotCount ms
      let fp := numbered n1 (e.sups.filter fun s => s.mark.page == p && s.freshPopup)
      let pops := fp.map fun (s, _) => popupDictP s.mark (.ref s.ref.1 s.ref.2) r
      let rem := (e.removes.filter (·.1 == p)).map (fun x => (x.2.1, x.2.2)) ++
        (e.sups.filter (·.mark.page == p)).filterMap SupMark.dropPopup
      match editPages doc e (n1 + fp.length) (ap + ms.length) rest with
      | .error err => .error err
      | .ok (pes, fresh) =>
        .ok (⟨p, rem, pageDicts r num ap ms ++ pops⟩ :: pes,
          fp.map (fun (s, n) => (s.ref, n)) ++ fresh)

/-- The superseding objects of one mark (rule A10): its dictionary under its own number and
generation, and its kept popup's. -/
def supDicts (doc : Doc.Doc) (fresh : List ((Nat × Nat) × Nat)) (s : SupMark) (ap : Nat) :
    Except Error (List Incremental.Supersede) :=
  match pageRef doc s.mark.page with
  | .error err => .error err
  | .ok r =>
    let self : PdfObject := .ref s.ref.1 s.ref.2
    match s.mark.kind with
    | .note => .ok [(s.ref.1, s.ref.2, noteDict s.mark ap r)]
    | .freeText => .ok [(s.ref.1, s.ref.2, freeTextDict s.mark ap r)]
    | .ink => .ok [(s.ref.1, s.ref.2, inkDict s.mark ap r)]
    | .highlight =>
      let popRef : PdfObject := match s.popup with
        | some pr => .ref pr.1 pr.2
        | none => match fresh.lookup s.ref with
          | some n => .ref n 0
          | none => .null
      let keep := match s.popup with
        | some pr => if s.mark.hasPopup then [(pr.1, pr.2, popupDictP s.mark self r)] else []
        | none => []
      .ok ((s.ref.1, s.ref.2, highlightDictP s.mark popRef ap r) :: keep)

/-- All superseding objects, appearance streams numbered from `ap`. -/
def allSups (doc : Doc.Doc) (fresh : List ((Nat × Nat) × Nat)) :
    Nat → List SupMark → Except Error (List Incremental.Supersede)
  | _, [] => .ok []
  | ap, s :: ss =>
    match supDicts doc fresh s ap, allSups doc fresh (ap + 1) ss with
    | .ok a, .ok b => .ok (a ++ b)
    | .error err, _ => .error err
    | _, .error err => .error err

/-- The writer's input for an edit set numbered from `base` (task 13.60: `buildEdits` with the
first new object number given). Whether it succeeds, with which error, and the shape of its page
edits (index, removed references, number of added dictionaries) do not depend on `base`
(`buildEditsAt_shape`). -/
def buildEditsAt (doc : Doc.Doc) (base : Nat) (e : EditSet) :
    Except Error (Incremental.Edits × List Incremental.Supersede × List AuxStream) :=
  let all := e.adds ++ e.sups.map (·.mark)
  match all.findSome? Mark.invalid with
  | some why => .error (.malformed 0 why)
  | none =>
    let pages := e.pages
    let nAnn := (pages.map fun p =>
      slotCount (e.adds.filter (·.page == p)) +
        (e.sups.filter fun s => s.mark.page == p && s.freshPopup).length).sum
    let apBase := base + nAnn
    match editPages doc e base apBase pages with
    | .error err => .error err
    | .ok (pes, fresh) =>
      let addAps := (pages.flatMap fun p => e.adds.filter (·.page == p)).map apOf
      match allSups doc fresh (apBase + addAps.length) e.sups with
      | .error err => .error err
      | .ok sups => .ok (pes, sups, addAps ++ e.sups.map (apOf ·.mark))

/-! ### The edit set grouped once (task 13.66)

`editPages` and `buildEditsAt` filter `adds`, `sups` and `removes` once per changed page, and
`supDicts` looks each superseded highlight's fresh popup up in the list of fresh popups: pages ×
marks, reachable through an XFDF import with many marks on many pages (the save path,
`writeEdits`). The compiled code (`buildEditsAtFast`, the `@[csimp]` lemma
`buildEditsAt_eq_fast`) groups each list by page once (`bucketsBy`, an ordered map of reversed
buckets, as `groupedFast`) and the fresh popups by object number, and passes the maps as
arguments to `@[noinline]` functions, so that they are built once (13.28). -/

/-- The elements of `l` by key, each key's elements in reverse order (task 13.66). -/
def bucketsBy {α : Type} (key : α → Nat) (l : List α) : Std.TreeMap Nat (List α) compare :=
  l.foldl (fun b a => b.insert (key a) (a :: b.getD (key a) [])) ∅

/-- A bucket after a fold over `l`: the elements of `l` with that key, reversed, before the
bucket's start. -/
theorem foldl_bucketsBy_getD {α : Type} (key : α → Nat) (p : Nat) :
    ∀ (l : List α) (b : Std.TreeMap Nat (List α) compare),
      (l.foldl (fun b a => b.insert (key a) (a :: b.getD (key a) [])) b).getD p [] =
        (l.filter (fun a => key a == p)).reverse ++ b.getD p []
  | [], _ => rfl
  | a :: l, b => by
    simp only [List.foldl_cons, foldl_bucketsBy_getD key p l, List.filter_cons]
    rw [Std.TreeMap.getD_insert]
    by_cases hm : key a = p
    · rw [← hm]
      simp
    · have hc : compare (key a) p ≠ Ordering.eq := by
        rw [ne_eq, Nat.compare_eq_eq]
        exact hm
      simp [hc, hm]

/-- **A bucket is the filter**: the elements with key `p`, reversed. -/
theorem bucketsBy_getD {α : Type} (key : α → Nat) (l : List α) (p : Nat) :
    ((bucketsBy key l).getD p []).reverse = l.filter (fun a => key a == p) := by
  unfold bucketsBy
  rw [foldl_bucketsBy_getD]
  simp [Std.TreeMap.getD_emptyc]

/-- The superseded marks of a page that gain a popup are the page's superseded marks that gain
one. -/
theorem filter_page_freshPopup (sups : List SupMark) (p : Nat) :
    sups.filter (fun s => s.mark.page == p && s.freshPopup) =
      (sups.filter (fun s => s.mark.page == p)).filter (·.freshPopup) := by
  rw [List.filter_filter]
  exact List.filter_congr fun s _ => Bool.and_comm _ _

/-- `editPages` with the edit set grouped by page: `ia` the added marks, `is` the superseded
marks, `ir` the removals, each an ordered map of reversed buckets (`bucketsBy`). -/
def editPagesB (doc : Doc.Doc) (ia : Std.TreeMap Nat (List Mark) compare)
    (is : Std.TreeMap Nat (List SupMark) compare)
    (ir : Std.TreeMap Nat (List (Nat × Nat × Nat)) compare) : Nat → Nat → List Nat →
    Except Error (Incremental.Edits × List ((Nat × Nat) × Nat))
  | _, _, [] => .ok ([], [])
  | num, ap, p :: rest =>
    match pageRef doc p with
    | .error err => .error err
    | .ok r =>
      let ms := (ia.getD p []).reverse
      let sp := (is.getD p []).reverse
      let n1 := num + slotCount ms
      let fp := numbered n1 (sp.filter (·.freshPopup))
      let pops := fp.map fun (s, _) => popupDictP s.mark (.ref s.ref.1 s.ref.2) r
      let rem := ((ir.getD p []).reverse).map (fun x => (x.2.1, x.2.2)) ++
        sp.filterMap SupMark.dropPopup
      match editPagesB doc ia is ir (n1 + fp.length) (ap + ms.length) rest with
      | .error err => .error err
      | .ok (pes, fresh) =>
        .ok (⟨p, rem, pageDicts r num ap ms ++ pops⟩ :: pes,
          fp.map (fun (s, n) => (s.ref, n)) ++ fresh)

/-- **`editPagesB` on the buckets of an edit set is `editPages`.** -/
theorem editPagesB_eq (doc : Doc.Doc) (e : EditSet) :
    ∀ (num ap : Nat) (ps : List Nat),
      editPagesB doc (bucketsBy (·.page) e.adds) (bucketsBy (·.mark.page) e.sups)
        (bucketsBy (·.1) e.removes) num ap ps = editPages doc e num ap ps
  | _, _, [] => rfl
  | num, ap, p :: rest => by
    simp only [editPagesB, editPages, bucketsBy_getD, ← filter_page_freshPopup]
    split
    · rfl
    · simp only [editPagesB_eq doc e _ _ rest]

/-- `supDicts` with the fresh popup numbers given as a lookup function. -/
def supDictsL (doc : Doc.Doc) (look : Nat × Nat → Option Nat) (s : SupMark) (ap : Nat) :
    Except Error (List Incremental.Supersede) :=
  match pageRef doc s.mark.page with
  | .error err => .error err
  | .ok r =>
    let self : PdfObject := .ref s.ref.1 s.ref.2
    match s.mark.kind with
    | .note => .ok [(s.ref.1, s.ref.2, noteDict s.mark ap r)]
    | .freeText => .ok [(s.ref.1, s.ref.2, freeTextDict s.mark ap r)]
    | .ink => .ok [(s.ref.1, s.ref.2, inkDict s.mark ap r)]
    | .highlight =>
      let popRef : PdfObject := match s.popup with
        | some pr => .ref pr.1 pr.2
        | none => match look s.ref with
          | some n => .ref n 0
          | none => .null
      let keep := match s.popup with
        | some pr => if s.mark.hasPopup then [(pr.1, pr.2, popupDictP s.mark self r)] else []
        | none => []
      .ok ((s.ref.1, s.ref.2, highlightDictP s.mark popRef ap r) :: keep)

/-- `allSups` with the fresh popup numbers given as a lookup function. -/
def allSupsL (doc : Doc.Doc) (look : Nat × Nat → Option Nat) :
    Nat → List SupMark → Except Error (List Incremental.Supersede)
  | _, [] => .ok []
  | ap, s :: ss =>
    match supDictsL doc look s ap, allSupsL doc look (ap + 1) ss with
    | .ok a, .ok b => .ok (a ++ b)
    | .error err, _ => .error err
    | _, .error err => .error err

/-- `allSupsL` with the list's lookup is `allSups`. -/
theorem allSupsL_lookup (doc : Doc.Doc) (fresh : List ((Nat × Nat) × Nat)) :
    ∀ (ap : Nat) (ss : List SupMark),
      allSupsL doc (fun r => fresh.lookup r) ap ss = allSups doc fresh ap ss
  | _, [] => rfl
  | ap, s :: ss => by
    simp only [allSupsL, allSups, allSupsL_lookup doc fresh (ap + 1) ss]
    rfl

/-- The fresh popup number of `r` from the fresh popups bucketed by object number. -/
def lookupB (fb : Std.TreeMap Nat (List ((Nat × Nat) × Nat)) compare) (r : Nat × Nat) :
    Option Nat :=
  ((fb.getD r.1 []).reverse).lookup r

/-- A lookup only sees the entries with the key's object number. -/
theorem lookup_filter_num (r : Nat × Nat) :
    ∀ fresh : List ((Nat × Nat) × Nat),
      (fresh.filter (fun x => x.1.1 == r.1)).lookup r = fresh.lookup r
  | [] => rfl
  | ((k, v) :: fresh) => by
    by_cases hk : k.1 = r.1
    · have hb : (k.1 == r.1) = true := by simp [hk]
      simp only [List.filter_cons, hb, ↓reduceIte, List.lookup, lookup_filter_num r fresh]
    · have hb : (k.1 == r.1) = false := by simp [hk]
      have hr : (r == k) = false := by
        obtain ⟨r1, r2⟩ := r
        obtain ⟨k1, k2⟩ := k
        have hne : r1 ≠ k1 := fun h => hk h.symm
        simp [hne]
      simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.lookup, hr,
        lookup_filter_num r fresh]

/-- **The bucketed lookup is the list's.** -/
theorem lookupB_eq (fresh : List ((Nat × Nat) × Nat)) :
    lookupB (bucketsBy (·.1.1) fresh) = fun r => fresh.lookup r := by
  funext r
  unfold lookupB
  rw [bucketsBy_getD, lookup_filter_num]

/-- `allSups` with the fresh popups bucketed by object number. Not inlined, so that `fb` is
built once, before the call (13.28). -/
@[noinline] def allSupsB (doc : Doc.Doc) (fb : Std.TreeMap Nat (List ((Nat × Nat) × Nat)) compare)
    (ap : Nat) (ss : List SupMark) : Except Error (List Incremental.Supersede) :=
  allSupsL doc (lookupB fb) ap ss

/-- `buildEditsAt` on the edit set grouped by page (`editPagesB`), the fresh popups bucketed
(`allSupsB`). Not inlined, so that the maps are built once, before the call (13.28). -/
@[noinline] def buildEditsAtB (doc : Doc.Doc) (base : Nat) (e : EditSet)
    (ia : Std.TreeMap Nat (List Mark) compare) (is : Std.TreeMap Nat (List SupMark) compare)
    (ir : Std.TreeMap Nat (List (Nat × Nat × Nat)) compare) :
    Except Error (Incremental.Edits × List Incremental.Supersede × List AuxStream) :=
  let all := e.adds ++ e.sups.map (·.mark)
  match all.findSome? Mark.invalid with
  | some why => .error (.malformed 0 why)
  | none =>
    let pages := e.pages
    let nAnn := (pages.map fun p =>
      slotCount (ia.getD p []).reverse +
        (((is.getD p []).reverse).filter (·.freshPopup)).length).sum
    let apBase := base + nAnn
    match editPagesB doc ia is ir base apBase pages with
    | .error err => .error err
    | .ok (pes, fresh) =>
      let addAps := (pages.flatMap fun p => (ia.getD p []).reverse).map apOf
      match allSupsB doc (bucketsBy (·.1.1) fresh) (apBase + addAps.length) e.sups with
      | .error err => .error err
      | .ok sups => .ok (pes, sups, addAps ++ e.sups.map (apOf ·.mark))

/-- `buildEditsAt` as the compiled code runs it (task 13.66): `adds`, `sups` and `removes`
grouped by page once. -/
def buildEditsAtFast (doc : Doc.Doc) (base : Nat) (e : EditSet) :
    Except Error (Incremental.Edits × List Incremental.Supersede × List AuxStream) :=
  buildEditsAtB doc base e (bucketsBy (·.page) e.adds) (bucketsBy (·.mark.page) e.sups)
    (bucketsBy (·.1) e.removes)

/-- **`buildEditsAtFast` is `buildEditsAt`.** -/
@[csimp] theorem buildEditsAt_eq_fast : @buildEditsAt = @buildEditsAtFast := by
  funext doc base e
  unfold buildEditsAtFast buildEditsAtB buildEditsAt allSupsB
  simp only [bucketsBy_getD, ← filter_page_freshPopup, editPagesB_eq, lookupB_eq,
    allSupsL_lookup]

/-- **The writer's input for an edit set** (rules A1–A11): page edits, supersessions and
appearance streams, numbered as `Incremental.writeUpdate` will number them for `doc` (from
`Incremental.firstNew doc`). -/
def buildEdits (doc : Doc.Doc) (e : EditSet) :
    Except Error (Incremental.Edits × List Incremental.Supersede × List AuxStream) :=
  buildEditsAt doc (Incremental.firstNew doc) e

/-- The cap check (rule A16, `capProblem`) of an edit set: the first page that gains
annotations and would end above `Annot.maxAnnots`, with its count; `none` also when the edit
set cannot be built (`buildEdits` then refuses it). The page edits are numbered from `0`
(`buildEditsAt`; task 13.60: the check costs no `firstNew` pass), which gives the same answer
as numbering them from `firstNew` (`editCapProblem_eq`). -/
def editCapProblem (limits : Limits) (doc : Doc.Doc) (e : EditSet) : Option (Nat × Nat) :=
  match buildEditsAt doc 0 e with
  | .error _ => none
  | .ok (pes, _, _) => capProblem limits doc pes

/-- **Write an edit set into `doc`** as one incremental update (tasks 9.5a, 9.5b, 9.5g);
`ivSeed` feeds the AES IVs of an encrypted document (task 12.4). A page that gains annotations
and would end with more than `Annot.maxAnnots` is refused (`Error.limitExceeded .objects`,
rule A16; theorem `Spec.WriteCap.writeEdits_cap`). -/
def writeEdits (limits : Limits) (doc : Doc.Doc) (e : EditSet)
    (ivSeed : ByteArray := ByteArray.empty) : Except Error ByteArray :=
  writeEditsOn limits doc.withWindow e ivSeed
where
  /-- `writeEdits` on the document it is given (task 13.60), as `writeMarksOn`: the cap check
  on the edits numbered from `0`, then one `firstNew` pass for the numbering and the plan. Not
  inlined (13.28). -/
  @[noinline] writeEditsOn (limits : Limits) (doc : Doc.Doc) (e : EditSet) (ivSeed : ByteArray) :
      Except Error ByteArray :=
    match buildEditsAt doc 0 e with
    | .error err => .error err
    | .ok (pes0, _, _) =>
      match capProblem limits doc pes0 with
      | some _ => .error (.limitExceeded .objects)
      | none =>
        let base := Incremental.firstNew doc
        match buildEditsAt doc base e with
        | .error err => .error err
        | .ok (pes, sups, aux) => Incremental.writeUpdateAt limits doc base rfl pes sups aux ivSeed

/-! ## Properties -/

/-- Every page's dictionaries are annotation dictionaries (`IsAnnot`). -/
theorem pageDicts_isAnnot (page : PdfObject) :
    ∀ (num ap : Nat) (ms : List Mark), ∀ d ∈ pageDicts page num ap ms, IsAnnot d
  | _, _, [] => by simp [pageDicts]
  | num, ap, m :: ms => by
    intro d hd
    simp only [pageDicts, List.mem_append] at hd
    rcases hd with hd | hd
    · exact annotDicts_isAnnot m num ap page d hd
    · exact pageDicts_isAnnot page _ _ ms d hd

/-- A page's dictionary count is its marks' slot count. -/
theorem pageDicts_length (page : PdfObject) :
    ∀ (num ap : Nat) (ms : List Mark), (pageDicts page num ap ms).length = slotCount ms
  | _, _, [] => by simp [pageDicts, slotCount]
  | num, ap, m :: ms => by
    simp only [pageDicts, List.length_append, annotDicts_length, pageDicts_length page _ _ ms,
      slotCount, List.map_cons, List.sum_cons]

/-- `buildPages` keeps the page indices and gives `IsAnnot` dictionaries. -/
theorem buildPages_ok (doc : Doc.Doc) :
    ∀ (num ap : Nat) (gs : List (Nat × List Mark)) (xs : List (Nat × List Dict)),
      buildPages doc num ap gs = .ok xs →
      xs.map Prod.fst = gs.map Prod.fst ∧ ∀ x ∈ xs, ∀ d ∈ x.2, IsAnnot d
  | _, _, [], xs, h => by
    simp only [buildPages, Except.ok.injEq] at h
    subst h
    simp
  | num, ap, (p, ms) :: rest, xs, h => by
    simp only [buildPages] at h
    split at h
    · cases h
    · rename_i r _
      split at h
      · cases h
      · rename_i ys hys
        cases h
        obtain ⟨h1, h2⟩ := buildPages_ok doc _ _ rest ys hys
        refine ⟨by simp [h1], ?_⟩
        intro x hx d hd
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact pageDicts_isAnnot r _ _ ms d hd
        · exact h2 x hx d hd

/-- **Every dictionary `build` emits is an annotation dictionary** with `/Type /Annot`,
`/Subtype`, `/Rect` and `/NM` (`IsAnnot`, `IsAnnot.lookup`); the pages are those of the
marks, in order of first occurrence, each once; there is one appearance stream per mark. -/
theorem build_ok {doc : Doc.Doc} {marks : List Mark} {ms : Marks} {aux : List AuxStream}
    (h : build doc marks = .ok (ms, aux)) :
    ms.map Prod.fst = pageOrder marks ∧ (∀ x ∈ ms, ∀ d ∈ x.2, IsAnnot d) ∧
      aux = ((grouped marks).flatMap Prod.snd).map apOf := by
  unfold build buildAt at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i pages hp
      cases h
      obtain ⟨h1, h2⟩ := buildPages_ok doc _ _ _ _ hp
      refine ⟨?_, h2, rfl⟩
      rw [h1]
      simp [grouped, Function.comp_def]

/-- **Quads map 1:1 (count)**: eight `/QuadPoints` numbers per quad. -/
theorem quadPoints_length (qs : List Quad) : (quadPoints qs).length = 8 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [quadPoints, List.flatMap_cons, List.length_append, Quad.points] at ih ⊢
    simp only [List.length_cons, List.length_nil, ih]
    omega

/-- Reading one quad's eight numbers in front of others. -/
theorem quadsOf_cons (q : Quad) (rest : List Rat) :
    Annot.quadsOf (q.points ++ rest) = q.toAnnot :: Annot.quadsOf rest := by
  unfold Annot.quadsOf
  have hl : ((q.points ++ rest).length + 7) / 8 = (rest.length + 7) / 8 + 1 := by
    simp [Quad.points]; omega
  rw [hl, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1

/-- **Quads map 1:1 (read back)**: `Core.Annot.quadsOf`, the `/QuadPoints` reader of our
annotation renderer, reads exactly the given quads from `quadPoints`. -/
theorem quadsOf_quadPoints (qs : List Quad) :
    Annot.quadsOf (quadPoints qs) = qs.map Quad.toAnnot := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [quadPoints, List.flatMap_cons] at ih ⊢
    rw [quadsOf_cons, ih, List.map_cons]

/-! ### Free text and ink (rules A12–A15) -/

/-- The head of `mkAnnot`: `/Subtype`, `/Rect` and `/NM` are the given ones. -/
theorem mkAnnot_lookup (sub : String) (rect : PdfObject) (n : String) (rest : Dict) :
    Dict.lookup (mkAnnot sub rect n rest) kSubtype = some (.name (nm sub)) ∧
    Dict.lookup (mkAnnot sub rect n rest) kRect = some rect ∧
    Dict.lookup (mkAnnot sub rect n rest) kNM = some (.string (textBytes n).toByteArray) := by
  have h1 : kType ≠ kSubtype := by decide
  have h2 : kType ≠ kRect := by decide
  have h3 : kSubtype ≠ kRect := by decide
  have h4 : kType ≠ kNM := by decide
  have h5 : kSubtype ≠ kNM := by decide
  have h6 : kRect ≠ kNM := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [mkAnnot, Dict.lookup, h1, h2, h3, h4, h5, h6]

/-- The first entry after the head of `mkAnnot` is found by its key (when that key is none of
`/Type`, `/Subtype`, `/Rect`, `/NM`). -/
theorem mkAnnot_lookup_first (sub : String) (rect : PdfObject) (n : String) (k : Name)
    (v : PdfObject) (rest : Dict) (h1 : kType ≠ k) (h2 : kSubtype ≠ k) (h3 : kRect ≠ k)
    (h4 : kNM ≠ k) : Dict.lookup (mkAnnot sub rect n ((k, v) :: rest)) k = some v := by
  simp [mkAnnot, Dict.lookup, h1, h2, h3, h4]

/-- **Free-text dictionary shape** (rule A12): `/Subtype /FreeText`, `/Rect` the text box,
`/NM` the mark's name, `/Contents` its text (rule A6). -/
theorem freeTextDict_shape (m : Mark) (ap : Nat) (page : PdfObject) :
    Dict.lookup (freeTextDict m ap page) kSubtype = some (.name (nm "FreeText")) ∧
    Dict.lookup (freeTextDict m ap page) kRect = some (rectObj m.annotRect) ∧
    Dict.lookup (freeTextDict m ap page) kNM = some (.string (textBytes (nmOf m.id)).toByteArray) ∧
    Dict.lookup (freeTextDict m ap page) kContents = some (.string (textBytes m.contents).toByteArray) := by
  obtain ⟨a, b, c⟩ := mkAnnot_lookup "FreeText" (rectObj m.annotRect) (nmOf m.id)
    ([(kContents, .string (textBytes m.contents).toByteArray), (kDA, .string (daBytes m).toByteArray),
      (nm "F", .int 4), (nm "Border", .array [.int 0, .int 0, .int 0]),
      (nm "M", asciiStr m.date),
      (nm "CreationDate", asciiStr (if m.created.isEmpty then m.date else m.created))] ++
    opt (!m.author.isEmpty) "T" (.string (textBytes m.author).toByteArray) ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])])
  refine ⟨a, b, c, ?_⟩
  exact mkAnnot_lookup_first _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- **Ink dictionary shape** (rule A14): `/Subtype /Ink`, `/Rect` the ink box, `/NM` the
mark's name, `/InkList` one array per stroke (`inkListObj`). -/
theorem inkDict_shape (m : Mark) (ap : Nat) (page : PdfObject) :
    Dict.lookup (inkDict m ap page) kSubtype = some (.name (nm "Ink")) ∧
    Dict.lookup (inkDict m ap page) kRect = some (rectObj m.annotRect) ∧
    Dict.lookup (inkDict m ap page) kNM = some (.string (textBytes (nmOf m.id)).toByteArray) ∧
    Dict.lookup (inkDict m ap page) kInkList = some (.array (inkListObj m.strokes)) := by
  obtain ⟨a, b, c⟩ := mkAnnot_lookup "Ink" (rectObj m.annotRect) (nmOf m.id)
    ([(kInkList, .array (inkListObj m.strokes)),
      (nm "BS", .dict [(nm "W", coord m.lineWidth)])] ++ common m ++
    [(nm "P", page), (kAP, .dict [(nm "N", .ref ap 0)])])
  refine ⟨a, b, c, ?_⟩
  exact mkAnnot_lookup_first _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- **InkList ↔ strokes 1:1 (count)**: one `/InkList` array per stroke. -/
theorem inkListObj_length (ss : List (List (Rat × Rat))) : (inkListObj ss).length = ss.length :=
  List.length_map ..

/-- **InkList ↔ strokes 1:1 (position)**: the `i`-th `/InkList` array is the `i`-th stroke's
numbers. -/
theorem inkListObj_getElem? (ss : List (List (Rat × Rat))) (i : Nat) :
    (inkListObj ss)[i]? = ss[i]?.map fun s => .array (strokeNums s) :=
  List.getElem?_map ..

/-- **Points ↔ numbers**: two numbers per point of a stroke. -/
theorem strokeNums_length (s : List (Rat × Rat)) : (strokeNums s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    simp only [strokeNums, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Free text and ink yield one dictionary each (no popup). -/
theorem slots_freeText_ink (m : Mark) (h : m.kind = .freeText ∨ m.kind = .ink) :
    m.slots = 1 := by
  rcases h with h | h <;> simp [Mark.slots, Mark.hasPopup, h]

/-- Printing a string object round-trips through the strict parser (M1's
`Spec.RoundTripCore.parseObject_print`, via `Spec.Write.serialize_roundtrip`'s hypotheses):
strings are always canonical, so every text string we write is read back exactly. -/
theorem string_canonical (bs : List UInt8) : (PdfObject.string bs.toByteArray).Canonical := rfl

/-- Every coordinate and colour number we write is canonical. -/
theorem coord_canonical (q : Rat) : (coord q).Canonical := decRound_canonical 3 q

/-! ### The numbering does not change the cap check (task 13.60)

`writeMarks` runs the cap check on the shape of the build (`buildShape`, no dictionary built),
`writeEdits` and `editCapProblem` on the page edits numbered from `0`, before the `firstNew`
pass: the check reads only each edit's page index, removed references and number of added
dictionaries (`editShape`, `capProblem_congr`), and neither whether the build succeeds, nor its
error, nor those shapes depend on the numbering (`buildAt_buildShape`, `buildAt_shape`,
`buildEditsAt_shape`). So the entry points are the build, the cap check and
the plan on `firstNew` as before (`writeMarks_eq`, `writeEdits_eq`, `editCapProblem_eq`). -/

/-- What the cap check reads of a page edit (rule A16): page index, removed references and the
number of added dictionaries. -/
def editShape (pe : Incremental.PageEdit) : Nat × List (Nat × Nat) × Nat :=
  (pe.index, pe.remove, pe.add.length)

/-- The page indices and dictionary counts of built pages. -/
def pagesShape (ms : Incremental.Marks) : List (Nat × Nat) :=
  ms.map fun x => (x.1, x.2.length)

/-- The cap step of a page edit depends only on its `editShape`. -/
theorem capStep_congr (limits : Limits) (doc : Doc.Doc) {pe₁ pe₂ : Incremental.PageEdit}
    (h : editShape pe₁ = editShape pe₂) : capStep limits doc pe₁ = capStep limits doc pe₂ := by
  obtain ⟨i₁, r₁, a₁⟩ := pe₁
  obtain ⟨i₂, r₂, a₂⟩ := pe₂
  simp only [editShape, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hl⟩ := h
  have he : a₁.isEmpty = a₂.isEmpty := by
    cases a₁ <;> cases a₂ <;> simp_all
  unfold capStep editCount
  simp only [he, hl]

/-- **The cap check depends only on the edits' shapes** (`editShape`). -/
theorem capProblem_congr (limits : Limits) (doc : Doc.Doc) :
    ∀ {es₁ es₂ : Incremental.Edits}, es₁.map editShape = es₂.map editShape →
      capProblem limits doc es₁ = capProblem limits doc es₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | pe₁ :: es₁, pe₂ :: es₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := capProblem_congr limits doc h.2
    rw [capProblem_eq, capProblem_eq] at ih ⊢
    simp only [List.findSome?_cons, capStep_congr limits doc h.1, ih]

/-- The edit shapes of add-only page edits are their pages' shapes. -/
theorem map_ofMarks_editShape (ms : Incremental.Marks) :
    (ms.map Incremental.PageEdit.ofMarks).map editShape =
      (pagesShape ms).map fun x => (x.1, [], x.2) := by
  simp [editShape, Incremental.PageEdit.ofMarks, pagesShape, Function.comp_def]

/-- The numbering does not change whether `buildPages` succeeds, its error, or its shape. -/
theorem buildPages_shape (doc : Doc.Doc) :
    ∀ (gs : List (Nat × List Mark)) (n₁ a₁ n₂ a₂ : Nat),
      (buildPages doc n₁ a₁ gs).map pagesShape = (buildPages doc n₂ a₂ gs).map pagesShape
  | [], _, _, _, _ => rfl
  | (p, ms) :: rest, n₁, a₁, n₂, a₂ => by
    have ih := buildPages_shape doc rest (n₁ + slotCount ms) (a₁ + ms.length)
      (n₂ + slotCount ms) (a₂ + ms.length)
    simp only [buildPages]
    cases pageRef doc p with
    | error e => rfl
    | ok r =>
      simp only
      cases h₁ : buildPages doc (n₁ + slotCount ms) (a₁ + ms.length) rest <;>
        cases h₂ : buildPages doc (n₂ + slotCount ms) (a₂ + ms.length) rest <;>
        simp_all [Except.map, pagesShape, pageDicts_length]

/-- **The numbering does not change `buildAt`'s outcome or shape.** -/
theorem buildAt_shape (doc : Doc.Doc) (b₁ b₂ : Nat) (marks : List Mark) :
    (buildAt doc b₁ marks).map (fun r => pagesShape r.1) =
      (buildAt doc b₂ marks).map (fun r => pagesShape r.1) := by
  unfold buildAt
  cases marks.findSome? Mark.invalid with
  | some _ => rfl
  | none =>
    simp only
    have hs := buildPages_shape doc (grouped marks) b₁
      (b₁ + slotCount ((grouped marks).flatMap Prod.snd)) b₂
      (b₂ + slotCount ((grouped marks).flatMap Prod.snd))
    revert hs
    generalize buildPages doc b₁ (b₁ + slotCount ((grouped marks).flatMap Prod.snd))
      (grouped marks) = x₁
    generalize buildPages doc b₂ (b₂ + slotCount ((grouped marks).flatMap Prod.snd))
      (grouped marks) = x₂
    intro hs
    cases x₁ <;> cases x₂ <;> simp_all [Except.map]

/-- `buildPages` without the dictionaries is `shapePages`. -/
theorem buildPages_shapePages (doc : Doc.Doc) :
    ∀ (gs : List (Nat × List Mark)) (n a : Nat),
      (buildPages doc n a gs).map pagesShape = shapePages doc gs
  | [], _, _ => rfl
  | (p, ms) :: rest, n, a => by
    have ih := buildPages_shapePages doc rest (n + slotCount ms) (a + ms.length)
    simp only [buildPages, shapePages]
    cases pageRef doc p with
    | error e => rfl
    | ok r =>
      simp only
      revert ih
      generalize buildPages doc (n + slotCount ms) (a + ms.length) rest = x
      generalize shapePages doc rest = y
      intro ih
      cases x <;> cases y <;> simp_all [Except.map, pagesShape, pageDicts_length]

/-- **`buildShape` is the shape of `buildAt`**, for every numbering. -/
theorem buildAt_buildShape (doc : Doc.Doc) (b : Nat) (marks : List Mark) :
    (buildAt doc b marks).map (fun r => pagesShape r.1) = buildShape doc marks := by
  unfold buildAt buildShape
  cases marks.findSome? Mark.invalid with
  | some _ => rfl
  | none =>
    simp only
    have hs := buildPages_shapePages doc (grouped marks) b
      (b + slotCount ((grouped marks).flatMap Prod.snd))
    revert hs
    generalize buildPages doc b (b + slotCount ((grouped marks).flatMap Prod.snd))
      (grouped marks) = x
    intro hs
    cases x <;> simp_all [Except.map]

/-- The cap check reads of `shapeEdits sh` what it reads of add-only edits of shape `sh`. -/
theorem shapeEdits_editShape (sh : List (Nat × Nat)) :
    (shapeEdits sh).map editShape = sh.map fun x => (x.1, [], x.2) := by
  simp [shapeEdits, editShape, Function.comp_def]

/-- **`writeMarks` is the build, the cap check and `writeAnnots` on the document** (task 13.60:
the definition checks the cap on the build's shape first, computes `firstNew` once, and runs on
the windowed document). -/
theorem writeMarks_eq (limits : Limits) (doc : Doc.Doc) (marks : List Mark) (ivSeed : ByteArray) :
    writeMarks limits doc marks ivSeed =
      match build doc marks with
      | .error e => .error e
      | .ok (ms, aux) =>
        match capProblem limits doc (ms.map Incremental.PageEdit.ofMarks) with
        | some _ => .error (.limitExceeded .objects)
        | none => Incremental.writeAnnots limits doc ms aux ivSeed := by
  unfold writeMarks
  rw [Doc.Doc.withWindow_eq]
  unfold writeMarksOn build
  dsimp only
  have hs := buildAt_buildShape doc (Incremental.firstNew doc) marks
  revert hs
  generalize buildShape doc marks = x₀
  generalize buildAt doc (Incremental.firstNew doc) marks = x₁
  intro hs
  cases x₀ with
  | error e =>
    cases x₁ with
    | error e' =>
      simp only [Except.map, Except.error.injEq] at hs
      subst hs
      rfl
    | ok r => simp [Except.map] at hs
  | ok sh =>
    cases x₁ with
    | error e' => simp [Except.map] at hs
    | ok r =>
      obtain ⟨ms, aux⟩ := r
      simp only [Except.map, Except.ok.injEq] at hs
      have hc : capProblem limits doc (shapeEdits sh) =
          capProblem limits doc (ms.map Incremental.PageEdit.ofMarks) :=
        capProblem_congr limits doc (by rw [shapeEdits_editShape, map_ofMarks_editShape, hs])
      simp only [hc]
      cases capProblem limits doc (ms.map Incremental.PageEdit.ofMarks) with
      | some _ => rfl
      | none =>
        simp only [Incremental.writeUpdateAt_eq]
        rfl

/-- `numbered` keeps the length. -/
theorem numbered_length {α : Type} : ∀ (n : Nat) (l : List α), (numbered n l).length = l.length
  | _, [] => rfl
  | n, _ :: l => by simp [numbered, numbered_length (n + 1) l]

/-- The superseding objects of a mark: success and error do not depend on the fresh popup
numbers or the appearance number. -/
theorem supDicts_shape (doc : Doc.Doc) (f₁ f₂ : List ((Nat × Nat) × Nat)) (s : SupMark)
    (a₁ a₂ : Nat) :
    (supDicts doc f₁ s a₁).map (fun _ => ()) = (supDicts doc f₂ s a₂).map (fun _ => ()) := by
  unfold supDicts
  cases pageRef doc s.mark.page with
  | error e => rfl
  | ok r =>
    simp only
    cases s.mark.kind <;> rfl

/-- `allSups`: success and error do not depend on the numbering. -/
theorem allSups_shape (doc : Doc.Doc) (f₁ f₂ : List ((Nat × Nat) × Nat)) :
    ∀ (ss : List SupMark) (a₁ a₂ : Nat),
      (allSups doc f₁ a₁ ss).map (fun _ => ()) = (allSups doc f₂ a₂ ss).map (fun _ => ())
  | [], _, _ => rfl
  | s :: ss, a₁, a₂ => by
    have h1 := supDicts_shape doc f₁ f₂ s a₁ a₂
    have h2 := allSups_shape doc f₁ f₂ ss (a₁ + 1) (a₂ + 1)
    simp only [allSups]
    revert h1 h2
    generalize supDicts doc f₁ s a₁ = x
    generalize supDicts doc f₂ s a₂ = y
    generalize allSups doc f₁ (a₁ + 1) ss = z
    generalize allSups doc f₂ (a₂ + 1) ss = w
    intro h1 h2
    cases x <;> cases y <;> cases z <;> cases w <;> simp_all [Except.map]

/-- `editPages`: success, error and the edits' shapes do not depend on the numbering. -/
theorem editPages_shape (doc : Doc.Doc) (e : EditSet) :
    ∀ (ps : List Nat) (n₁ a₁ n₂ a₂ : Nat),
      (editPages doc e n₁ a₁ ps).map (fun r => r.1.map editShape) =
        (editPages doc e n₂ a₂ ps).map (fun r => r.1.map editShape)
  | [], _, _, _, _ => rfl
  | p :: rest, n₁, a₁, n₂, a₂ => by
    simp only [editPages]
    cases pageRef doc p with
    | error err => rfl
    | ok r =>
      simp only
      have ih := editPages_shape doc e rest
        (n₁ + slotCount (e.adds.filter (·.page == p)) +
          (numbered (n₁ + slotCount (e.adds.filter (·.page == p)))
            (e.sups.filter fun s => s.mark.page == p && s.freshPopup)).length)
        (a₁ + (e.adds.filter (·.page == p)).length)
        (n₂ + slotCount (e.adds.filter (·.page == p)) +
          (numbered (n₂ + slotCount (e.adds.filter (·.page == p)))
            (e.sups.filter fun s => s.mark.page == p && s.freshPopup)).length)
        (a₂ + (e.adds.filter (·.page == p)).length)
      revert ih
      generalize editPages doc e (n₁ + slotCount (e.adds.filter (·.page == p)) +
          (numbered (n₁ + slotCount (e.adds.filter (·.page == p)))
            (e.sups.filter fun s => s.mark.page == p && s.freshPopup)).length)
        (a₁ + (e.adds.filter (·.page == p)).length) rest = x₁
      generalize editPages doc e (n₂ + slotCount (e.adds.filter (·.page == p)) +
          (numbered (n₂ + slotCount (e.adds.filter (·.page == p)))
            (e.sups.filter fun s => s.mark.page == p && s.freshPopup)).length)
        (a₂ + (e.adds.filter (·.page == p)).length) rest = x₂
      intro ih
      cases x₁ <;> cases x₂ <;>
        simp_all [Except.map, editShape, pageDicts_length, numbered_length]

/-- **The numbering does not change `buildEditsAt`'s outcome or edit shapes.** -/
theorem buildEditsAt_shape (doc : Doc.Doc) (b₁ b₂ : Nat) (e : EditSet) :
    (buildEditsAt doc b₁ e).map (fun r => r.1.map editShape) =
      (buildEditsAt doc b₂ e).map (fun r => r.1.map editShape) := by
  unfold buildEditsAt
  dsimp only
  cases (e.adds ++ e.sups.map (·.mark)).findSome? Mark.invalid with
  | some _ => rfl
  | none =>
    simp only
    generalize (e.pages.map fun p =>
      slotCount (e.adds.filter (·.page == p)) +
        (e.sups.filter fun s => s.mark.page == p && s.freshPopup).length).sum = nAnn
    have hs := editPages_shape doc e e.pages b₁ (b₁ + nAnn) b₂ (b₂ + nAnn)
    revert hs
    generalize editPages doc e b₁ (b₁ + nAnn) e.pages = x₁
    generalize editPages doc e b₂ (b₂ + nAnn) e.pages = x₂
    intro hs
    cases x₁ with
    | error err₁ =>
      cases x₂ with
      | error err₂ => simp_all [Except.map]
      | ok r₂ => simp [Except.map] at hs
    | ok r₁ =>
      cases x₂ with
      | error err₂ => simp [Except.map] at hs
      | ok r₂ =>
        obtain ⟨pes₁, fr₁⟩ := r₁
        obtain ⟨pes₂, fr₂⟩ := r₂
        simp only [Except.map, Except.ok.injEq] at hs
        simp only
        generalize ((e.pages.flatMap fun p => e.adds.filter (·.page == p)).map apOf).length = k
        have ha := allSups_shape doc fr₁ fr₂ e.sups (b₁ + nAnn + k) (b₂ + nAnn + k)
        revert ha
        generalize allSups doc fr₁ (b₁ + nAnn + k) e.sups = y₁
        generalize allSups doc fr₂ (b₂ + nAnn + k) e.sups = y₂
        intro ha
        cases y₁ <;> cases y₂ <;> simp_all [Except.map]

/-- **`editCapProblem` is the cap check of `buildEdits`** (task 13.60: the definition numbers
the edits from `0`, which costs no `firstNew` pass). -/
theorem editCapProblem_eq (limits : Limits) (doc : Doc.Doc) (e : EditSet) :
    editCapProblem limits doc e =
      match buildEdits doc e with
      | .error _ => none
      | .ok (pes, _, _) => capProblem limits doc pes := by
  unfold editCapProblem buildEdits
  have hs := buildEditsAt_shape doc 0 (Incremental.firstNew doc) e
  revert hs
  generalize buildEditsAt doc 0 e = x₀
  generalize buildEditsAt doc (Incremental.firstNew doc) e = x₁
  intro hs
  cases x₀ with
  | error _ =>
    cases x₁ with
    | error _ => rfl
    | ok _ => simp [Except.map] at hs
  | ok r₀ =>
    cases x₁ with
    | error _ => simp [Except.map] at hs
    | ok r₁ =>
      simp only [Except.map, Except.ok.injEq] at hs
      exact capProblem_congr limits doc hs

/-- **`writeEdits` is the build, the cap check and `writeUpdate` on the document** (task 13.60:
the definition checks the cap on the edits numbered from `0` first, computes `firstNew` once,
and runs on the windowed document). -/
theorem writeEdits_eq (limits : Limits) (doc : Doc.Doc) (e : EditSet) (ivSeed : ByteArray) :
    writeEdits limits doc e ivSeed =
      match buildEdits doc e with
      | .error err => .error err
      | .ok (pes, sups, aux) =>
        match capProblem limits doc pes with
        | some _ => .error (.limitExceeded .objects)
        | none => Incremental.writeUpdate limits doc pes sups aux ivSeed := by
  unfold writeEdits
  rw [Doc.Doc.withWindow_eq]
  unfold writeEdits.writeEditsOn buildEdits
  dsimp only
  have hs := buildEditsAt_shape doc 0 (Incremental.firstNew doc) e
  revert hs
  generalize buildEditsAt doc 0 e = x₀
  generalize buildEditsAt doc (Incremental.firstNew doc) e = x₁
  intro hs
  cases x₀ with
  | error err =>
    cases x₁ with
    | error err' =>
      simp only [Except.map, Except.error.injEq] at hs
      subst hs
      rfl
    | ok r => simp [Except.map] at hs
  | ok r₀ =>
    obtain ⟨pes0, sups0, aux0⟩ := r₀
    cases x₁ with
    | error err' => simp [Except.map] at hs
    | ok r =>
      obtain ⟨pes, sups, aux⟩ := r
      simp only [Except.map, Except.ok.injEq] at hs
      have hc : capProblem limits doc pes0 = capProblem limits doc pes :=
        capProblem_congr limits doc hs
      simp only [hc]
      cases capProblem limits doc pes with
      | some _ => rfl
      | none =>
        simp only [Incremental.writeUpdateAt_eq]

/-! ## Compile-time checks -/

section Tests

#guard textBytes "Hi there\n" == ascii "Hi there\n"
#guard textBytes "é" == [0xFE, 0xFF, 0x00, 0xE9]
#guard textBytes "a😀" == [0xFE, 0xFF, 0x00, 0x61, 0xD8, 0x3D, 0xDE, 0x00]
#guard Annot.textOf (textBytes "Grüße 😀 €") == "Grüße 😀 €".toList
-- every plain character reads back as itself (PDFDocEncoding = ASCII there)
#guard (List.range 128).all fun n =>
  !plainChar (Char.ofNat n) || Annot.textOf [UInt8.ofNat n] == [Char.ofNat n]
#guard decRound 3 (1 / 3) == ⟨333, 3⟩
#guard decRound 4 (152 / 255) == ⟨5961, 4⟩
#guard decRound 3 100 == ⟨100, 0⟩
#guard decFloor 3 (-1 / 3) == ⟨-334, 3⟩ && decCeil 3 (1 / 3) == ⟨334, 3⟩
#guard (Quad.ofBox 1 2 3 4).points == [1, 4, 3, 4, 1, 2, 3, 2]
#guard Annot.quadsOf (Quad.ofBox 1 2 3 4).points == [(Quad.ofBox 1 2 3 4).toAnnot]
/-- A test note on page `p`. -/
private def tnote (p i : Nat) : Mark :=
  { page := p, kind := .note, quads := [], rect := ⟨0, 0, 1, 1⟩, color := (1, 1, 0), id := i,
    date := "" }

#guard pageOrder [tnote 2 1, tnote 0 2, tnote 2 3] == [2, 0]
#guard (grouped [tnote 2 1, tnote 0 2, tnote 2 3]).map (fun g => (g.1, g.2.map (·.id))) ==
  [(2, [1, 3]), (0, [2])]
#guard op [coord 1.5, coord 2] "m" == ascii "1.5 2. m\n"
#guard dedup [3, 1, 3, 2, 1] == [3, 1, 2]
#guard popupNm { tnote 0 4 with commentId := some 9 } == "safepdf-mark-4-popup-9"
#guard popupNm (tnote 0 4) == "safepdf-mark-4-popup"
#guard removeMark 1 (5, 0) (some (6, 0)) == [(1, 5, 0), (1, 6, 0)]
-- Free text: Helvetica widths (H 722, i 222, space 278, `·` 278 for ✓), 2 lines of 1.35 × 12.
#guard freeTextBox 100 700 12 "Hi ✓\nAB" == ⟨100, 3318 / 5, 122, 700⟩
#guard drawnChar '✓' == '·' && drawnChar 'é' == 'é' && drawnChar '€' == '€'
#guard textLines "a\r\nb" == [['a'], ['b']]
#guard daBytes { tnote 0 1 with kind := .freeText, color := (1, 0, 0), fontSize := 12 } ==
  ascii "/Helv 12. Tf 1. 0. 0. rg"
-- Ink: the box grows by the line width; a one-point stroke is a dot; `/R0 gs` below opacity 1.
#guard inkBox [[(10, 10), (20, 30)], [(5, 5)]] 3 == some ⟨2, 2, 23, 33⟩
#guard inkBox [] 3 == none
#guard strokePath [(5, 5)] == ascii "5. 5. m\n5. 5. l\n"
/-- A test ink mark. -/
private def tink : Mark :=
  { tnote 0 1 with kind := .ink, color := (0, 0, 1), opacity := 1 / 2,
                   strokes := [[(10, 10), (20, 30)]], lineWidth := 3 }

#guard inkContent tink ==
  ascii "3. w\n1 J\n1 j\n0. 0. 1. RG\n/R0 gs\n10. 10. m\n20. 30. l\nS\n"
#guard (Mark.invalid { tnote 0 1 with kind := .ink }).isSome &&
  (Mark.invalid { tnote 0 1 with kind := .ink, strokes := [[]] }).isSome &&
  (Mark.invalid { tnote 0 1 with kind := .ink, strokes := [[(1, 1)]] }).isNone

end Tests

end SafePdf.Core.Write.Annots
