import SafePdf.Core.Parse
import SafePdf.Core.Doc
import SafePdf.Core.Doc.Nav
import SafePdf.Core.Font.Encoding
import SafePdf.Core.Font.CMap
import SafePdf.Core.Text
import SafePdf.Core.Annot
import SafePdf.Core.Raster.Geom
import SafePdf.Core.Raster.Glyph
import SafePdf.Core.Sig.Verify
import SafePdf.Shell.Read

/-!
# `safe-pdf-core`: the public library API (task 8.4; Plan.md §6 Phase 8, §4, §10)

Plan.md §6 Phase 8: "Package: library API (`safe-pdf-core`) + minimal GUI. The core as a
library is the real deliverable — e.g. as a drop-in verified backend for a Zotero-class
reference manager (annotation anchoring, text indexing: exactly C2/C3/C6)." This module is
that API: a small, **pure** facade over the verified core (`SafePdf.Core.*`), with one
optional `IO` helper (`openFile`). It adds no new algorithms; every function delegates to the
core entry points the viewer and the inspector use, and its docstring names the guarantees
it inherits. `docs/api.md` is the user guide (Lake `require`, examples, stability, limits).

| Function | Delegates to | Guarantees |
|---|---|---|
| `openBytes`, `openFile` | `SafePdf.parseWith`, `Core.Doc.ofSession` | S1 totality, S3 limits, S7 strict/repair flag (`openBytes_strict`) |
| `Document.pageCount`, `pageInfo` | `Core.Doc.Doc.pages`, `Core.Doc.Nav.pageLabel` (through the document's label index, `Document.pageLabel_eq`) | total page access (Phase 4); CropBox ⊆ MediaBox |
| `pageText` | `Core.Annot.extractDocPageAnnots` / `Core.Text.extractDocPage` | C6 extracted = displayed, C3 text ↔ position (`glyph_provenance`, `glyph_codes`, `pageText_glyphs`) |
| `renderPage` | `Core.Raster.Glyph.renderDocPage` | total, bounded (`Limits`), RGBA shape (`renderPage_size`) |
| `optionalContent`, `ocState` | `Core.Doc.OptionalContent.read`, `stateOf` | total, bounded (`Limits.maxOCGroups`, `maxOCDepth`); no `/OCProperties` → nothing hidden (`isVisible_inactive`, `Run.runOps_oc_visible`) |
| `outline`, `pageLinks`, `pageAnnotations` | `Core.Doc.Nav.outline`, `Nav.targetOfC` (= `Nav.targetOf`), `/Annots` | cycle-safe walks (`outline_bounded`); `outline_eq`, `pageAnnotations_eq` |
| `toScreen`, `toPage` | `Core.Raster.Geom.toScreenView`/`toPageView` | C2 round trips (`toPage_toScreen`, `toScreen_toPage`) |
| `verifySignatures` | `Core.Sig.Verify.verifySignatures` (task 14.8) | pure, anchors and time as data (S4); valid ⇒ every check passed (`Sig.Verify.summary_valid`, `verifySignatures_valid`); revocation never checked |

Every per-page call runs with a **fresh** decoded-bytes budget (`Filter.Budget.init`, as the
viewer and the inspector's views do), so pages are independent and a call's cost is bounded
by `Limits` alone. Results are plain data (`Rat` coordinates in PDF page space, `String`s in
Unicode, RGBA bytes); the core types stay reachable (`Document.doc`, `PageText.core`) for
callers that want to apply the core theorems directly.

Unverified-shell rules do not apply here: this file follows the `Core/` rules (no `IO`
except `openFile`, no `partial`, no `!` indexing, no `sorry`).
-/

namespace SafePdf.Api

open SafePdf.Core
open SafePdf.Core.Raster (Geom.Pt Geom.Box)

/-! ## Basic types -/

/-- A point in PDF page space (or screen space), exact rational coordinates. -/
abbrev Pt := Raster.Geom.Pt

/-- An axis-aligned rectangle `[llx lly urx ury]` over ℚ. -/
abbrev Box := Raster.Geom.Box

/-- A clockwise rotation by a multiple of 90°. -/
abbrev Rotation := Doc.Rotation

/-- A rendered page: width and height in pixels and `4 · w · h` RGBA bytes, row-major, top row
first, non-premultiplied, opaque white background (`renderPage_size`). -/
abbrev Image := Raster.Clip.Image

/-- Resource limits (Plan.md §4 S3); `{}` is `Limits.default`. -/
abbrev Limits := SafePdf.Limits

/-- Errors of the API. -/
inductive Error where
  /-- An error of the core (malformed input, limit exceeded, unsupported feature, reference
  cycle, undecryptable file). -/
  | pdf (e : SafePdf.Error)
  /-- Strict mode (`OpenOptions.allowRepair := false`) and the strict path failed with the
  non-final error `strict` (damaged cross-reference data, Plan.md §4 S7): the repair path
  was not run (task 12.1). -/
  | repairRefused (strict : SafePdf.Error)
  /-- A page index past the end of the document (`count` pages). -/
  | pageOutOfRange (index count : Nat)
  /-- A zoom that is not positive. -/
  | badZoom (zoom : Rat)
  deriving Repr, Inhabited

/-- A one-line English description of a core error. -/
def pdfMessage : SafePdf.Error → String
  | .malformed off msg => s!"malformed input at byte {off}: {msg}"
  | .limitExceeded k => s!"resource limit exceeded: {reprStr k}"
  | .unsupported what => s!"unsupported: {what}"
  | .cycle off what => s!"reference cycle at byte {off}: {what}"
  | .encryption what => s!"encryption: {what}"

/-- A one-line English description of an error. -/
def Error.message : Error → String
  | .pdf e => pdfMessage e
  | .repairRefused e =>
    s!"the file does not open strictly and repair is off (strict mode): {pdfMessage e}"
  | .pageOutOfRange i n => s!"page index {i} out of range (the document has {n} pages)"
  | .badZoom z => s!"zoom must be positive (got {z})"

instance : ToString Error := ⟨Error.message⟩

/-! ## Text strings -/

/-- The PDFDocEncoding text of one byte (Annex D, through the glyph list): tab, line feed and
carriage return are kept, other undefined bytes become U+FFFD. -/
def pdfDocPiece (b : UInt8) : String :=
  if b == 9 || b == 10 || b == 13 then String.singleton (Char.ofNat b.toNat)
  else match (Font.pdfDocEncoding.glyph b.toNat).bind Font.glyphToUnicode with
    | some s => s
    | none => String.singleton Font.CMap.replacement

/-- Decode a PDF text string (ISO 32000-2 §7.9.2.2): UTF-16BE after the `FE FF` byte-order
mark, UTF-8 after `EF BB BF` (PDF 2.0), otherwise PDFDocEncoding (Annex D) through the glyph
list; tab, line feed and carriage return are kept, other undefined bytes become U+FFFD. -/
def textString (bs : List UInt8) : String :=
  match bs with
  | 0xFE :: 0xFF :: rest => Font.CMap.ofUtf16 rest
  | 0xEF :: 0xBB :: 0xBF :: rest =>
    match String.fromUTF8? ⟨rest.toArray⟩ with
    | some s => s
    | none => pdfDoc rest
  | _ => pdfDoc bs
where
  /-- PDFDocEncoding, byte by byte. -/
  pdfDoc (bs : List UInt8) : String := String.join (bs.map pdfDocPiece)

/-- `textString` of a packed string payload (task 13.67c): specified as
`textString (byteList a)`, compiled as `textStringOfImpl` (`textStringOf_eq_impl`), which reads
the array by index and appends to one `String`, without a byte list or a list of pieces. -/
def textStringOf (a : ByteArray) : String := textString (byteList a)

/-- PDFDocEncoding of `a[i], a[i+1], …` appended to `acc`. -/
def pdfDocGo (a : ByteArray) (i : Nat) (acc : String) : String :=
  if h : i < a.size then pdfDocGo a (i + 1) (acc ++ pdfDocPiece a[i]) else acc
termination_by a.size - i

/-- `pdfDocGo` appends `textString.pdfDoc` of the bytes from `i` on. -/
theorem pdfDocGo_eq (a : ByteArray) (i : Nat) (acc : String) :
    pdfDocGo a i acc = acc ++ textString.pdfDoc ((byteList a).drop i) := by
  fun_induction pdfDocGo a i acc with
  | case1 i acc h ih =>
    rw [ih, byteList_drop a i h]
    simp [textString.pdfDoc, String.join_cons, String.append_assoc]
  | case2 i acc h =>
    rw [List.drop_of_length_le (by simp; omega)]
    simp [textString.pdfDoc]

/-- UTF-16BE decoding (`CMap.utf16`) of `a[i], a[i+1], …` pushed onto `acc`. -/
def utf16Go (a : ByteArray) (i : Nat) (acc : String) : String :=
  if h : i + 1 < a.size then
    let u := a[i].toNat * 256 + a[i + 1].toNat
    if 0xD800 ≤ u ∧ u ≤ 0xDBFF then
      if h2 : i + 3 < a.size then
        let u2 := a[i + 2].toNat * 256 + a[i + 3].toNat
        if 0xDC00 ≤ u2 ∧ u2 ≤ 0xDFFF then
          utf16Go a (i + 4) (acc.push (Char.ofNat (0x10000 + (u - 0xD800) * 1024 + (u2 - 0xDC00))))
        else utf16Go a (i + 2) (acc.push Font.CMap.replacement)
      else utf16Go a (i + 2) (acc.push Font.CMap.replacement)
    else if 0xDC00 ≤ u ∧ u ≤ 0xDFFF then utf16Go a (i + 2) (acc.push Font.CMap.replacement)
    else utf16Go a (i + 2) (acc.push (Char.ofNat u))
  else if h1 : i < a.size then acc.push (Char.ofNat a[i].toNat)
  else acc
termination_by a.size - i

/-- Two bytes from index `i` on. -/
theorem byteList_drop_two (a : ByteArray) (i : Nat) (h : i + 1 < a.size) :
    (byteList a).drop i = a[i] :: a[i + 1] :: (byteList a).drop (i + 2) := by
  rw [byteList_drop a i (by omega), byteList_drop a (i + 1) h]

open Font.CMap in
/-- `utf16` of a high surrogate followed by a low one. -/
theorem utf16_pair (h l h2 l2 : UInt8) (rest : List UInt8)
    (hu : 0xD800 ≤ h.toNat * 256 + l.toNat ∧ h.toNat * 256 + l.toNat ≤ 0xDBFF)
    (hu2 : 0xDC00 ≤ h2.toNat * 256 + l2.toNat ∧ h2.toNat * 256 + l2.toNat ≤ 0xDFFF) :
    utf16 (h :: l :: h2 :: l2 :: rest) =
      Char.ofNat (0x10000 + (h.toNat * 256 + l.toNat - 0xD800) * 1024 +
        (h2.toNat * 256 + l2.toNat - 0xDC00)) :: utf16 rest := by
  rw [utf16]; simp [hu, hu2]

open Font.CMap in
/-- `utf16` of a high surrogate not followed by a low one. -/
theorem utf16_high_bad (h l h2 l2 : UInt8) (rest : List UInt8)
    (hu : 0xD800 ≤ h.toNat * 256 + l.toNat ∧ h.toNat * 256 + l.toNat ≤ 0xDBFF)
    (hu2 : ¬(0xDC00 ≤ h2.toNat * 256 + l2.toNat ∧ h2.toNat * 256 + l2.toNat ≤ 0xDFFF)) :
    utf16 (h :: l :: h2 :: l2 :: rest) = replacement :: utf16 (h2 :: l2 :: rest) := by
  rw [utf16]; simp [hu, hu2]

open Font.CMap in
/-- `utf16` of a high surrogate at the end. -/
theorem utf16_high_end (h l : UInt8) (rest : List UInt8)
    (hu : 0xD800 ≤ h.toNat * 256 + l.toNat ∧ h.toNat * 256 + l.toNat ≤ 0xDBFF)
    (hr : rest.length < 2) :
    utf16 (h :: l :: rest) = replacement :: utf16 rest := by
  match rest, hr with
  | [], _ =>
    conv => lhs; unfold utf16
    simp [hu, utf16]
  | [x], _ =>
    conv => lhs; unfold utf16
    simp [hu, utf16]

open Font.CMap in
/-- `utf16` of a unit that is not a high surrogate. -/
theorem utf16_unit (h l : UInt8) (rest : List UInt8)
    (hu : ¬(0xD800 ≤ h.toNat * 256 + l.toNat ∧ h.toNat * 256 + l.toNat ≤ 0xDBFF)) :
    utf16 (h :: l :: rest) =
      (if 0xDC00 ≤ h.toNat * 256 + l.toNat ∧ h.toNat * 256 + l.toNat ≤ 0xDFFF then replacement
       else Char.ofNat (h.toNat * 256 + l.toNat)) :: utf16 rest := by
  conv => lhs; unfold utf16
  simp only [hu, ite_false]
  split <;> rfl

/-- `utf16Go` pushes `CMap.utf16` of the bytes from `i` on. -/
theorem utf16Go_eq (a : ByteArray) (i : Nat) (acc : String) :
    (utf16Go a i acc).toList = acc.toList ++ Font.CMap.utf16 ((byteList a).drop i) := by
  fun_induction utf16Go a i acc with
  | case1 i acc h u hu h2 u2 hu2 ih =>
    rw [ih, byteList_drop_two a i h, byteList_drop_two a (i + 2) (by omega),
      utf16_pair _ _ _ _ _ hu hu2]
    simp [String.toList_push, u, u2]
  | case2 i acc h u hu h2 u2 hu2 ih =>
    rw [ih, byteList_drop_two a i h, byteList_drop_two a (i + 2) (by omega),
      utf16_high_bad _ _ _ _ _ hu hu2]
    simp [String.toList_push]
  | case3 i acc h u hu h2 ih =>
    rw [ih, byteList_drop_two a i h, utf16_high_end _ _ _ hu (by simp; omega)]
    simp [String.toList_push]
  | case4 i acc h u hu hl ih =>
    rw [ih, byteList_drop_two a i h, utf16_unit _ _ _ hu]
    simp [String.toList_push, u, hl]
  | case5 i acc h u hu hl ih =>
    rw [ih, byteList_drop_two a i h, utf16_unit _ _ _ hu]
    simp [String.toList_push, u, hl]
  | case6 i acc h h1 =>
    rw [byteList_drop a i h1, List.drop_of_length_le (l := byteList a) (by simp; omega)]
    simp [Font.CMap.utf16, String.toList_push]
  | case7 i acc h h1 =>
    rw [List.drop_of_length_le (by simp; omega)]
    simp [Font.CMap.utf16]

/-- Whether byte `i` exists and is `b`. -/
def byteIs (a : ByteArray) (i : Nat) (b : UInt8) : Bool :=
  if h : i < a.size then a[i] == b else false

/-- `byteIs` reads the byte list. -/
theorem byteIs_eq (a : ByteArray) (i : Nat) (b : UInt8) :
    byteIs a i b = ((byteList a)[i]? == some b) := by
  unfold byteIs
  by_cases h : i < a.size
  · have hi : i < (byteList a).length := by simpa using h
    rw [List.getElem?_eq_getElem hi]
    simp only [h, ↓reduceDIte]
    simp [byteList]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [h, ↓reduceDIte]
    rfl

/-- The extract of a suffix is the packing of the dropped byte list. -/
theorem extract_eq_drop (a : ByteArray) (i : Nat) :
    a.extract i a.size = ⟨((byteList a).drop i).toArray⟩ := by
  apply ByteArray.ext
  simp [ByteArray.data_extract, byteList]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

/-- `textStringOf` by index: the byte-order marks tested in place, then `utf16Go`, a
UTF-8 check of the extracted rest, or `pdfDocGo`. -/
def textStringOfImpl (a : ByteArray) : String :=
  if byteIs a 0 0xFE && byteIs a 1 0xFF then utf16Go a 2 ""
  else if byteIs a 0 0xEF && byteIs a 1 0xBB && byteIs a 2 0xBF then
    match String.fromUTF8? (a.extract 3 a.size) with
    | some s => s
    | none => pdfDocGo a 3 ""
  else pdfDocGo a 0 ""

/-- **The compiler runs `textStringOfImpl` for `textStringOf`.** -/
@[csimp] theorem textStringOf_eq_impl : @textStringOf = @textStringOfImpl := by
  funext a
  have hu : utf16Go a 2 "" = Font.CMap.ofUtf16 ((byteList a).drop 2) := by
    apply String.toList_injective
    rw [utf16Go_eq]; simp [Font.CMap.ofUtf16]
  unfold textStringOf textStringOfImpl
  simp only [byteIs_eq, hu, pdfDocGo_eq, extract_eq_drop, String.empty_append]
  generalize byteList a = l
  match l with
  | [] => simp [textString]
  | [x] => simp [textString]
  | [x, y] =>
    by_cases hx : x = 0xFE <;> by_cases hy : y = 0xFF <;> simp_all [textString]
  | x :: y :: z :: rest =>
    by_cases hx : x = 0xFE <;> by_cases hy : y = 0xFF <;> simp_all [textString]
    split
    · simp_all
    · simp_all
    · rename_i hne
      have : ¬((x = 239 ∧ y = 187) ∧ z = 191) := by
        rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact hne rest rfl
      simp only [this, ite_false]



/-! ## Opening -/

/-- Options for opening a document. -/
structure OpenOptions where
  /-- Resource limits for parsing and every later call on the document. -/
  limits : Limits := {}
  /-- Accept files that open only through the repair path (Plan.md §5.4). `false`: strict
  mode, the repair path never runs and a file whose strict open fails with a non-final error
  is rejected with `Error.repairRefused` (task 12.1, `openBytes_strict_no_repair`). -/
  allowRepair : Bool := true

/-- An opened document. -/
structure Document where
  /-- The limits every call on this document runs under. -/
  limits : Limits
  /-- The parse result (header, opened cross-reference structure, session). -/
  parsed : SafePdf.Document
  /-- The page tree, flattened (`Core.Doc.Doc`). -/
  doc : Doc.Doc
  /-- The page-label index (task 13.33), built on the first `pageInfo` and reused by every
  later one: the `/PageLabels` tree is walked once per document, not once per page, and the
  range of every page is found in one sweep (`Core.Doc.Nav.LabelIdx`). -/
  labels : Thunk Doc.Nav.LabelIdx
  /-- The index is that of the document's label table. -/
  hlabels : labels.get.table = Doc.Nav.labelTable doc limits

/-- **Open a PDF from its bytes.** Size check (`Limits.maxInputBytes`), header, strict xref
chain else the repair path (`SafePdf.parseWith`), decryption (empty user password), page
tree (`Core.Doc.ofSession`, in the same decoded-bytes budget as the open). Pure and total:
every input gives a document or an `Error`, within `limits` (S1, S3). Cyclic files are
rejected, never repaired (`Error.pdf (.cycle …)`). In strict mode (`allowRepair := false`)
the repair path is skipped, not run and then rejected (`SafePdf.parseLogged`, task 12.1). -/
def openBytes (bytes : ByteArray) (o : OpenOptions := {}) : Except Error Document :=
  match SafePdf.parseLogged o.limits bytes o.allowRepair with
  | (.error e, log) => .error (if log.refused then .repairRefused e else .pdf e)
  | (.ok d, _) =>
    match (Doc.ofSession d.session o.limits).1 with
    | .error e => .error (.pdf e)
    | .ok doc => .ok ⟨o.limits, d, doc,
        Thunk.mk fun _ => Doc.Nav.LabelIdx.of (Doc.Nav.labelTable doc o.limits) doc.pages.size,
        by rw [thunk_get_mk]; rfl⟩

/-- **Open a PDF file** (the only `IO` in this module): the capped read `Shell.Read.readFile`
(at most `Limits.maxInputBytes + 1` bytes through a handle, so a file that grows while it is
read is still rejected; a file already larger is rejected before reading, task 12.1), then
`openBytes`. File-system errors are thrown as `IO` errors. -/
def openFile (path : System.FilePath) (o : OpenOptions := {}) : IO (Except Error Document) := do
  match ← Shell.Read.readFile path o.limits.maxInputBytes .inputBytes with
  | .error e => return .error (.pdf e)
  | .ok bytes => return openBytes bytes o

namespace Document

/-- Number of pages (the page-tree walk's leaves, `Core.Doc.Doc.pageCount`). -/
def pageCount (d : Document) : Nat := d.doc.pageCount

/-- `true` iff the file was opened by the repair path (Plan.md §4 S7). -/
def repaired (d : Document) : Bool := d.parsed.repaired

/-- `true` iff the trailer has `/Encrypt` (the document was decrypted with the empty user
password). -/
def encrypted (d : Document) : Bool := d.parsed.encrypted

/-- `(major, minor)` of the `%PDF-` header, if it parses. -/
def version (d : Document) : Option (Nat × Nat) := d.parsed.version

/-- The core page at index `i`, or `Error.pageOutOfRange`. -/
def page (d : Document) (i : Nat) : Except Error Doc.Page :=
  if h : i < d.doc.pages.size then .ok d.doc.pages[i] else .error (.pageOutOfRange i d.pageCount)

/-- The raw label of page `i` through the document's label index (`pageLabel_eq`). -/
def pageLabel (d : Document) (i : Nat) : List UInt8 := d.labels.get.label i

/-- **The indexed label is `Core.Doc.Nav.pageLabel`** (task 13.33). -/
theorem pageLabel_eq (d : Document) (i : Nat) :
    d.pageLabel i = Doc.Nav.pageLabel d.doc d.limits i := by
  unfold pageLabel Doc.Nav.pageLabel
  rw [Doc.Nav.LabelIdx.label_eq, d.hlabels]

end Document

/-- **Strict mode (S7)**: a document opened with `allowRepair := false` was not repaired. -/
theorem openBytes_strict {bytes : ByteArray} {o : OpenOptions} {d : Document}
    (hs : o.allowRepair = false) (h : openBytes bytes o = .ok d) : d.repaired = false := by
  have hr := (SafePdf.parseLogged_strictOnly o.limits bytes).2
  unfold openBytes at h
  rw [hs] at h
  rcases hp : SafePdf.parseLogged o.limits bytes false with ⟨r, log⟩
  rw [hp] at h hr
  rcases r with e | p
  · cases h
  · simp only at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      exact hr p rfl

/-- **True strict mode** (task 12.1, M12 "a strict-only open records zero repair attempts"):
with `allowRepair := false`, the parse `openBytes` runs (`SafePdf.parseLogged`) runs the
repair path zero times. -/
theorem openBytes_strict_no_repair {bytes : ByteArray} {o : OpenOptions}
    (hs : o.allowRepair = false) : (SafePdf.parseLogged o.limits bytes o.allowRepair).2.attempts = 0 := by
  rw [hs]
  exact (SafePdf.parseLogged_strictOnly o.limits bytes).1

/-- **The document's content source fetches without touching its budget** (task 13.33):
`Text.docSource` is `Content.Source.PureFetch`, so the content runner's per-frame cache of
category dictionaries given by reference reads exactly what `Content.Run.resEntry` reads
(`Content.Run.resEntryF_eq`; with the per-page form cache: `FormCache.source_pureFetch`). -/
theorem docSource_pureFetch (limits : Limits) (doc : Doc.Doc) :
    (Text.docSource limits doc).PureFetch :=
  fun _ _ _ _ => rfl

/-! ## Pages -/

/-- What a page looks like before rendering. -/
structure PageInfo where
  /-- 0-based index. -/
  index : Nat
  /-- The page label (`/PageLabels`, §12.4.2), or the 1-based page number as text when the
  document has none for this page. -/
  label : String
  /-- Effective MediaBox (inherited; US Letter when missing). -/
  mediaBox : Box
  /-- Effective CropBox, inside the MediaBox: the visible region, the box `renderPage`,
  `toScreen` and `toPage` use. -/
  cropBox : Box
  /-- Effective `/Rotate`. -/
  rotation : Rotation
  /-- Width and height in points of the displayed CropBox (swapped for 90°/270°). -/
  size : Rat × Rat
  deriving Repr

/-- **Page information** of page `i` (0-based): boxes, rotation, label. Total page access
(Plan.md §6 Phase 4; `Core.Doc.cropBox_sub_media`: CropBox ⊆ MediaBox). The label walk is
cycle-safe (`Core.Doc.Nav.labelTable_nodup`) and runs once per document: the label comes
from the document's label index (`Document.pageLabel_eq`: it is `Core.Doc.Nav.pageLabel`). -/
def pageInfo (d : Document) (i : Nat) : Except Error PageInfo := do
  let p ← d.page i
  let lbl := d.pageLabel i
  let crop := Raster.Geom.Box.ofRect p.cropBox
  return { index := i
           label := if lbl.isEmpty then toString (i + 1) else textString lbl
           mediaBox := Raster.Geom.Box.ofRect p.mediaBox
           cropBox := crop
           rotation := p.rotate
           size := Raster.Geom.screenSize 1 p.rotate crop }

/-! ## Coordinates (C2) -/

/-- **Page space → screen space** for page `info` shown at `zoom` pixels per point with an
extra clockwise `rot` (added to the page's `/Rotate`): screen origin at the top-left of the
rendered image, `y` downward. Exactly the transform `renderPage` draws with
(`Core.Raster.Glyph.renderPage`: `viewMatrix zoom (rotAdd page.rotate rot) cropBox`). -/
def toScreen (info : PageInfo) (zoom : Rat) (rot : Rotation) (p : Pt) : Pt :=
  Raster.Geom.toScreenView zoom info.rotation rot info.cropBox p

/-- **Screen space → page space**, the inverse of `toScreen` (C2). Use it to anchor a click,
a selection or an annotation drawn on the image in page coordinates, independent of zoom
and rotation. -/
def toPage (info : PageInfo) (zoom : Rat) (rot : Rotation) (q : Pt) : Pt :=
  Raster.Geom.toPageView zoom info.rotation rot info.cropBox q

/-- **C2 (page → screen → page)** over the API's types: for every positive zoom and every
rotation, `toPage ∘ toScreen = id` (`Core.Raster.Geom.toPageView_toScreenView`). -/
theorem toPage_toScreen (info : PageInfo) {zoom : Rat} (hz : 0 < zoom) (rot : Rotation) (p : Pt) :
    toPage info zoom rot (toScreen info zoom rot p) = p :=
  Raster.Geom.toPageView_toScreenView hz _ _ _ p

/-- **C2 (screen → page → screen)**: `toScreen ∘ toPage = id`. -/
theorem toScreen_toPage (info : PageInfo) {zoom : Rat} (hz : 0 < zoom) (rot : Rotation) (q : Pt) :
    toScreen info zoom rot (toPage info zoom rot q) = q :=
  Raster.Geom.toScreenView_toPageView hz _ _ _ q

/-- `toScreen` is the renderer's view matrix (`Core.Raster.Geom.viewMatrix`) of the combined
rotation on the CropBox. -/
theorem toScreen_eq (info : PageInfo) (zoom : Rat) (rot : Rotation) (p : Pt) :
    toScreen info zoom rot p =
      (Raster.Geom.viewMatrix zoom (Raster.Geom.rotAdd info.rotation rot) info.cropBox).apply p :=
  rfl

/-! ## Text (C3, C6) -/

/-- One extracted glyph. -/
structure Glyph where
  /-- Unicode text (normalised: ligatures decomposed; U+FFFD when the font has no mapping). -/
  text : String
  /-- Origin on the baseline, page space. -/
  origin : Pt
  /-- Page-space box: the advance along the baseline, 0.2 em below to 0.8 em above it, in the
  glyph's direction, made axis-aligned (the viewer's selection boxes). -/
  box : Box
  /-- Page-space font size. -/
  fontSize : Rat
  /-- Baseline direction in quarter turns (0 left-to-right, 1 upwards, 2 upside down,
  3 downwards). -/
  dir : Nat
  /-- Whether the glyph paints (not text render mode 3/7, e.g. an OCR layer). -/
  visible : Bool
  /-- Provenance: index of the `glyphRun` item in the page's display list (C3). -/
  item : Nat
  /-- Provenance: index of the glyph within that run (C3). -/
  seq : Nat
  deriving Repr, Inhabited

/-- A `Fixed` as an exact rational. -/
def fr (x : Content.Fixed) : Rat := Raster.Geom.Fixed.toRat x

/-- Page coordinates of a point given in a baseline direction's frame (inverse of
`Text.rotFrame`). -/
def unFrame (dir : Nat) (u v : Rat) : Rat × Rat :=
  match dir with
  | 1 => (-v, u)
  | 2 => (-u, -v)
  | 3 => (v, -u)
  | _ => (u, v)

/-- The page-space box of a core glyph (see `Glyph.box`). -/
def glyphBox (g : Text.Glyph) : Box :=
  let u0 := fr g.u
  let u1 := fr g.uEnd
  let v := fr g.v
  let s0 := fr g.fontSize
  let s := if s0 < 0 then -s0 else s0
  let (x0, y0) := unFrame g.dir (min u0 u1) (v - s / 5)
  let (x1, y1) := unFrame g.dir (max u0 u1) (v + 4 * s / 5)
  ⟨min x0 x1, min y0 y1, max x0 x1, max y0 y1⟩

/-- The API view of a core glyph. -/
def Glyph.ofCore (g : Text.Glyph) : Glyph where
  text := g.text
  origin := ⟨fr g.x, fr g.y⟩
  box := glyphBox g
  fontSize := fr g.fontSize
  dir := g.dir
  visible := g.visible
  item := g.item
  seq := g.seq

/-- The smallest box containing both. -/
def Box.union (a b : Box) : Box :=
  ⟨min a.llx b.llx, min a.lly b.lly, max a.urx b.urx, max a.ury b.ury⟩

/-- A line of text in reading order. -/
structure TextLine where
  /-- The line's text (word gaps as spaces, overprinted duplicates dropped). -/
  text : String
  /-- Union of its glyph boxes. -/
  box : Box
  /-- Its glyphs, left to right in the line's direction (`Text.lineOrder`). -/
  glyphs : Array Glyph
  deriving Repr, Inhabited

/-- The text of a page. -/
structure PageText where
  /-- The page text in reading order (lines separated by `\n`, paragraphs by a blank line). -/
  text : String
  /-- Lines in reading order. -/
  lines : Array TextLine
  /-- All glyphs in content-stream order (`core.glyphs`, converted). -/
  glyphs : Array Glyph
  /-- The core result (fonts, display list, glyphs): the objects the C3/C6 theorems are
  stated over. -/
  core : Text.PageText

/-- Options for `pageText`. -/
structure TextOptions where
  /-- Layout parameters of the reading-order heuristic (tested, not proved). -/
  layout : Text.Options := {}
  /-- Include the text of annotation appearances (FreeText, form fields …), as the viewer
  and the inspector's text view do. `false`: page content only. -/
  withAnnots : Bool := true
  /-- Optional content visibility state (task 9.r11a; e.g. a layers panel's): content of the
  groups it turns OFF is not extracted. `none`: the document's default configuration
  (`ocState`). -/
  oc : Option Doc.OptionalContent.State := none

/-- The API view of a core page text. -/
def PageText.ofCore (o : Text.Options) (pt : Text.PageText) : PageText where
  text := pt.text
  lines := pt.lines.map fun l =>
    let gs := (Text.lineOrder o l).toArray.map Glyph.ofCore
    let box := match gs[0]? with
      | some g0 => gs.foldl (fun b g => Box.union b g.box) g0.box
      | none => ⟨0, 0, 0, 0⟩
    { text := Text.lineText o l, box, glyphs := gs }
  glyphs := pt.glyphs.toArray.map Glyph.ofCore
  core := pt

/-- The core text extraction behind `pageText`. -/
def pageTextCore (d : Document) (i : Nat) (o : TextOptions := {}) : Except Error Text.PageText := do
  let p ← d.page i
  let b := Filter.Budget.init d.limits
  let r := if o.withAnnots then (Annot.extractDocPageAnnots d.limits d.doc p b o.layout o.oc).1
    else (Text.extractDocPage d.limits d.doc p b o.layout o.oc).1
  match r with
  | .ok pt => .ok pt
  | .error e => .error (.pdf e)

/-- **The text of page `i`** with glyph positions, for indexing, search and anchoring.
Guarantees (Plan.md §4): **C6** extracted = displayed — the glyphs are read from the display
list of the same interpreter pass that `renderPage` draws (`pageText_glyphs`,
`Core.Text.extractPage_glyphs`); **C3** text ↔ position — each glyph's `(item, seq)`
recomputes exactly that glyph from the display list (`glyph_provenance`) and a run's glyph
code bytes concatenate to the bytes it showed (`glyph_codes`). Line grouping and reading
order are a heuristic (tested against MuPDF, not proved). -/
def pageText (d : Document) (i : Nat) (o : TextOptions := {}) : Except Error PageText :=
  (pageTextCore d i o).map (PageText.ofCore o.layout)

/-- The API glyphs are the core glyphs, converted one to one, in the same order. -/
theorem pageText_glyphs_ofCore {d : Document} {i : Nat} {o : TextOptions} {t : PageText}
    (h : pageText d i o = .ok t) : t.glyphs = t.core.glyphs.toArray.map Glyph.ofCore := by
  unfold pageText at h
  cases hc : pageTextCore d i o with
  | error e => simp [hc, Except.map] at h
  | ok pt => simp only [hc, Except.map, Except.ok.injEq] at h; subst h; rfl

/-- **C6 over the API** (page content only): the glyphs of `pageText` are exactly the
extraction of the page's own display list under its own fonts. -/
theorem pageText_glyphs {d : Document} {i : Nat} {o : TextOptions} {t : PageText}
    (ho : o.withAnnots = false) (h : pageText d i o = .ok t) :
    t.core.glyphs = Text.extractItems t.core.fonts t.core.items.toList := by
  unfold pageText pageTextCore at h
  cases hp : d.page i with
  | error e => simp [hp, bind, Except.bind, Except.map] at h
  | ok p =>
    simp only [hp, ho, bind, Except.bind, Bool.false_eq_true, ite_false] at h
    rw [Text.extractDocPage_eq_W] at h
    unfold Text.extractDocPageW at h
    cases hdc : d.doc.decodeContentsB d.limits (Filter.Budget.init d.limits) p with
    | mk r b =>
      cases r with
      | error e => simp [hdc, Except.map] at h
      | ok parts =>
        simp only [hdc] at h
        generalize Text.ocStateFor d.limits d.doc b o.oc = q at h
        obtain ⟨st, b'⟩ := q
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        exact Text.extractPage_glyphs _ _ _ _ _ _ _

/-- **C3/C6 provenance** (re-export of `Core.Text.extract_from_items`): every glyph extracted
from a display list comes from a `glyphRun` item at index `g.item`, and recomputing that
item's glyphs from the display list alone gives back exactly `g` at position `g.seq`. -/
theorem glyph_provenance (fonts : Text.FontTable) (items : List Content.DisplayItem)
    (g : Text.Glyph) (h : g ∈ Text.extractItems fonts items) :
    ∃ r clip, items[g.item]? = some (.glyphRun r clip) ∧
      (Text.runGlyphs fonts g.item r)[g.seq]? = some g :=
  Text.extract_from_items fonts items g h

/-- **C3 (bytes)** (re-export of `Core.Text.runGlyphs_codes`): the code bytes of a run's
glyphs concatenate to exactly the bytes the run showed — none dropped or invented. -/
theorem glyph_codes (fonts : Text.FontTable) (i : Nat) (r : Content.GlyphRun) :
    ((Text.runGlyphs fonts i r).map Text.Glyph.code).flatten = (Text.strParts r.parts).flatten :=
  Text.runGlyphs_codes fonts i r

/-! ## Rendering -/

/-- **Render page `i`** at `zoom` pixels per point (1 = 72 dpi) with an extra clockwise
rotation `rot`, onto its CropBox, white background: the verified full-page renderer
(`Core.Raster.Glyph.renderDocPage`: paths, text with embedded or standard-14 glyph outlines,
images, shadings, patterns, transparency groups, annotation appearances). Total and bounded
by `Limits` (decoded bytes, operators, path segments; a side above `Limits.maxPageSide`
pixels is cropped). Pixel `(x, y)` of the image is screen point `(x, y)` of `toScreen`. -/
def renderPage (d : Document) (i : Nat) (zoom : Rat) (rot : Rotation := .r0)
    (oc : Option Doc.OptionalContent.State := none) : Except Error Image :=
  match d.page i with
  | .error e => .error e
  | .ok p =>
    if zoom ≤ 0 then .error (.badZoom zoom)
    else
      match (Raster.Glyph.renderDocPage d.limits d.doc p zoom rot (Filter.Budget.init d.limits)
          (oc := oc)).1 with
      | .ok img => .ok img
      | .error e => .error (.pdf e)

/-- **RGBA shape**: a rendered page has exactly `4 · w · h` bytes
(`Core.Raster.Glyph.renderPage_size`). A page `renderPage` returns is complete: one whose render
work allowance (`Limits.renderStepFactor`) was spent is the error `limitExceeded .renderWork`
(`renderPagePartial` returns its pixels). -/
theorem renderPage_size {d : Document} {i : Nat} {zoom : Rat} {rot : Rotation}
    {oc : Option Doc.OptionalContent.State} {img : Image}
    (h : renderPage d i zoom rot oc = .ok img) : img.data.size = 4 * img.w * img.h := by
  unfold renderPage at h
  split at h
  · cases h
  · rename_i p _
    split at h
    · cases h
    · cases hr : Raster.Glyph.renderDocPage d.limits d.doc p zoom rot (Filter.Budget.init d.limits)
          (oc := oc) with
      | mk r b =>
        rw [hr] at h
        cases r with
        | error e => simp at h
        | ok img' =>
          simp only [Except.ok.injEq] at h
          subst h
          exact Raster.Glyph.renderDocPage_size _ _ _ _ _ _ _ _ _ _ _ hr

/-- A page rendered under the render work allowance: the pixels and whether the render ran to
the end (task 13.4b). -/
structure PartialRender where
  /-- The rendered pixels. When `complete` is false: what was painted before the allowance
  ran out (the groups open at that point composited), the rest of the page white. -/
  image : Image
  /-- `true`: the whole page was rendered (`renderPage` returns this image). `false`: the render
  work allowance (`Limits.renderStepFactor`, `Limits.renderStepFloor`) was spent, the image is
  incomplete (the stop reason is `limitExceeded .renderWork`). -/
  complete : Bool

/-- **Render page `i`, keeping the partial image** (task 13.4b): as `renderPage`, but a page
whose render work allowance was spent is returned with the pixels drawn so far, marked
incomplete (`PartialRender.complete = false`), instead of the error `limitExceeded .renderWork`.
Every other failure is the same error as `renderPage`'s. -/
def renderPagePartial (d : Document) (i : Nat) (zoom : Rat) (rot : Rotation := .r0)
    (oc : Option Doc.OptionalContent.State := none) : Except Error PartialRender :=
  match d.page i with
  | .error e => .error e
  | .ok p =>
    if zoom ≤ 0 then .error (.badZoom zoom)
    else
      match (Raster.Glyph.renderDocPagePartial d.limits d.doc p zoom rot (Filter.Budget.init d.limits)
          (oc := oc)).1 with
      | .ok r => .ok ⟨r.image, !r.exceeded⟩
      | .error e => .error (.pdf e)

/-- **RGBA shape of a partial render**: `4 · w · h` bytes, complete or not. -/
theorem renderPagePartial_size {d : Document} {i : Nat} {zoom : Rat} {rot : Rotation}
    {oc : Option Doc.OptionalContent.State} {r : PartialRender}
    (h : renderPagePartial d i zoom rot oc = .ok r) :
    r.image.data.size = 4 * r.image.w * r.image.h := by
  unfold renderPagePartial at h
  split at h
  · cases h
  · rename_i p _
    split at h
    · cases h
    · cases hr : Raster.Glyph.renderDocPagePartial d.limits d.doc p zoom rot
          (Filter.Budget.init d.limits) (oc := oc) with
      | mk r' b =>
        rw [hr] at h
        cases r' with
        | error e => simp at h
        | ok r'' =>
          simp only [Except.ok.injEq] at h
          subst h
          exact Raster.Glyph.renderDocPagePartial_size _ _ _ _ _ _ _ _ _ _ _ hr

/-! ## Optional content -/

/-- **The optional content of the document** (task 9.r11a, ISO 32000-2 §8.11): its groups and
the default configuration `/D` (`/Name`, `/BaseState`, `/ON`, `/OFF`, `/Order`, `/RBGroups`,
`/Locked`), for a layers panel; `none` when the document has no `/OCProperties` (or no group).
-/
def optionalContent (d : Document) : Option Doc.OptionalContent.Config :=
  (Doc.OptionalContent.read (Content.Run.resolve (Text.docSource d.limits d.doc)) d.limits
    (Filter.Budget.init d.limits) d.doc.catalog).1

/-- **The default visibility state** (the `/D` configuration; everything visible without
optional content): what `renderPage` and `pageText` use when no state is given. A layers panel
changes it (`Doc.OptionalContent.Config.setGroup`) and passes it to `renderPage … (oc := …)`
and `pageText … { oc := … }`. -/
def ocState (d : Document) : Doc.OptionalContent.State :=
  Doc.OptionalContent.stateOf (optionalContent d)

/-! ## Navigation: outline, links, annotations -/

/-- Where an outline item or a link leads. -/
inductive Target where
  /-- Nothing (no destination or action, or a malformed one). -/
  | none
  /-- A page of this document (0-based) with its fit specification (`/XYZ`, `/Fit`, …). -/
  | page (index : Nat) (fitSpec : Doc.Nav.Fit)
  /-- An explicit destination whose page is not a page of this document. -/
  | danglingDest (fitSpec : Doc.Nav.Fit)
  /-- A named destination that was not found. -/
  | unresolved (name : String)
  /-- A URI action (`/S /URI`): the URI as written (never followed by the library). -/
  | uri (uri : String)
  /-- Another action, by its `/S` name (`GoToR`, `Launch`, `JavaScript`, …; never run). -/
  | action (kind : String)
  deriving Repr, Inhabited

/-- The API target of a core target. -/
def Target.ofCore {n : Nat} : Doc.Nav.Target n → Target
  | .none => .none
  | .dest dst =>
    match dst.page with
    | some i => .page i.val dst.fit
    | Option.none => .danglingDest dst.fit
  | .unresolved nm => .unresolved (textString nm)
  | .uri u => .uri (textString u)
  | .action k => .action (String.fromUTF8? ⟨k.toArray⟩ |>.getD "?")

/-- The target of an outline item or annotation dictionary: `Core.Doc.Nav.targetOf` (`/Dest`,
else `/A`, rule N5); a `/URI` action carries its URI. -/
def targetOfDict (d : Document) (nd : SafePdf.Dict) : Target :=
  Target.ofCore (Doc.Nav.targetOf d.doc d.limits nd)

/-- One outline (bookmark) item. -/
structure OutlineItem where
  /-- Title, decoded (§7.9.2.2). -/
  title : String
  /-- Nesting depth, 0 for top-level items. -/
  depth : Nat
  /-- Where it leads. -/
  target : Target
  /-- `/Count`: positive when open, negative when closed. -/
  count : Option Int
  deriving Repr, Inhabited

/-- **The document outline** in preorder with depths (`Core.Doc.Nav.outline`, rule N6):
cycles and repeated items are cut, the walk visits each object at most once and at most
`objectCount` items are returned (`outline_bounded`). Empty when there is none. Each item's
target is the one the outline walk computed (`outline_eq`: the target of its dictionary;
task 13.33, the walk shares one name-tree cache between all items). -/
def outline (d : Document) : List OutlineItem :=
  (Doc.Nav.outline d.doc d.limits).items.map fun it =>
    { title := textString it.title, depth := it.depth
      target := Target.ofCore it.target
      count := it.count }

/-- **`outline` refetches nothing**: it equals the outline whose targets are recomputed from
each item's dictionary (`targetOfDict`), the definition before task 13.33. -/
theorem outline_eq (d : Document) :
    outline d = (Doc.Nav.outline d.doc d.limits).items.map fun it =>
      { title := textString it.title, depth := it.depth
        target := match Doc.Nav.fetchDict d.doc d.limits it.num it.gen with
          | some nd => targetOfDict d nd
          | Option.none => Target.ofCore it.target
        count := it.count } := by
  unfold outline
  apply List.map_congr_left
  intro it hit
  have hok := Doc.Nav.outline_target d.doc d.limits it hit
  cases hf : Doc.Nav.fetchDict d.doc d.limits it.num it.gen with
  | none => rfl
  | some nd =>
    simp only [targetOfDict, hok nd hf]

/-- **Outline work bound** (re-export of `Core.Doc.Nav.outline_items_le`). -/
theorem outline_bounded (d : Document) : (outline d).length ≤ d.doc.file.objectCount := by
  simp only [outline, List.length_map]
  exact Doc.Nav.outline_items_le d.doc d.limits

/-- Cap on the `/Annots` entries read per page (as the renderer, `Core.Annot.maxAnnots`). -/
def maxAnnots : Nat := Annot.maxAnnots

/-- One annotation of a page (§12.5). -/
structure Annotation where
  /-- `/Subtype` (`Text`, `Link`, `Highlight`, `FreeText`, `Widget`, …; `""` if missing). -/
  subtype : String
  /-- `/Rect`, normalised, page space. -/
  rect : Box
  /-- `/Contents`, decoded, if present. -/
  contents : Option String
  /-- `/NM` (the annotation's unique name), if present. -/
  name : Option String
  /-- `/T` (author, for markup annotations), if present. -/
  author : Option String
  /-- `/F` flags (bit 2 = hidden, bit 3 = print, …); 0 if missing. -/
  flags : Nat
  /-- `/QuadPoints` (text markup, links): 8 numbers per quadrilateral, page space. -/
  quadPoints : List Rat
  /-- The annotation's object `(num, gen)` when `/Annots` refers to it indirectly (a stable
  key for anchoring). -/
  ref : Option (Nat × Nat)
  /-- The target, for a `Link` (`/Dest` or `/A`; URI actions with their URI). -/
  target : Target
  deriving Repr, Inhabited

/-- A string value as text. -/
def strOf : SafePdf.PdfObject → Option String
  | .string s => some (textStringOf s)
  | _ => none

/-- A number as an exact rational. -/
def ratOf (o : SafePdf.PdfObject) : Option Rat := (Doc.numOf o).map Raster.Geom.decimalToRat


/-- The annotation of dictionary `ad` (the `/Annots` element `a`) with rectangle `r` and
target `t`. -/
def annotWith (d : Document) (a : SafePdf.PdfObject) (ad : SafePdf.Dict) (r : Doc.Rect)
    (t : Target) : Annotation :=
  let get := Doc.Nav.getL d.doc d.limits ad
  { subtype := match get "Subtype" with
      | .name s => String.fromUTF8? ⟨s.bytes.toArray⟩ |>.getD "?"
      | _ => ""
    rect := Raster.Geom.Box.ofRect r
    contents := strOf (get "Contents")
    name := strOf (get "NM")
    author := strOf (get "T")
    flags := match get "F" with
      | .int f => f.toNat
      | _ => 0
    quadPoints := match get "QuadPoints" with
      | .array xs => xs.filterMap ratOf
      | _ => []
    ref := match a with
      | .ref n g => some (n, g)
      | _ => none
    target := t }

/-- The annotation of one `/Annots` element; `none` when it is not a dictionary with a valid
`/Rect`. -/
def annotOf (d : Document) (a : SafePdf.PdfObject) : Option Annotation :=
  match Doc.Nav.res d.doc d.limits a with
  | .dict ad =>
    (Doc.rectOf (Doc.Nav.getL d.doc d.limits ad "Rect")).map fun r =>
      annotWith d a ad r (targetOfDict d ad)
  | _ => none

/-- `annotOf` through the name-tree node cache `c` of the document (`annotOfC_eq`). -/
def annotOfC (d : Document) (c : Doc.Nav.DestsCache d.doc d.limits) (a : SafePdf.PdfObject) :
    Option Annotation × Doc.Nav.DestsCache d.doc d.limits :=
  match Doc.Nav.res d.doc d.limits a with
  | .dict ad =>
    match Doc.rectOf (Doc.Nav.getL d.doc d.limits ad "Rect") with
    | some r =>
      match Doc.Nav.targetOfC d.doc d.limits c ad with
      | (t, c) => (some (annotWith d a ad r (Target.ofCore t)), c)
    | none => (none, c)
  | _ => (none, c)

/-- **`annotOfC` is `annotOf`**, for every cache. -/
theorem annotOfC_eq (d : Document) (c : Doc.Nav.DestsCache d.doc d.limits)
    (a : SafePdf.PdfObject) : (annotOfC d c a).1 = annotOf d a := by
  unfold annotOfC annotOf
  cases Doc.Nav.res d.doc d.limits a with
  | dict ad =>
    simp only []
    cases Doc.rectOf (Doc.Nav.getL d.doc d.limits ad "Rect") with
    | some r =>
      have h := Doc.Nav.targetOfC_eq d.doc d.limits c ad
      rcases hc : Doc.Nav.targetOfC d.doc d.limits c ad with ⟨t, c'⟩
      rw [hc] at h
      simp only [] at h
      simp only [Option.map_some, targetOfDict, h]
    | none => rfl
  | _ => rfl

/-- The document with a fresh object-stream window for one call (task 13.53,
`Core.Doc.Doc.withWindow`): within the call, a container over its share of the document's
cache is decoded once, not once per fetch. Equal to `d` (`Document.withWindow_eq`). -/
def Document.withWindow (d : Document) : Document :=
  ⟨d.limits, d.parsed, d.doc.withWindow, d.labels, by rw [Doc.Doc.withWindow_eq]; exact d.hlabels⟩

/-- **A call window changes nothing** (task 13.53). -/
theorem Document.withWindow_eq (d : Document) : d.withWindow = d := by
  cases d
  simp only [Document.withWindow]
  congr 1
  exact Doc.Doc.withWindow_eq _

/-- `pageAnnotations` on a document as given (without a fresh call window). -/
def pageAnnotationsW (d : Document) (i : Nat) : Except Error (List Annotation) := do
  let p ← d.page i
  match Doc.Nav.fetchDict d.doc d.limits p.num p.gen with
  | none => return []
  | some pd =>
    match Doc.Nav.getL d.doc d.limits pd "Annots" with
    | .array xs => return Doc.Nav.filterMapSt (annotOfC d) (xs.take maxAnnots) Doc.Nav.NameCache.empty []
    | _ => return []

/-- **The annotations of page `i`** in `/Annots` order (at most `maxAnnots`): subtype,
rectangle, contents, author, flags, quad points, object reference and link target. Lenient
(rule N1): an entry that is not a dictionary with a valid `/Rect` is skipped. Fetches are
bounded by `Limits`; nothing is followed or executed. For drawing them use `renderPage`
(appearance streams). The targets of all annotations of the page share one name-tree node
cache (task 13.33: `n` links to string-named destinations of a flat tree of `n` entries were
quadratic); `pageAnnotations_eq`: the result is `filterMap annotOf`. The call runs on the
document with a fresh object-stream window (`Document.withWindow`, task 13.53: annotations in
containers over their share of the document's cache decoded their container once per fetch). -/
def pageAnnotations (d : Document) (i : Nat) : Except Error (List Annotation) :=
  pageAnnotationsW d.withWindow i

/-- **`pageAnnotations` is `annotOf` on each `/Annots` element** (the definition before task
13.33). -/
theorem pageAnnotations_eq (d : Document) (i : Nat) :
    pageAnnotations d i = (do
      let p ← d.page i
      match Doc.Nav.fetchDict d.doc d.limits p.num p.gen with
      | none => return []
      | some pd =>
        match Doc.Nav.getL d.doc d.limits pd "Annots" with
        | .array xs => return (xs.take maxAnnots).filterMap (annotOf d)
        | _ => return []) := by
  unfold pageAnnotations
  rw [Document.withWindow_eq]
  unfold pageAnnotationsW
  simp only [Doc.Nav.filterMapSt_eq (annotOfC d) (annotOf d) (annotOfC_eq d), List.reverse_nil,
    List.nil_append]

/-- A link of a page. -/
structure Link where
  /-- `/Rect`, page space. -/
  rect : Box
  /-- Where it leads. -/
  target : Target
  deriving Repr, Inhabited

/-- **The links of page `i`** (`/Subtype /Link` annotations, rule N7): rectangle and target;
URI actions carry their URI (shown, never followed). -/
def pageLinks (d : Document) (i : Nat) : Except Error (List Link) := do
  let as ← pageAnnotations d i
  return (as.filter (·.subtype == "Link")).map fun a => ⟨a.rect, a.target⟩

/-! ## Signatures (task 14.8) -/

/-- A point in time (whole seconds since the Unix epoch, `Core.Sig.X509.Time.ofUnix`); the caller's clock
reading for `verifySignatures`. -/
abbrev Time := Core.Sig.X509.Time

/-- The verdict for one signature field (`Core.Sig.Verify.SigVerdict`): ByteRange, coverage
(revisions 0..i of n, the changes after signing), container, digest, signature, key match,
chain (status, reason, path), revocation (always not checked), the claimed signing time,
weak-algorithm warnings; `summary`/`headline`/`notes` give the honest statuses of
`docs/signatures.md`. -/
abbrev SigVerdict := Core.Sig.Verify.SigVerdict

/-- **Verifies the signatures of a PDF** (`Core.Sig.Verify.verifySignatures`), purely:
`anchors` are the trust-anchor certificates as DER, supplied by the shell from individual files
or a user-set directory (task 14.22a builds the directory) and never read by the core
(`docs/signatures.md` §Trust model), `now` is the
time to judge certificate validity at. The file must open on the strict path (a repaired file
has no trustworthy revision structure), else `Error.pdf`; then one verdict per signature
field. Bounded by `limits` (field walk, DER sizes, chain length). A valid summary implies the
ByteRange, coverage, digest, signature, key match and a trusted chain all hold
(`verifySignatures_valid`). -/
def verifySignatures (bytes : ByteArray) (anchors : List ByteArray) (now : Time)
    (limits : Limits := {}) : Except Error (List SigVerdict) :=
  (Core.Sig.Verify.verifySignatures limits bytes anchors now).mapError .pdf

/-- The field name of a verdict, decoded as a PDF text string. -/
def SigVerdict.fieldText (v : SigVerdict) : Option String := v.fieldName.map textStringOf

/-- **A valid verdict, through the API**: every check passed, the coverage is that of the
structural check `Core.Sig.Coverage.verifyCoverage` of the same bytes (theorems (1) and (2):
`Spec.SigCoverage.verifyCoverage_sound`), and the chain is a trusted
`Core.Sig.X509.buildChain` over the given anchors at `now` (`buildChain_trusted`). -/
theorem verifySignatures_valid {bytes : ByteArray} {anchors : List ByteArray} {now : Time}
    {limits : Limits} {vs : List SigVerdict} {v : SigVerdict}
    (h : verifySignatures bytes anchors now limits = .ok vs) (hv : v ∈ vs)
    (hval : v.summary.isValid = true) :
    v.byteRange.isOk = true ∧ v.cms = .ok ∧ v.digest.isOk = true ∧ v.signature = .ok ∧
      Core.Sig.Verify.essOk v.ess = true ∧ v.keyMatch = .same ∧
      (∃ reps r cov, Core.Sig.Coverage.verifyCoverage limits bytes = .ok reps ∧ r ∈ reps ∧
        r.result = .ok cov ∧ v.coverage = .ok cov.covered cov.sections cov.changes) ∧
      ∃ bag signer,
        v.chain = some (Core.Sig.X509.buildChain limits
          (Core.Sig.X509.parseAll limits anchors) bag now signer) ∧
        (Core.Sig.X509.buildChain limits (Core.Sig.X509.parseAll limits anchors) bag now
          signer).status = .trusted := by
  unfold verifySignatures at h
  cases hc : Core.Sig.Verify.verifySignatures limits bytes anchors now with
  | error e => rw [hc] at h; cases h
  | ok vs' =>
    rw [hc] at h
    cases h
    exact Core.Sig.Verify.verifySignatures_valid hc hv hval

/-! ## Checks over a tiny embedded PDF -/

/-- A PDF whose objects `1 …` are the given bodies, with a correct xref table. -/
private def mkPdf (objs : List String) : ByteArray := Id.run do
  let mut body := "%PDF-1.7\n"
  let mut offs : List Nat := []
  let mut i := 1
  for o in objs do
    offs := offs ++ [body.utf8ByteSize]
    body := body ++ s!"{i} 0 obj\n{o}\nendobj\n"
    i := i + 1
  let row (o : Nat) : String :=
    let s := toString o
    String.ofList (List.replicate (10 - s.length) '0') ++ s ++ " 00000 n \n"
  let x := body.utf8ByteSize
  let rows := String.join (offs.map row)
  (body ++ s!"xref\n0 {objs.length + 1}\n0000000000 65535 f \n" ++ rows ++
    s!"trailer\n<< /Size {objs.length + 1} /Root 1 0 R >>\nstartxref\n{x}\n%%EOF\n").toUTF8

/-- The test document: one 200 × 100 page showing "Hello" in Helvetica, an outline item, a
URI link and a text note; page labels `i, ii, …`. A function so that it is not evaluated at
program start. -/
private def tiny (_ : Unit) : ByteArray :=
  let content := "BT /F1 10 Tf 20 50 Td (Hello) Tj ET"
  mkPdf [
    "<< /Type /Catalog /Pages 2 0 R /Outlines 6 0 R /PageLabels << /Nums [0 << /S /r >>] >> >>",
    "<< /Type /Pages /Kids [3 0 R] /Count 1 /MediaBox [0 0 200 100] >>",
    "<< /Type /Page /Parent 2 0 R /Resources << /Font << /F1 5 0 R >> >> /Contents 4 0 R " ++
      "/Annots [8 0 R 9 0 R] >>",
    s!"<< /Length {content.utf8ByteSize} >>\nstream\n{content}\nendstream",
    "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
    "<< /Type /Outlines /First 7 0 R /Last 7 0 R /Count 1 >>",
    "<< /Title <FEFF0049006E00740072006F> /Parent 6 0 R /Dest [3 0 R /Fit] >>",
    "<< /Type /Annot /Subtype /Link /Rect [60 45 20 60] /A << /S /URI /URI (https://example.org) >> >>",
    "<< /Type /Annot /Subtype /Text /Rect [150 80 170 95] /Contents (Note) /NM (n1) /F 4 >>"]

private def tinyDoc (_ : Unit) : Except Error Document := openBytes (tiny ())

#guard match tinyDoc () with
  | .ok d => d.pageCount == 1 && !d.repaired && d.version == some (1, 7)
  | .error _ => false
#guard match tinyDoc () with
  | .ok d => match pageInfo d 0 with
    | .ok i => i.label == "i" && i.cropBox == ⟨0, 0, 200, 100⟩ && i.size == (200, 100) &&
        i.rotation == .r0
    | .error _ => false
  | .error _ => false
#guard match tinyDoc () with
  | .ok d => match pageInfo d 1 with
    | .error (.pageOutOfRange 1 1) => true
    | _ => false
  | .error _ => false
-- Text: content text with origins; the first glyph's origin is (20, 50).
#guard match tinyDoc () with
  | .ok d => match pageText d 0 { withAnnots := false } with
    | .ok t => t.text == "Hello" && t.glyphs.size == 5 && t.lines.size == 1 &&
        (t.glyphs[0]?.map (·.origin)) == some ⟨20, 50⟩ &&
        (t.lines[0]?.map (·.text)) == some "Hello"
    | .error _ => false
  | .error _ => false
-- Glyph boxes: 0.2 em below to 0.8 em above the baseline (size 10).
#guard match tinyDoc () with
  | .ok d => match pageText d 0 with
    | .ok t => (t.glyphs[0]?.map fun g => (g.box.lly, g.box.ury, g.box.llx)) == some (48, 58, 20)
    | .error _ => false
  | .error _ => false
-- Outline: a UTF-16 title, leading to page 0.
#guard match tinyDoc () with
  | .ok d => match outline d with
    | [it] => it.title == "Intro" && it.depth == 0 &&
        (match it.target with | .page 0 .fit => true | _ => false)
    | _ => false
  | .error _ => false
-- Links (rectangle normalised) and annotations.
#guard match tinyDoc () with
  | .ok d => match pageLinks d 0 with
    | .ok [l] => l.rect == ⟨20, 45, 60, 60⟩ &&
        (match l.target with | .uri u => u == "https://example.org" | _ => false)
    | _ => false
  | .error _ => false
#guard match tinyDoc () with
  | .ok d => match pageAnnotations d 0 with
    | .ok [a, b] => a.subtype == "Link" && a.ref == some (8, 0) && b.subtype == "Text" &&
        b.contents == some "Note" && b.name == some "n1" && b.flags == 4
    | _ => false
  | .error _ => false
-- Rendering: 200 × 100 at zoom 1, 100 × 200 rotated; some ink; bad zoom rejected.
#guard match tinyDoc () with
  | .ok d => match renderPage d 0 1, renderPage d 0 1 .r90 with
    | .ok a, .ok b => a.w == 200 && a.h == 100 && a.data.size == 80000 && b.w == 100 &&
        b.h == 200 && (byteList a.data).any (· < 128)
    | _, _ => false
  | .error _ => false
#guard match tinyDoc () with
  | .ok d => match renderPage d 0 0 with
    | .error (.badZoom _) => true
    | _ => false
  | .error _ => false
-- Render work allowance (task 13.4b): with an allowance of 0 steps the page stops after its
-- first painting item: `renderPage` is the error, `renderPagePartial` the incomplete image.
#guard match openBytes (tiny ()) { limits := { renderStepFloor := 0, renderStepFactor := 0 } } with
  | .ok d =>
    (match renderPage d 0 1 with
      | .error (.pdf (.limitExceeded .renderWork)) => true
      | _ => false) &&
    (match renderPagePartial d 0 1 with
      | .ok r => !r.complete && r.image.w == 200 && r.image.h == 100 &&
          r.image.data.size == 80000
      | .error _ => false)
  | .error _ => false
-- With the default allowance the partial render is the complete one.
#guard match tinyDoc () with
  | .ok d => match renderPage d 0 1, renderPagePartial d 0 1 with
    | .ok a, .ok r => r.complete && r.image.data == a.data
    | _, _ => false
  | .error _ => false
-- C2 on the API types: the page point (20, 50) is pixel (20, 50) at zoom 1, and back.
#guard match tinyDoc () with
  | .ok d => match pageInfo d 0 with
    | .ok i => toScreen i 1 .r0 ⟨20, 50⟩ == ⟨20, 50⟩ && toPage i 2 .r90 (toScreen i 2 .r90 ⟨7, 3⟩) == ⟨7, 3⟩
    | .error _ => false
  | .error _ => false
-- Text strings.
#guard textString [0xFE, 0xFF, 0, 0x41, 0x20, 0xAC] == "A€" && textString "abc".toUTF8.toList == "abc" &&
  textString [0xA0] == "€" && textString [0xEF, 0xBB, 0xBF, 0xC3, 0xA9] == "é"
-- The compiled `textStringOf` agrees with `textString` (BOMs, surrogates, bad UTF-8).
#guard textStringOfImpl ⟨#[0xFE, 0xFF, 0, 0x41, 0x20, 0xAC]⟩ == "A€"
#guard textStringOfImpl "abc".toUTF8 == "abc"
#guard textStringOfImpl ⟨#[0xA0]⟩ == "€"
#guard textStringOfImpl ⟨#[0xEF, 0xBB, 0xBF, 0xC3, 0xA9]⟩ == "é"
#guard textStringOfImpl ⟨#[0xEF, 0xBB, 0xBF, 0xFF, 0xA9]⟩ == textString [0xEF, 0xBB, 0xBF, 0xFF, 0xA9]
#guard textStringOfImpl ⟨#[0xFE, 0xFF, 0xD8, 0x3D, 0xDE, 0x00, 0xD8, 0x00, 0x41]⟩ == textString [0xFE, 0xFF, 0xD8, 0x3D, 0xDE, 0x00, 0xD8, 0x00, 0x41]

-- Strict mode refuses a damaged file (no xref at all) that the repair path opens.
#guard match openBytes ("%PDF-1.4\n1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n" ++
    "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\ntrailer\n<< /Root 1 0 R >>\n%%EOF\n").toUTF8,
    openBytes ("%PDF-1.4\n1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n" ++
    "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\ntrailer\n<< /Root 1 0 R >>\n%%EOF\n").toUTF8
    { allowRepair := false } with
  | .ok d, .error (.repairRefused _) => d.repaired
  | _, _ => false

-- no signature fields: no verdicts; a file that does not open strictly: an error
#guard match verifySignatures (tiny ()) [] (Core.Sig.X509.Time.ofUnix 0) with
  | .ok [] => true
  | _ => false
#guard match verifySignatures "not a pdf".toUTF8 [] (Core.Sig.X509.Time.ofUnix 0) with
  | .error (.pdf _) => true
  | _ => false

end SafePdf.Api
