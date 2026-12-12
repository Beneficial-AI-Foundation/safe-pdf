import Std.Data.TreeMap
import Std.Data.TreeSet
import SafePdf.Core.Raster.Geom
import SafePdf.Core.Write.Annots

/-!
# User marks: highlights and notes (task 9.4; Plan.md §6 Phase 9 "User highlights in colors", "Notes", "Persistence — annotations inside the PDF", §10 `SafePdf/Shell/`)

The Tk-free model of the marks a reader adds to a document (unverified shell code, total,
checked by `#guard`s and small theorems). Task 9.5b turns each mark into an annotation
dictionary (`/Highlight` with `/QuadPoints`, `/Text` with `/Contents`) for
`Core.Write.Incremental.writeAnnots`; task 9.5c (`Shell.App.Save`) saves the unsaved ones into
the PDF and restores them from it.

* **Colours** (`Color`): PDF.js's highlight palette (`web/app_options.js`,
  `highlightEditorColors`): yellow `#FFFF98`, green `#53FFBC`, blue `#80EBFF`, pink
  `#FFCBE6`, red `#FF4F5F`; `Color.rgb` gives the bytes, `Color.unit` the `/C` components.
* **Marks** (`Mark`): a stable id (`Mark.id`; `/NM` is `Mark.nm` = `safepdf-mark-ID`, the
  prefix lets 9.5c tell our marks from other annotations), the page index, the colour and the
  kind: a highlight over quads, or a note with its text anchored to quads (a selection) or to
  a page point.
* **Quads** are page-space boxes (`Geom.Box`), one per line run of a selection: the C3 glyph
  boxes of `Select.rangeBoxes`. `Mark.quadPoints` lists them in the `/QuadPoints` order that
  PDF.js and Acrobat use (upper-left, upper-right, lower-left, lower-right); `Mark.rect` is
  the `/Rect`. Everything is in page space, so marks survive zoom, rotation and page changes.
* **Notes** are drawn as an icon of `noteSize` × `noteSize` page units (as a `/Text`
  annotation's icon; PDF.js scales it with the page): at a point anchor its upper-left corner
  is the point, at a quad anchor it sits right of the first quad's upper-right corner; it is
  moved inside the page box when it would stick out (`Mark.iconBox`). Since task 16.2
  (Decisions 16.1) the icon is 14 units (`Core.Write.Annots.noteSide`) and **notes move**
  (`Store.moveNote`, dragging the icon): a point note moves its point; a quad note keeps its
  quads, and so its tie to a highlight (`Mark.anchoredTo`, `Store.moveNote_noteOn`), and only
  its icon moves (`Anchor.quads qs icon`, `none` on the default place `homeCorner`). A move
  is a change Save writes (`Kind.same` compares the point and the icon place), and one drag
  is one undo step (`History.record` with `merge` after a `seal`).
* **Store** (`Store`): the marks of a document in creation order (later ones on top) and the
  next id; `Store.noteOn` finds the note anchored to a highlight's quads (its comment, 9.8). Ids are never reused (`Store.add_id`, `Store.add_next`); `Store.restore` keeps
  the ids of marks read back from a file and `Store.load` builds the store of a file's marks
  (9.5c); `Store.saved` lists the marks stored in the file and `Store.base` their state
  there; `Store.unsaved` (new marks), `Store.changedSaved` (saved marks recoloured or edited)
  and `Store.deletedSaved` (saved marks deleted) are what Save still has to write, and
  `Store.dirty` says whether there is any of it (task 9.5g: saved marks are editable).
  A highlight's **comment** is the newest note anchored to exactly its quads with a
  non-empty text (`Store.commentOf`, 9.8); Save writes it into the highlight as pdf.js does
  (`/Contents` + `/Popup`, 9.5g); deleting a highlight deletes its comment
  (`Store.removeWithComment`). Operations: add, remove, recolour, edit the
  text, find, the marks of a page, hit-testing (`Store.hitAt`: the topmost mark whose icon
  or quads contain a page point; icons are above highlights).
* **Cost** (task 13.45): the whole-store queries run at open (`load`), on every title or
  menu update (`dirty`, `pending`), on undo and on every page drawn (`isComment` per drawn
  note). `load` / `restoreAll` (one pass with an ordered set of ids), `unsaved`,
  `changedSaved`, `deletedSaved` and `dirty` (ordered sets and maps keyed by id, `Std.TreeSet`
  / `Std.TreeMap`) are `O(n log n)`; `isComment` is one scan of its page per mark with the
  note's id (once for unique ids), no longer a `commentOf` scan per highlight of the page. The
  scan-based originals are kept as `loadSpec`, `unsavedSpec`, `changedSavedSpec`,
  `deletedSavedSpec`, `dirtySpec` and `isCommentSpec`, and `#guard`s (and the `writer` fuzz
  target) check that both agree on varied stores. Task 13.55: code that asks `isSaved` /
  `isComment` of every mark it draws or lists computes `Store.markFacts` (the saved ids and
  the comment notes as ordered sets) once per draw instead.
* **Free text and ink** (task 9.9, PDF.js's "Add text" and "Draw" editors): a free-text mark
  holds its text, the page point of its box's upper-left corner, the font size (5–100, PDF.js
  default 10) and a text colour of its own (any RGB, `Rgb`); its box is
  `Core.Write.Annots.freeTextBox` (Helvetica metrics, the box Save writes as `/Rect`). An ink
  mark holds its strokes (page-space points, in drawing order; one mark per drawing session,
  as PDF.js groups them), the thickness (1–20), the opacity in percent and a colour; its box
  is `Core.Write.Annots.inkBox`. Their `Mark.color` is unused (yellow). Both are drawn as
  canvas items while unsaved, are hit-tested by their boxes (above highlights), and can be
  moved (`Store.translate`), edited (`setText`, `setRgb`, `setSize`, `setOpacity`,
  `addStroke`) and deleted.
* **Undo and redo** (task 10.7, Plan.md §6 Phase 10; `History`): snapshots of the mark array
  before each edit (create, recolour, text edit, move, delete, strokes, imports), at most
  `historyCap` = 100 steps, redo cleared by a new edit, one slider drag one step (`record`
  with `merge`). Only `Store.marks` is restored, so the saved bookkeeping of 9.5g stays and
  `Store.dirty` follows: undoing back to the file's state makes the document clean again.
  Laws: `History.undo_record` (undo after a recorded edit gives back the store),
  `redo_undo`, `undo_redo`, and the bound `record_bounded` / `undo_bounded` /
  `redo_bounded`.
* **Pixels** (`multiplyRect`, `pixelRect`, `composite`): highlights are blended into the
  rendered page image with the *multiply* blend mode, as PDF.js draws them
  (`web/draw_layer_builder.css`: `mix-blend-mode: multiply`, fill opacity 1): white paper
  takes the colour, black text stays black.
-/

namespace SafePdf.Shell.App.Marks

open SafePdf.Core
open SafePdf.Core.Raster.Geom (Pt Box toScreen)

/-! ## Colours -/

/-- A highlight colour of PDF.js's palette. -/
inductive Color where
  /-- Yellow `#FFFF98` (the default). -/
  | yellow
  /-- Green `#53FFBC`. -/
  | green
  /-- Blue `#80EBFF`. -/
  | blue
  /-- Pink `#FFCBE6`. -/
  | pink
  /-- Red `#FF4F5F`. -/
  | red
  deriving DecidableEq, Repr, Inhabited

/-- The palette in PDF.js's order. -/
def Color.all : List Color := [.yellow, .green, .blue, .pink, .red]

/-- Name of the colour (Tcl value of the colour menus, `emit highlight NAME`). -/
def Color.name : Color → String
  | .yellow => "yellow"
  | .green => "green"
  | .blue => "blue"
  | .pink => "pink"
  | .red => "red"

/-- Menu label of the colour. -/
def Color.label : Color → String
  | .yellow => "Yellow"
  | .green => "Green"
  | .blue => "Blue"
  | .pink => "Pink"
  | .red => "Red"

/-- Red, green and blue bytes (PDF.js `highlightEditorColors`). -/
def Color.rgb : Color → Nat × Nat × Nat
  | .yellow => (0xFF, 0xFF, 0x98)
  | .green => (0x53, 0xFF, 0xBC)
  | .blue => (0x80, 0xEB, 0xFF)
  | .pink => (0xFF, 0xCB, 0xE6)
  | .red => (0xFF, 0x4F, 0x5F)

/-- Two hexadecimal digits of a byte. -/
def hex2 (n : Nat) : String :=
  let d (k : Nat) : Char := "0123456789ABCDEF".toList.getD (k % 16) '0'
  String.ofList [d (n / 16), d n]

/-- `#RRGGBB` of the colour (Tk colour syntax). -/
def Color.hex (c : Color) : String :=
  let (r, g, b) := c.rgb
  "#" ++ hex2 r ++ hex2 g ++ hex2 b

/-- The colour as `/C` components in `[0, 1]` (task 9.5b). -/
def Color.unit (c : Color) : Rat × Rat × Rat :=
  let (r, g, b) := c.rgb
  ((r : Rat) / 255, (g : Rat) / 255, (b : Rat) / 255)

/-- The colour named `s` (`Color.name`). -/
def Color.ofName (s : String) : Option Color :=
  Color.all.find? (·.name == s)

#guard Color.all.map Color.hex == ["#FFFF98", "#53FFBC", "#80EBFF", "#FFCBE6", "#FF4F5F"]
#guard Color.all.all fun c => Color.ofName c.name == some c
#guard Color.ofName "black" == none
#guard Color.yellow.unit == (1, 1, 152 / 255)

/-! ## Marks -/

/-- What a note is attached to. -/
inductive Anchor where
  /-- The quads of a text selection (page space), and where the reader moved the note's icon
  (task 16.2): `some p` puts the icon's upper-left corner at `p`; `none` keeps the default
  place right of the first quad. The quads (and so a highlight's comment tie, `noteOn`) do not
  change when the icon moves. An explicit argument, not an optParam: a pattern `.quads qs`
  would then silently match only unmoved notes (Decisions 16.1). -/
  | quads (qs : List Box) (icon : Option Pt)
  /-- A page point. -/
  | point (p : Pt)
  deriving Repr, Inhabited

/-- An RGB colour as bytes (free text and ink, task 9.9). -/
abbrev Rgb := Nat × Nat × Nat

/-- `#RRGGBB` of an RGB colour. -/
def rgbHex (c : Rgb) : String := "#" ++ hex2 c.1 ++ hex2 c.2.1 ++ hex2 c.2.2

/-- An RGB colour as `/C` components in `[0, 1]`. -/
def rgbUnit (c : Rgb) : Rat × Rat × Rat :=
  ((c.1 : Rat) / 255, (c.2.1 : Rat) / 255, (c.2.2 : Rat) / 255)

/-- The kind of a mark. -/
inductive Kind where
  /-- A highlight over `quads` (page space, one per line run). -/
  | highlight (quads : List Box)
  /-- A note with its text and anchor. -/
  | note (text : String) (anchor : Anchor)
  /-- Free text (task 9.9): the text, the upper-left corner of its box (page space), the font
  size and the text colour. -/
  | freeText (text : String) (pos : Pt) (size : Nat) (rgb : Rgb)
  /-- Ink (task 9.9): strokes of page points, thickness, opacity (percent) and colour. -/
  | ink (strokes : List (List Pt)) (width : Nat) (opacity : Nat) (rgb : Rgb)
  deriving Repr, Inhabited

/-- A user mark. -/
structure Mark where
  /-- Stable id (unique within a document's `Store`, never reused). -/
  id : Nat
  /-- Page index (0-based). -/
  page : Nat
  /-- Colour (highlight fill, note icon). -/
  color : Color
  /-- Highlight or note. -/
  kind : Kind
  deriving Repr, Inhabited

/-- Prefix of the `/NM` name of our marks (9.5c reads marks back by it). -/
def nmPrefix : String := "safepdf-mark-"

/-- The `/NM` (annotation name) of a mark: `safepdf-mark-ID`. -/
def Mark.nm (m : Mark) : String := nmPrefix ++ toString m.id

/-- The id in an `/NM` name written by `Mark.nm`. -/
def idOfNm (s : String) : Option Nat :=
  if s.startsWith nmPrefix then (s.drop nmPrefix.length).toString.toNat? else none

/-- Whether the mark is a note. -/
def Mark.isNote (m : Mark) : Bool :=
  match m.kind with
  | .note .. => true
  | _ => false

/-- Whether the mark is a highlight. -/
def Mark.isHighlight (m : Mark) : Bool :=
  match m.kind with
  | .highlight _ => true
  | _ => false

/-- Whether the mark is free text or ink (an editor of task 9.9: moved, not anchored). -/
def Mark.isEditor (m : Mark) : Bool :=
  match m.kind with
  | .freeText .. | .ink .. => true
  | _ => false

/-- Whether the mark is free text (task 9.r5: the one kind whose saved appearance needs a
font program to be painted). -/
def Mark.isFreeText (m : Mark) : Bool :=
  match m.kind with
  | .freeText .. => true
  | _ => false

/-- The note or free text (empty for a highlight and ink). -/
def Mark.text (m : Mark) : String :=
  match m.kind with
  | .note t _ => t
  | .freeText t .. => t
  | _ => ""

/-- The quads of a mark (none for a note at a point, free text and ink). -/
def Mark.quads (m : Mark) : List Box :=
  match m.kind with
  | .highlight qs => qs
  | .note _ (.quads qs _) => qs
  | _ => []

/-- The colour the viewer draws the mark in: the palette colour, or a free text's or ink's
own colour. -/
def Mark.hex (m : Mark) : String :=
  match m.kind with
  | .freeText _ _ _ c | .ink _ _ _ c => rgbHex c
  | _ => m.color.hex

/-- A page point as a Core point. -/
def ptPair (p : Pt) : Rat × Rat := (p.x, p.y)

/-- A Core rectangle as a box. -/
def boxOfRect (r : Core.Write.Annots.Rect) : Box := ⟨r.x0, r.y0, r.x1, r.y1⟩

/-- The page-space box of free text or ink (`Core.Write.Annots.freeTextBox` / `inkBox`, the
`/Rect` Save writes); `none` for other marks and ink without points. -/
def Mark.box (m : Mark) : Option Box :=
  match m.kind with
  | .freeText t p sz _ => some (boxOfRect (Core.Write.Annots.freeTextBox p.x p.y sz t))
  | .ink ss w _ _ => (Core.Write.Annots.inkBox (ss.map (·.map ptPair)) w).map boxOfRect
  | _ => none

/-- Side of a note icon in page units: the rounded sticky note of task 16.1(b), 14 × 14
(`Core.Write.Annots.noteSide`; it was the usual 20 × 20 `/Text` icon before Phase 16). -/
def noteSize : Rat := Core.Write.Annots.noteSide

/-- Union of two boxes. -/
def union (a b : Box) : Box :=
  ⟨min a.llx b.llx, min a.lly b.lly, max a.urx b.urx, max a.ury b.ury⟩

/-- Union of a list of boxes (`none` for the empty list). -/
def unionAll : List Box → Option Box
  | [] => none
  | b :: bs => some (bs.foldl union b)

/-- Moves `v` so that the interval `[v, v + s]` lies in `[lo, hi]` when it fits (else `lo`). -/
def clampInto (lo hi s v : Rat) : Rat :=
  if hi - lo < s then lo else max lo (min v (hi - s))

/-- The note icon box whose upper-left corner is `(x, yTop)`, moved inside the page box `pb`
(`clampInto`). -/
def iconAt (pb : Box) (x yTop : Rat) : Box :=
  let x := clampInto pb.llx pb.urx noteSize x
  let y := clampInto pb.lly pb.ury noteSize (yTop - noteSize)
  ⟨x, y, x + noteSize, y + noteSize⟩

/-- The note icon's page-space box inside the page box `pb`: upper-left corner at a point
anchor, right of the first quad's upper-right corner for a quad anchor (at its moved place
when the reader dragged it, task 16.2); moved inside `pb`. `none` for a highlight. -/
def Mark.iconBox (pb : Box) (m : Mark) : Option Box :=
  match m.kind with
  | .highlight _ | .freeText .. | .ink .. => none
  | .note _ (.point p) => some (iconAt pb p.x p.y)
  | .note _ (.quads qs icon) =>
    match qs with
    | q :: _ => some (match icon with
      | some p => iconAt pb p.x p.y
      | none => iconAt pb q.urx q.ury)
    | [] => none

/-- The upper-left corner of a box. -/
def cornerOf (b : Box) : Pt := ⟨b.llx, b.ury⟩

/-- The default icon corner of a note on the quads `qs` on page box `pb` (task 16.2): the
upper-left corner of the unmoved icon right of the first quad, after the clamp into the page.
`none` without quads. A moved icon at exactly this corner is the unmoved icon
(`Store.moveNote` stores `none` there, and Save's read-back maps a `/Rect` there to `none`). -/
def homeCorner (pb : Box) (qs : List Box) : Option Pt :=
  qs.head?.map fun q => cornerOf (iconAt pb q.urx q.ury)

/-- Tolerance of a read-back icon place (task 16.2): the writers round coordinates to 1/1000
(`Save.tol` is the same). -/
def placeTol : Rat := 1 / 500

/-- Whether two points agree within `placeTol` in both coordinates. -/
def nearPt (p q : Pt) : Bool :=
  p.x - q.x ≤ placeTol && q.x - p.x ≤ placeTol && p.y - q.y ≤ placeTol && q.y - p.y ≤ placeTol

/-- **The icon place of a note on the quads `qs`** read back from the box `r` its icon was
saved at (a `/Text` note's `/Rect`, a highlight comment's popup `/Rect`, XFDF's `rect` and
`<popup rect>`; task 16.2, Decisions 16.1(a)) on page box `pb`: `none` (the default place)
when `r`'s upper-left corner is within `placeTol` of the default place (`homeCorner`), else
that corner. -/
def iconFromBox (pb : Box) (qs : List Box) (r : Box) : Option Pt :=
  match homeCorner pb qs with
  | some h => if nearPt (cornerOf r) h then none else some (cornerOf r)
  | none => none

/-- **The icon place of a highlight's comment** read back from its popup's box `popup` (the
PDF's popup `/Rect`, XFDF's `<popup rect>`; task 16.2), `hl` the highlight's own box: only a
popup box of the icon's size (`noteSize` square within `placeTol`) is a moved icon, as Save
and XFDF export write it — the highlight's own box (every file before Phase 16), and the
larger popup windows other tools place, often in the page margin (Acrobat: 180 × 120 right
of the page), give `none` (the default place). Otherwise as `iconFromBox`. -/
def iconFromPopup (pb : Box) (qs : List Box) (popup : Box) (hl : Option Box) : Option Pt :=
  let sq := nearPt ⟨popup.urx - popup.llx, popup.ury - popup.lly⟩ ⟨noteSize, noteSize⟩
  let isHl := hl.any fun h => nearPt (cornerOf popup) (cornerOf h) &&
    nearPt ⟨popup.urx, popup.lly⟩ ⟨h.urx, h.lly⟩
  if !sq || isHl then none else iconFromBox pb qs popup

/-- Whether note `m` has an icon moved away from its default place (a quad-anchored note
whose icon the reader dragged, task 16.2; the shells then draw a dashed leader line from the
icon to the first quad). -/
def Mark.iconMoved (m : Mark) : Bool :=
  match m.kind with
  | .note _ (.quads (_ :: _) (some _)) => true
  | _ => false

/-- The `/QuadPoints` of a mark: per quad `x1 y1 x2 y2 x3 y3 x4 y4` = upper-left,
upper-right, lower-left, lower-right (the order PDF.js and Acrobat write and read). -/
def Mark.quadPoints (m : Mark) : List Rat :=
  m.quads.flatMap fun b => [b.llx, b.ury, b.urx, b.ury, b.llx, b.lly, b.urx, b.lly]

/-- The `/Rect` of the annotation (task 9.5b): the union of the quads, and for a note its
icon box (the page box `pb` places the icon). -/
def Mark.rect (pb : Box) (m : Mark) : Option Box :=
  match m.kind with
  | .highlight qs => unionAll qs
  | .note _ _ => m.iconBox pb
  | _ => m.box

/-! ## Store -/

/-- The marks of one document: creation order (later marks are drawn on top) and the next
fresh id. -/
structure Store where
  /-- Marks, oldest first. -/
  marks : Array Mark := #[]
  /-- The id the next mark gets (larger than every id in `marks`). -/
  nextId : Nat := 1
  /-- Ids of the marks that are stored in the open file (read back on open or written by a
  save, task 9.5c). They are drawn by the renderer from their appearance streams (after an
  edit, from the viewer's preview of the next save, task 9.5g). -/
  saved : List Nat := []
  /-- The saved marks as they are in the file (task 9.5g: what edits are compared with). -/
  base : List Mark := []
  deriving Inhabited

/-- Adds a mark of `kind` on `page` in `color`; returns the store and the new mark's id. -/
def Store.add (s : Store) (page : Nat) (color : Color) (kind : Kind) : Store × Nat :=
  ({ s with marks := s.marks.push ⟨s.nextId, page, color, kind⟩, nextId := s.nextId + 1 },
    s.nextId)

/-- The new mark gets the store's next id. -/
theorem Store.add_id (s : Store) (p : Nat) (c : Color) (k : Kind) :
    (s.add p c k).2 = s.nextId := rfl

/-- Adding a mark advances the next id, so ids are never reused. -/
theorem Store.add_next (s : Store) (p : Nat) (c : Color) (k : Kind) :
    (s.add p c k).1.nextId = s.nextId + 1 := rfl

/-- Adds a highlight over `quads`; `none` when there are no quads. -/
def Store.addHighlight (s : Store) (page : Nat) (color : Color) (quads : List Box) :
    Option (Store × Nat) :=
  if quads.isEmpty then none else some (s.add page color (.highlight quads))

/-- Adds a note with `text` at `anchor`. -/
def Store.addNote (s : Store) (page : Nat) (color : Color) (text : String) (anchor : Anchor) :
    Store × Nat :=
  s.add page color (.note text anchor)

/-- Whether page point `p` lies inside box `b` (borders included). -/
def boxHasPt (b : Box) (p : Pt) : Bool :=
  b.llx ≤ p.x && p.x ≤ b.urx && b.lly ≤ p.y && p.y ≤ b.ury

/-- Where a new note anchors (task 10.17). `sel` are the highlight boxes of the current text
selection on the page under `click` (empty: none). Without a click (Edit → Add note…, the
selection bubble's Add comment) a selection is commented on (`.quads sel`); with a click
(right-click → Add note…) the note goes at the clicked point unless the click is inside the
selection's boxes, so a note on an empty spot never becomes a comment on far-away text.
`none`: no selection and no click (the caller picks the window centre). -/
def noteAnchor (sel : List Box) (click : Option Pt) : Option Anchor :=
  match click with
  | none => if sel.isEmpty then none else some (.quads sel none)
  | some p => if sel.any (boxHasPt · p) then some (.quads sel none) else some (.point p)

private def isQuads : Option Anchor → Bool
  | some (.quads _ _) => true
  | _ => false

private def isPoint : Option Anchor → Bool
  | some (.point _) => true
  | _ => false

#guard isQuads (noteAnchor [⟨0, 0, 10, 10⟩] none)
#guard (noteAnchor [] none).isNone
#guard isQuads (noteAnchor [⟨0, 0, 10, 10⟩] (some ⟨5, 5⟩))
#guard isQuads (noteAnchor [⟨0, 0, 10, 10⟩, ⟨0, 20, 10, 30⟩] (some ⟨10, 25⟩))
#guard isPoint (noteAnchor [⟨0, 0, 10, 10⟩] (some ⟨50, 50⟩))
#guard isPoint (noteAnchor [⟨0, 0, 10, 10⟩, ⟨0, 20, 10, 30⟩] (some ⟨5, 15⟩))
#guard isPoint (noteAnchor [] (some ⟨5, 5⟩))

/-- Puts back a mark read from a file with its own id (task 9.5c): replaces a mark with the
same id, and keeps `nextId` above every id. -/
def Store.restore (s : Store) (m : Mark) : Store :=
  { s with marks := (s.marks.filter (·.id != m.id)).push m,
           nextId := max s.nextId (m.id + 1) }

/-- `ms.foldl Store.restore s` in one pass (task 13.45; `restore` filters the whole store per
mark, so the fold was quadratic): a mark of `ms` stays when no later mark of `ms` has its id, a
mark of `s` when no mark of `ms` has its id; the kept marks of `s` come first, then those of
`ms`, each in their order. `O((|s| + |ms|) log |ms|)`. -/
def Store.restoreAll (s : Store) (ms : List Mark) : Store :=
  -- Newest first: the ids seen so far are those of later marks.
  let (seen, kept) := ms.reverse.foldl (fun (acc : Std.TreeSet Nat compare × List Mark) m =>
      if acc.1.contains m.id then acc else (acc.1.insert m.id, m :: acc.2)) (∅, [])
  { s with marks := s.marks.filter (!seen.contains ·.id) ++ kept.toArray,
           nextId := ms.foldl (fun n m => max n (m.id + 1)) s.nextId }

/-- Whether mark `id` is stored in the open file (task 9.5c). -/
def Store.isSaved (s : Store) (id : Nat) : Bool := s.saved.contains id

/-- The saved ids as an ordered set (task 13.45: `isSaved` for every mark at once). -/
def Store.savedSet (s : Store) : Std.TreeSet Nat compare :=
  s.saved.foldl (fun t i => t.insert i) ∅

/-- The comment notes of the store as `(page, id)` pairs (task 13.55): `(h.page, c.id)` for
every non-note `h` with `cm h = some c`. With `cm` = `commentOf` (or the one-pass
`Xfdf.CommentIndex.ofStore s |>.commentOf`, which agrees with it) note `m` is a comment
(`isCommentSpec`: some non-note of `m`'s page has `m` as its comment) iff the pair
`(m.page, m.id)` is in the set (`MarkFacts.isComment`). One pass, `O(n log n)` plus `cm`. -/
def Store.commentPairs (s : Store) (cm : Mark → Option Mark) :
    Std.TreeSet (Nat × Nat) lexOrd.compare :=
  s.marks.foldl (fun t h =>
    if h.isNote then t
    else match cm h with
      | some c => t.insert (h.page, c.id)
      | none => t) ∅

/-- What drawing or listing the marks of a page asks of each mark (task 13.55: once per draw,
instead of `isSaved`, a scan of `saved`, and `isComment`, a scan of the page, per mark). -/
structure MarkFacts where
  /-- `Store.savedSet`. -/
  saved : Std.TreeSet Nat compare
  /-- `Store.commentPairs`. -/
  comments : Std.TreeSet (Nat × Nat) lexOrd.compare

/-- The `MarkFacts` of a store, given its `commentOf` lookup `cm` (`commentPairs`). -/
def Store.markFacts (s : Store) (cm : Mark → Option Mark) : MarkFacts :=
  ⟨s.savedSet, s.commentPairs cm⟩

/-- `Store.isSaved` from the facts. -/
def MarkFacts.isSaved (f : MarkFacts) (id : Nat) : Bool := f.saved.contains id

/-- `Store.isComment` from the facts. -/
def MarkFacts.isComment (f : MarkFacts) (m : Mark) : Bool :=
  m.isNote && f.comments.contains (m.page, m.id)

/-- The ids of the store's marks as an ordered set (task 13.45). -/
def Store.idSet (s : Store) : Std.TreeSet Nat compare :=
  s.marks.foldl (fun t m => t.insert m.id) ∅

/-- The file state of each saved mark by id: the first entry of `base` with that id (what
`base.find?` returns; task 13.45). -/
def Store.baseIndex (s : Store) : Std.TreeMap Nat Mark compare :=
  s.base.foldl (fun t b => t.insertIfNew b.id b) ∅

/-- The marks not yet stored in the file, oldest first (what Save writes, task 9.5c).
`O(n log n)` (task 13.45); `unsavedSpec` is the scan-based definition. -/
def Store.unsaved (s : Store) : List Mark :=
  let sv := s.savedSet
  (s.marks.filter (!sv.contains ·.id)).toList

/-- The specification of `unsaved` (the original definition: `isSaved` scans `saved` per
mark). Kept for the equality guards. -/
def Store.unsavedSpec (s : Store) : List Mark :=
  (s.marks.filter (!s.isSaved ·.id)).toList

/-- The mark with id `id`. -/
def Store.find? (s : Store) (id : Nat) : Option Mark :=
  s.marks.find? (·.id == id)

/-- Whether two kinds agree in everything Save writes: a highlight's quads; a note's text,
quads, point and moved icon place (task 16.2: moving a note is a change); free text's text,
position, size and colour; ink's strokes, thickness, opacity and colour. -/
def Kind.same : Kind → Kind → Bool
  | .highlight a, .highlight b => a == b
  | .note t a, .note u b =>
    t == u && (match a, b with
      | .quads x i, .quads y j => x == y && i == j
      | .point p, .point q => p == q
      | _, _ => false)
  | .freeText t p z c, .freeText u q y d => t == u && p == q && z == y && c == d
  | .ink s w o c, .ink t v p d => s == t && w == v && o == p && c == d
  | _, _ => false

/-- Whether two marks are the same in everything Save writes (id, page, colour, kind with its
text, quads, position, strokes, sizes and colours). -/
def Mark.same (a b : Mark) : Bool :=
  a.id == b.id && a.page == b.page && a.color == b.color && a.kind.same b.kind

/-- Saved marks that differ from their state in the file (recoloured, text edited; 9.5g).
`O(n log n)` (task 13.45: `savedSet`, `baseIndex`); `changedSavedSpec` is the scan-based
definition. -/
def Store.changedSaved (s : Store) : List Mark :=
  let sv := s.savedSet
  let bx := s.baseIndex
  (s.marks.filter fun m => sv.contains m.id &&
    match bx.get? m.id with
    | some b => !m.same b
    | none => false).toList

/-- The specification of `changedSaved` (the original definition: `saved` and `base` scanned
per mark). Kept for the equality guards. -/
def Store.changedSavedSpec (s : Store) : List Mark :=
  (s.marks.filter fun m => s.isSaved m.id &&
    match s.base.find? (·.id == m.id) with
    | some b => !m.same b
    | none => false).toList

/-- Ids of saved marks that were deleted (9.5g). `O(n log n)` (task 13.45: `idSet`);
`deletedSavedSpec` is the scan-based definition. -/
def Store.deletedSaved (s : Store) : List Nat :=
  let ids := s.idSet
  s.saved.filter (!ids.contains ·)

/-- The specification of `deletedSaved` (the original definition: `find?` per saved id). Kept
for the equality guards. -/
def Store.deletedSavedSpec (s : Store) : List Nat :=
  s.saved.filter fun id => (s.find? id).isNone

/-- Whether there are unsaved changes: new marks, or saved marks changed or deleted (the
title's `*`, the prompt on close/quit/open). `O(n log n)` (task 13.45); `dirtySpec` is the
scan-based definition. -/
def Store.dirty (s : Store) : Bool :=
  let sv := s.savedSet
  s.marks.any (!sv.contains ·.id) || !s.changedSaved.isEmpty || !s.deletedSaved.isEmpty

/-- The specification of `dirty` (the original definition). Kept for the equality guards. -/
def Store.dirtySpec (s : Store) : Bool :=
  s.marks.any (!s.isSaved ·.id) || !s.changedSavedSpec.isEmpty || !s.deletedSavedSpec.isEmpty

/-- The number of unsaved changes (new, changed and deleted marks). -/
def Store.pending (s : Store) : Nat :=
  s.unsaved.length + s.changedSaved.length + s.deletedSaved.length

/-- The store of the marks read back from a file (task 9.5c): each restored with its own id
(`restore`, later duplicates of an id replace earlier ones), all of them saved. One pass
(`restoreAll`, task 13.45); `loadSpec` is the original fold of `restore`. -/
def Store.load (ms : List Mark) : Store :=
  let s := ({} : Store).restoreAll ms
  { s with saved := (s.marks.map (·.id)).toList, base := s.marks.toList }

/-- The specification of `load` (the original definition: `restore` per mark, each filtering
the store). Kept for the equality guards. -/
def Store.loadSpec (ms : List Mark) : Store :=
  let s := ms.foldl Store.restore {}
  { s with saved := (s.marks.map (·.id)).toList, base := s.marks.toList }

/-- Whether `m` is a note anchored to exactly the quads `qs`, wherever its icon is (task
16.2: a moved comment keeps its tie). -/
def Mark.anchoredTo (qs : List Box) (m : Mark) : Bool :=
  match m.kind with
  | .note _ (.quads qs' _) => qs' == qs
  | _ => false

/-- The note of page `page` anchored to exactly the quads `qs` (the comment of a highlight
over `qs`, task 9.8), the newest first. -/
def Store.noteOn (s : Store) (page : Nat) (qs : List Box) : Option Nat :=
  ((s.marks.filter (·.page == page)).toList.reverse.find? (Mark.anchoredTo qs)).map (·.id)

/-- Removes the mark `id` (nothing when absent). -/
def Store.remove (s : Store) (id : Nat) : Store :=
  { s with marks := s.marks.filter (·.id != id) }

/-- The comment of highlight `h` (task 9.5g): the newest note on its page anchored to exactly
its quads (`noteOn`), when its text is not empty. Save writes it into the highlight
(`/Contents` + `/Popup`, as pdf.js). -/
def Store.commentOf (s : Store) (h : Mark) : Option Mark :=
  if h.isNote || h.quads.isEmpty then none
  else
    match (s.noteOn h.page h.quads).bind s.find? with
    | some n => if n.text.isEmpty then none else some n
    | none => none

/-- Whether note `m` is the comment of a highlight of the store (`commentOf`; `isCommentSpec`).
Task 13.45: the viewer asks this for every saved note it draws, and the original ran
`commentOf` (a scan of the store) for every highlight of the page. Here: the first mark with
`m`'s id has a text (what `commentOf` checks of the note it finds), and some note of the page
with `m`'s id is anchored to quads `qs` (not empty) such that the newest note of the page on
`qs` has `m`'s id (`noteOn`) and a non-note of the page has exactly the quads `qs` (a
highlight). One scan of the page per mark of the page with `m`'s id (one for unique ids). -/
def Store.isComment (s : Store) (m : Mark) : Bool :=
  m.isNote && (match s.find? m.id with
    | some n => !n.text.isEmpty
    | none => false) &&
    let ms := (s.marks.filter (·.page == m.page)).toList
    let rev := ms.reverse
    ms.any fun n => n.id == m.id &&
      match n.kind with
      | .note _ (.quads qs _) =>
        !qs.isEmpty &&
        ((rev.find? fun k => match k.kind with
            | .note _ (.quads qs' _) => qs' == qs
            | _ => false).map (·.id)) == some m.id &&
        ms.any fun h => !h.isNote && h.quads == qs
      | _ => false

/-- The specification of `isComment` (the original definition: `commentOf` of every non-note
of the page). Kept for the equality guards. -/
def Store.isCommentSpec (s : Store) (m : Mark) : Bool :=
  m.isNote && s.marks.any fun h => !h.isNote && h.page == m.page &&
    ((s.commentOf h).map (·.id)) == some m.id

/-- Removes mark `id` and, for a highlight, its comment (`noteOn`; task 9.5g: deleting a
highlight deletes its comment note / popup). -/
def Store.removeWithComment (s : Store) (id : Nat) : Store :=
  match s.find? id with
  | some m =>
    if m.isNote || m.quads.isEmpty then s.remove id
    else
      match s.noteOn m.page m.quads with
      | some n => (s.remove id).remove n
      | none => s.remove id
  | none => s

/-- What closing a note's popup without its Save button does (task 9.r12). -/
inductive Unsaved where
  /-- Keep the note as stored; the popup's edits are discarded. -/
  | keep
  /-- Save the popup's text into the note (the Save path). -/
  | save (text : String)
  /-- Remove the note (the popup's Delete path; a highlight's comment goes, the highlight stays). -/
  | delete
  deriving DecidableEq, Repr

/-- Closing the popup of note `id` showing `shown` without its Save button — Escape, Cancel or
the window's close button (task 9.r12, the human's rule of 2026-11-23). A note whose stored
text is empty (or white space) is still new: it gets the popup's text when that has more than
white space, else it is removed. A note with a stored text keeps it (Escape cancels the
edits, even when the popup was cleared). A missing mark, or one that is not a note: nothing. -/
def Store.onUnsavedClose (s : Store) (id : Nat) (shown : String) : Unsaved :=
  match s.find? id with
  | some m =>
    if !m.isNote || !m.text.trimAscii.isEmpty then .keep
    else if shown.trimAscii.isEmpty then .delete
    else .save shown
  | none => .keep

/-- Changes the colour of mark `id`. -/
def Store.recolor (s : Store) (id : Nat) (c : Color) : Store :=
  { s with marks := s.marks.map fun m => if m.id == id then { m with color := c } else m }

/-- Replaces the text of note or free text `id` (other marks are left alone). -/
def Store.setText (s : Store) (id : Nat) (t : String) : Store :=
  { s with marks := s.marks.map fun m =>
      if m.id == id then
        match m.kind with
        | .note _ a => { m with kind := .note t a }
        | .freeText _ p z c => { m with kind := .freeText t p z c }
        | _ => m
      else m }

/-- Changes mark `id` with `f` on its kind. -/
def Store.mapKind (s : Store) (id : Nat) (f : Kind → Kind) : Store :=
  { s with marks := s.marks.map fun m => if m.id == id then { m with kind := f m.kind } else m }

/-- Sets the colour of free text or ink `id`. -/
def Store.setRgb (s : Store) (id : Nat) (c : Rgb) : Store :=
  s.mapKind id fun
    | .freeText t p z _ => .freeText t p z c
    | .ink ss w o _ => .ink ss w o c
    | k => k

/-- Sets the font size of free text `id`, or the thickness of ink `id`. -/
def Store.setSize (s : Store) (id : Nat) (n : Nat) : Store :=
  s.mapKind id fun
    | .freeText t p _ c => .freeText t p n c
    | .ink ss _ o c => .ink ss n o c
    | k => k

/-- Sets the opacity (percent) of ink `id`. -/
def Store.setOpacity (s : Store) (id : Nat) (o : Nat) : Store :=
  s.mapKind id fun
    | .ink ss w _ c => .ink ss w o c
    | k => k

/-- Appends a stroke to ink `id` (task 9.9: the strokes of one drawing session form one
mark). -/
def Store.addStroke (s : Store) (id : Nat) (st : List Pt) : Store :=
  s.mapKind id fun
    | .ink ss w o c => .ink (ss ++ [st]) w o c
    | k => k

/-- Moves free text or ink `id` by `(dx, dy)` page units. -/
def Store.translate (s : Store) (id : Nat) (dx dy : Rat) : Store :=
  let mv (p : Pt) : Pt := ⟨p.x + dx, p.y + dy⟩
  s.mapKind id fun
    | .freeText t p z c => .freeText t (mv p) z c
    | .ink ss w o c => .ink (ss.map (·.map mv)) w o c
    | k => k

/-- Moves the icon of note `m` by `(dx, dy)` page units on page box `pb` (task 16.2; see
`Store.moveNote`). A quad note whose icon lands on its default place (`homeCorner`) gets
`icon := none` again, so moving a note there and back leaves it as it was. -/
def Mark.moveIcon (pb : Box) (dx dy : Rat) (m : Mark) : Mark :=
  match m.iconBox pb, m.kind with
  | some ib, .note t (.point _) => { m with kind := .note t (.point ⟨ib.llx + dx, ib.ury + dy⟩) }
  | some ib, .note t (.quads qs _) =>
    let p : Pt := ⟨ib.llx + dx, ib.ury + dy⟩
    { m with kind := .note t (.quads qs (if homeCorner pb qs == some p then none else some p)) }
  | _, _ => m

/-- Moves note `id` by `(dx, dy)` page units (task 16.2, dragging its icon): the new upper-left
corner is the icon's current corner on page box `pb` (`iconBox`, so after the clamp into the
page — an icon stuck at the edge answers the drag at once) plus the delta. A point note moves
its point; a quad-anchored note keeps its quads (and so its tie to a highlight, `noteOn`) and
moves only its icon. Other marks, and a note without an icon, are left alone. -/
def Store.moveNote (s : Store) (pb : Box) (id : Nat) (dx dy : Rat) : Store :=
  { s with marks := s.marks.map fun m => if m.id == id then m.moveIcon pb dx dy else m }

/-- **Moving an icon keeps what ties the note** (task 16.2): its id, page, colour, kind (a
note stays a note), quads and text. -/
theorem Mark.moveIcon_keeps (pb : Box) (dx dy : Rat) (m : Mark) :
    (m.moveIcon pb dx dy).id = m.id ∧ (m.moveIcon pb dx dy).page = m.page ∧
    (m.moveIcon pb dx dy).color = m.color ∧ (m.moveIcon pb dx dy).isNote = m.isNote ∧
    (m.moveIcon pb dx dy).quads = m.quads ∧ (m.moveIcon pb dx dy).text = m.text := by
  unfold Mark.moveIcon
  split <;> simp_all [Mark.quads, Mark.text, Mark.isNote]

/-- **Only notes move**: `moveIcon` leaves a highlight, free text or ink unchanged. -/
theorem Mark.moveIcon_not_note (pb : Box) (dx dy : Rat) (m : Mark) (h : m.isNote = false) :
    m.moveIcon pb dx dy = m := by
  unfold Mark.moveIcon
  split <;> simp_all [Mark.isNote]

/-- `moveNote` changes no mark other than `id`, and keeps every mark's id (so the store's
order, the ids and `nextId` stay). -/
theorem Store.moveNote_ids (s : Store) (pb : Box) (id : Nat) (dx dy : Rat) :
    (s.moveNote pb id dx dy).marks.map (·.id) = s.marks.map (·.id) ∧
    (s.moveNote pb id dx dy).nextId = s.nextId := by
  refine ⟨?_, rfl⟩
  simp only [Store.moveNote, Array.map_map]
  congr 1
  funext m
  simp only [Function.comp]
  split
  · exact (Mark.moveIcon_keeps pb dx dy m).1
  · rfl

/-- **Moving a non-note is the identity**: when no mark `id` is a note, `moveNote` leaves
the store as it was. -/
theorem Store.moveNote_not_note (s : Store) (pb : Box) (id : Nat) (dx dy : Rat)
    (h : ∀ m ∈ s.marks, m.id = id → m.isNote = false) : s.moveNote pb id dx dy = s := by
  cases s with
  | mk marks nextId saved base =>
    simp only [Store.moveNote, Store.mk.injEq, and_true]
    conv => rhs; rw [← Array.map_id marks]
    apply Array.map_congr_left
    intro m hm
    split
    · next he => exact Mark.moveIcon_not_note pb dx dy m (h m hm (by simpa using he))
    · rfl

/-- **A moved comment keeps its tie** (Decisions 16.1(a)): `noteOn` (and so `commentOf`,
`isComment` and `removeWithComment`'s choice of comment) is unchanged by `moveNote`. -/
theorem Store.moveNote_noteOn (s : Store) (pb : Box) (id : Nat) (dx dy : Rat) (page : Nat)
    (qs : List Box) : (s.moveNote pb id dx dy).noteOn page qs = s.noteOn page qs := by
  have ha (m : Mark) : (m.moveIcon pb dx dy).anchoredTo qs = m.anchoredTo qs := by
    unfold Mark.moveIcon
    split <;> simp_all [Mark.anchoredTo]
  have hk := fun m => Mark.moveIcon_keeps pb dx dy m
  let f : Mark → Mark := fun m => if m.id == id then m.moveIcon pb dx dy else m
  have hf (m : Mark) : (f m).anchoredTo qs = m.anchoredTo qs ∧ (f m).page = m.page ∧
      (f m).id = m.id := by
    simp only [f]; split
    · exact ⟨ha m, (hk m).2.1, (hk m).1⟩
    · exact ⟨rfl, rfl, rfl⟩
  show (((s.marks.map f).filter (·.page == page)).toList.reverse.find? (Mark.anchoredTo qs)).map
      (·.id) = _
  have hp : ((·.page == page) ∘ f) = (·.page == page) := funext fun m => by
    simp [Function.comp, (hf m).2.1]
  have hq : (Mark.anchoredTo qs ∘ f) = Mark.anchoredTo qs := funext fun m => (hf m).1
  have hi : ((·.id) ∘ f) = (·.id) := funext fun m => (hf m).2.2
  simp only [Store.noteOn, Array.filter_map, hp, Array.toList_map, ← List.map_reverse,
    List.find?_map, hq, Option.map_map, hi]

/-- The marks of page `p`, oldest first. -/
def Store.onPage (s : Store) (p : Nat) : List Mark :=
  (s.marks.filter (·.page == p)).toList

/-- Whether box `b` contains the point `p` (borders included). -/
def Box.contains (b : Box) (p : Pt) : Bool :=
  decide (b.llx ≤ p.x) && decide (p.x ≤ b.urx) && decide (b.lly ≤ p.y) && decide (p.y ≤ b.ury)

/-- The topmost mark of page `page` under the page point `pt` (page box `pb` for note icons):
note icons first (they are drawn above the highlights), then quads, later marks before
earlier ones; on the quads of a highlight with a comment (a note anchored to the same quads)
the highlight. -/
def Store.hitAt (s : Store) (pb : Box) (page : Nat) (pt : Pt) : Option Nat :=
  let ms := (s.onPage page).reverse
  let icon := ms.find? fun m =>
    (m.iconBox pb).any (Box.contains · pt) || m.box.any (Box.contains · pt)
  let quad := ms.find? fun m => m.quads.any (Box.contains · pt)
  -- On the quads of a commented highlight (a note anchored to exactly its quads, task 9.8)
  -- the highlight wins; the comment is reached through its icon.
  let quad := quad.map fun m =>
    if m.isNote then (ms.find? fun h => !h.isNote && h.quads == m.quads).getD m else m
  (icon <|> quad).map (·.id)

/-! ## The readers' annotation cap at add time (task 13.42, fuzz finding F5) -/

/-- **The annotation dictionaries Save writes per page** for the store's marks (task 13.42),
as `Save.edits` → `Core.Write.Annots.writeEdits` writes them: a highlight with a comment 2
(`/Highlight` and its `/Popup`, rule A3), a comment note 0 (it is written into its highlight),
every other mark 1. `cm` is the store's `commentOf` lookup (`Store.commentOf`, or the one-pass
`Xfdf.CommentIndex.ofStore s |>.commentOf` that agrees with it). One pass, `O(n log n)` plus
`cm`. -/
def Store.slotsByPage (s : Store) (cm : Mark → Option Mark) : Std.TreeMap Nat Nat compare :=
  let pairs := s.commentPairs cm
  s.marks.foldl (fun t m =>
    let k := if m.isNote then (if pairs.contains (m.page, m.id) then 0 else 1)
      else if (cm m).isSome then 2 else 1
    t.insert m.page (t.getD m.page 0 + k)) ∅

/-- `slotsByPage` of one page. -/
def Store.pageSlots (s : Store) (cm : Mark → Option Mark) (p : Nat) : Nat :=
  (s.slotsByPage cm).getD p 0

/-- **The add-time cap check** (task 13.42): the first page of `pages` on which the store's
marks (`slotsByPage`) plus the page's `others` (annotations of the file on that page that the
store does not write: other programs' annotations) exceed the readers' cap `Annot.maxAnnots`
(`Core.Write.Annots.fitsCap`, the writer's own arithmetic, rule A16), with that total; `none`
when they all fit. The viewers call it on the store *after* an add, with the added mark's page,
and refuse the add when it answers. -/
def Store.overCap (s : Store) (cm : Mark → Option Mark) (others : Nat → Nat)
    (pages : List Nat) : Option (Nat × Nat) :=
  let t := s.slotsByPage cm
  pages.findSome? fun p =>
    let n := t.getD p 0
    if Write.Annots.fitsCap (others p) n then none else some (p, others p + n)

/-- The pages of the marks with ids `ids`, each once, ascending (the pages an import adds to,
for `overCap`). `O(n log n)`. -/
def Store.pagesOf (s : Store) (ids : List Nat) : List Nat :=
  let idT : Std.TreeSet Nat compare := ids.foldl (fun t i => t.insert i) ∅
  (s.marks.foldl (fun (t : Std.TreeSet Nat compare) m =>
    if idT.contains m.id then t.insert m.page else t) ∅).toList

/-- Why an add past the cap (`overCap`) is refused: page index `p` would hold `n`
annotations. -/
def capReason (p n : Nat) : String :=
  s!"page {p + 1} would hold {n} annotations, more than the {Annot.maxAnnots} a PDF reader \
    here reads back (Save would refuse it)"

/-- The status-line refusal of an add past the cap (`overCap`): `what` was not added
(`capReason`). -/
def capRefusal (what : String) (p n : Nat) : String := s!"{what} not added: {capReason p n}"

/-- **The add-time cap check of both shells** (tasks 13.42, 13.59): `none` when the store `s`
(the store *after* adding `what` on page `p`) stays within the readers' cap on that page
(`overCap` with `cm` and the page's annotations the store does not write, `others` — the worker
facts' `DocFacts.othersOn`), else the refusal text (`capRefusal`). The Tk viewer
(`Viewer.capCheck`) and the C API (`FfiMarks.added`) call exactly this, so tests check the
viewers' decision through it. -/
def Store.capCheck (s : Store) (cm : Mark → Option Mark) (others : Nat → Nat) (what : String)
    (p : Nat) : Option String :=
  (s.overCap cm others [p]).map fun (q, n) => capRefusal what q n

#guard capRefusal "note" 0 4097 =="note not added: page 1 would hold 4097 annotations, more \
  than the 4096 a PDF reader here reads back (Save would refuse it)"

/-- A store of `n` highlights on page 0 (for the guards below). -/
private def capStore (n : Nat) : Store :=
  (List.range n).foldl (fun s (i : Nat) =>
    (s.add 0 .yellow (.highlight [⟨(i : Rat), 0, (i : Rat) + 1, 1⟩])).1) {}

-- A highlight with its comment takes two slots, the comment note none; a free note one.
#guard
  let s := (capStore 1).addNote 0 .green "hi" (.quads [⟨0, 0, 1, 1⟩] none) |>.1
  let s := s.addNote 0 .green "free" (.point ⟨5, 5⟩) |>.1
  s.pageSlots s.commentOf 0 == 3 && s.pageSlots s.commentOf 1 == 0
-- An empty comment note is no comment: written on its own (the highlight has no popup).
#guard
  let s := (capStore 1).addNote 0 .green "" (.quads [⟨0, 0, 1, 1⟩] none) |>.1
  s.pageSlots s.commentOf 0 == 2
-- At cap − 1 one more mark fits, the next does not (others on the page count too).
#guard (capStore (Annot.maxAnnots - 1)).overCap (fun _ => none) (fun _ => 0) [0] == none
#guard (capStore Annot.maxAnnots).overCap (fun _ => none) (fun _ => 0) [0] == none
#guard (capStore (Annot.maxAnnots + 1)).overCap (fun _ => none) (fun _ => 0) [0] ==
  some (0, Annot.maxAnnots + 1)
#guard (capStore 2).overCap (fun _ => none) (fun _ => Annot.maxAnnots - 1) [0] ==
  some (0, Annot.maxAnnots + 1)
#guard (capStore 2).overCap (fun _ => none) (fun _ => Annot.maxAnnots - 1) [1] == none
-- The pages an import adds to: each once, ascending.
#guard ((capStore 3).add 2 .yellow (.highlight [⟨0, 0, 1, 1⟩])).1.pagesOf [4, 1, 9] == [0, 2]

/-! ## Undo and redo (task 10.7) -/

/-- Depth of the undo history: at most this many edits can be undone (older ones are
forgotten). Each entry is the store's mark array before an edit; the arrays share their marks,
so an entry costs one pointer per mark — 100 entries of a document with a thousand marks stay
well under a megabyte, and 100 steps is more than a reader retraces (PDF.js keeps 128). -/
def historyCap : Nat := 100

/-- Whether two marks are identical (`Mark.same`; since task 16.2 `Kind.same` compares a
note's point and icon place too, so nothing is left to add). -/
def Mark.identical (a b : Mark) : Bool := a.same b

/-- Whether two mark arrays are identical, mark by mark (`Mark.identical`). -/
def sameMarks (a b : Array Mark) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all fun (x, y) => x.identical y

/-- The undo/redo history of a document's marks (task 10.7, Plan.md §6 Phase 10): snapshots
of `Store.marks`, the newest first. Only the marks are recorded, never `Store.saved`,
`Store.base` or `Store.nextId`: an undo puts back the marks as they were and leaves the saved
bookkeeping of 9.5g alone, so `Store.dirty` compares the restored marks with the file —
undoing every edit since the open (or the last save) makes the document clean again, undoing
the deletion of a saved mark brings it back as saved and unchanged, and ids stay fresh
(`nextId` never goes back). -/
structure History where
  /-- Mark arrays before each recorded edit, the newest first (what Undo goes back to). -/
  past : List (Array Mark) := []
  /-- Mark arrays undone, the most recently undone first (what Redo goes forward to). -/
  future : List (Array Mark) := []
  /-- The marks as last recorded (the store's marks after the newest edit). -/
  last : Array Mark := #[]
  /-- The newest entry is open for merging (a slider drag in progress, `record` with
  `merge`). -/
  merging : Bool := false
  deriving Inhabited

/-- The empty history of a store whose marks are `ms` (on open). -/
def History.start (ms : Array Mark) : History := { last := ms }

/-- Records the store's marks `ms` after an edit: nothing when they are identical to `last`
(`sameMarks`); else the marks before the edit (`last`) become the newest undo step (the oldest
beyond `historyCap` is dropped) and redo is cleared (a new edit ends the redo branch). With
`merge`, while the newest step is still open (`merging`), the change joins it instead (the
steps of one slider drag are one undo step); `seal` closes it. -/
def History.record (h : History) (ms : Array Mark) (merge : Bool := false) : History :=
  if sameMarks h.last ms then h
  else if merge && h.merging && !h.past.isEmpty then { h with last := ms, future := [] }
  else { past := (h.last :: h.past).take historyCap, future := [], last := ms, merging := merge }

/-- Closes the newest step for merging (a new slider press starts a step of its own). -/
def History.seal (h : History) : History := { h with merging := false }

/-- Whether there is an edit to undo. -/
def History.canUndo (h : History) : Bool := !h.past.isEmpty

/-- Whether there is an undone edit to redo. -/
def History.canRedo (h : History) : Bool := !h.future.isEmpty

/-- Undo on store `s` (whose marks are `last`): the store with the marks before the newest
edit, the current marks moved to the redo list; `none` when there is nothing to undo. -/
def History.undo (h : History) (s : Store) : Option (History × Store) :=
  match h.past with
  | [] => none
  | b :: rest =>
    some ({ past := rest, future := s.marks :: h.future, last := b, merging := false },
      { s with marks := b })

/-- Redo on store `s` (whose marks are `last`): the store with the marks of the most recently
undone edit, the current marks moved back to the undo list; `none` when there is nothing to
redo. -/
def History.redo (h : History) (s : Store) : Option (History × Store) :=
  match h.future with
  | [] => none
  | a :: rest =>
    some ({ past := s.marks :: h.past, future := rest, last := a, merging := false },
      { s with marks := a })

/-- The history's length bound: undo and redo steps together are at most `historyCap`. -/
def History.Bounded (h : History) : Prop := h.past.length + h.future.length ≤ historyCap

/-- **Undo after an edit gives back the store before it**: from a history in step with the
store `s` (`last = s.marks`), an edit that changes only the marks (to `ms`), recorded, then
undone, yields `s` itself — saved ids, file state and next id included. -/
theorem History.undo_record (h : History) (s : Store) (ms : Array Mark)
    (hl : h.last = s.marks) (hd : sameMarks s.marks ms = false) :
    ((h.record ms).undo { s with marks := ms }).map Prod.snd = some s := by
  cases s
  simp_all [History.record, History.undo, historyCap, List.take_succ_cons]

/-- **Redo after undo gives back the history and the store** (the history only closes its
merge step): when the history is in step with `s`, undoing then redoing returns `s`. -/
theorem History.redo_undo (h h' : History) (s s' : Store) (hl : h.last = s.marks)
    (hu : h.undo s = some (h', s')) : h'.redo s' = some (h.seal, s) := by
  cases h with
  | mk past future last merging =>
    cases past with
    | nil => simp [History.undo] at hu
    | cons b rest =>
      simp only [History.undo, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      cases s
      simp_all [History.redo, History.seal]

/-- **Undo after redo gives back the history and the store** (the history only closes its
merge step). -/
theorem History.undo_redo (h h' : History) (s s' : Store) (hl : h.last = s.marks)
    (hr : h.redo s = some (h', s')) : h'.undo s' = some (h.seal, s) := by
  cases h with
  | mk past future last merging =>
    cases future with
    | nil => simp [History.redo] at hr
    | cons a rest =>
      simp only [History.redo, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      cases s
      simp_all [History.undo, History.seal]

/-- The empty history is bounded. -/
theorem History.start_bounded (ms : Array Mark) : (History.start ms).Bounded := by
  simp [History.start, History.Bounded]

/-- **Recording keeps the history bounded** (`historyCap`). -/
theorem History.record_bounded (h : History) (ms : Array Mark) (merge : Bool)
    (hb : h.Bounded) : (h.record ms merge).Bounded := by
  unfold History.record History.Bounded at *
  split
  · exact hb
  · split
    · simp only [List.length_nil, Nat.add_zero]; omega
    · simp only [List.length_take, List.length_nil, Nat.add_zero]; omega

/-- **Undo keeps the history bounded** (one step moves from undo to redo). -/
theorem History.undo_bounded (h h' : History) (s s' : Store) (hb : h.Bounded)
    (hu : h.undo s = some (h', s')) : h'.Bounded := by
  cases h with
  | mk past future last merging =>
    cases past with
    | nil => simp [History.undo] at hu
    | cons b rest =>
      simp only [History.undo, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      simp only [History.Bounded, List.length_cons] at *
      omega

/-- **Redo keeps the history bounded** (one step moves from redo to undo). -/
theorem History.redo_bounded (h h' : History) (s s' : Store) (hb : h.Bounded)
    (hr : h.redo s = some (h', s')) : h'.Bounded := by
  cases h with
  | mk past future last merging =>
    cases future with
    | nil => simp [History.redo] at hr
    | cons a rest =>
      simp only [History.redo, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [History.Bounded, List.length_cons] at *
      omega

/-! ## Pixels -/

/-- `a · b / 255`, rounded (the multiply blend of two bytes). -/
def mul8 (a b : Nat) : UInt8 :=
  UInt8.ofNat ((a * b + 127) / 255)

/-- Byte `i` of `d` multiplied by `c` (`mul8`); `d` unchanged when `i` is out of range. -/
def mulAt (d : ByteArray) (i c : Nat) : ByteArray :=
  if h : i < d.size then d.set i (mul8 (d.get i h).toNat c) h else d

/-- Multiplies the pixels of `[x0, x1) × [y0, y1)` of an RGBA image of width `w` with the
colour `(r, g, b)` (alpha kept); columns at or beyond `w` and bytes outside the data are
skipped. -/
def multiplyRect (data : ByteArray) (w : Nat) (x0 y0 x1 y1 : Nat) (rgb : Nat × Nat × Nat) :
    ByteArray := Id.run do
  let (r, g, b) := rgb
  let mut d := data
  for y in [y0:y1] do
    for x in [x0:min x1 w] do
      let i := 4 * (y * w + x)
      d := mulAt (mulAt (mulAt d i r) (i + 1) g) (i + 2) b
  return d

/-- The pixel rectangle `(x0, y0, x1, y1)` (end exclusive, clipped to `w × h`) that a
page-space box covers on an image drawn at zoom `z`, rotation `rot` of page box `pb`
(`Geom.toScreen`, C2): the pixels whose centres lie in the box. `none` when empty. -/
def pixelRect (z : Rat) (rot : Doc.Rotation) (pb : Box) (w h : Nat) (b : Box) :
    Option (Nat × Nat × Nat × Nat) :=
  let p0 := toScreen z rot pb ⟨b.llx, b.lly⟩
  let p1 := toScreen z rot pb ⟨b.urx, b.ury⟩
  let cl (v : Rat) (n : Nat) : Nat := min n ((v + 1 / 2).floor.toNat)
  let x0 := cl (min p0.x p1.x) w
  let x1 := cl (max p0.x p1.x) w
  let y0 := cl (min p0.y p1.y) h
  let y1 := cl (max p0.y p1.y) h
  if x0 < x1 && y0 < y1 then some (x0, y0, x1, y1) else none

/-- The page image with the highlights of `ms` multiplied in (notes are canvas items, not
pixels). -/
def composite (z : Rat) (rot : Doc.Rotation) (pb : Box) (w h : Nat) (data : ByteArray)
    (ms : List Mark) : ByteArray :=
  ms.foldl (fun d m =>
    match m.kind with
    | .highlight qs => qs.foldl (fun d q =>
        match pixelRect z rot pb w h q with
        | some (x0, y0, x1, y1) => multiplyRect d w x0 y0 x1 y1 m.color.rgb
        | none => d) d
    | _ => d) data

/-- `pixelRect` on a **tile** (task 16.12): the pixel rectangle a page-space box covers on the
`w × h` window whose top-left corner is page-image pixel `(ox, oy)`, in the window's
coordinates (end exclusive, clipped to the window). For a window inside the page image it is
`pixelRect`'s rectangle on the whole image, moved by `(−ox, −oy)` and cut to the window (the
`#guard`s below), so a tile's marks land on the same pixels as on the whole page. -/
def pixelRectAt (z : Rat) (rot : Doc.Rotation) (pb : Box) (ox oy w h : Nat) (b : Box) :
    Option (Nat × Nat × Nat × Nat) :=
  let p0 := toScreen z rot pb ⟨b.llx, b.lly⟩
  let p1 := toScreen z rot pb ⟨b.urx, b.ury⟩
  let cl (v : Rat) (o n : Nat) : Nat := min n (((v + 1 / 2).floor - (o : Int)).toNat)
  let x0 := cl (min p0.x p1.x) ox w
  let x1 := cl (max p0.x p1.x) ox w
  let y0 := cl (min p0.y p1.y) oy h
  let y1 := cl (max p0.y p1.y) oy h
  if x0 < x1 && y0 < y1 then some (x0, y0, x1, y1) else none

/-- `composite` on a **tile** (task 16.12): the `w × h` window at page-image pixel `(ox, oy)`
with the highlights of `ms` multiplied in (`pixelRectAt`). On a window inside the page image
it equals the same crop of `composite` on the whole image (the `#guard` below). -/
def compositeAt (z : Rat) (rot : Doc.Rotation) (pb : Box) (ox oy w h : Nat) (data : ByteArray)
    (ms : List Mark) : ByteArray :=
  ms.foldl (fun d m =>
    match m.kind with
    | .highlight qs => qs.foldl (fun d q =>
        match pixelRectAt z rot pb ox oy w h q with
        | some (x0, y0, x1, y1) => multiplyRect d w x0 y0 x1 y1 m.color.rgb
        | none => d) d
    | _ => d) data

/-- The `w × h` window at `(ox, oy)` of an RGBA image of width `W` (for the `#guard`s). -/
def cropRgba (data : ByteArray) (W ox oy w h : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * w * h)
  for y in [oy:oy + h] do
    out := data.copySlice (4 * (y * W + ox)) out out.size (4 * w)
  return out

/-! ## Checks -/

private def pb : Box := ⟨0, 0, 612, 792⟩

private def q1 : Box := ⟨100, 698, 166, 708⟩
private def q2 : Box := ⟨100, 686, 111, 696⟩

private def sample : Store :=
  let s : Store := {}
  let (s, _) := (s.addHighlight 0 .yellow [q1, q2]).getD (s, 0)
  let (s, _) := s.addNote 0 .yellow "hello" (.point ⟨300, 400⟩)
  let (s, _) := (s.addHighlight 1 .green [q2]).getD (s, 0)
  let (s, _) := s.addNote 0 .blue "on text" (.quads [q2] none)
  s

#guard sample.marks.map (·.id) == #[1, 2, 3, 4] && sample.nextId == 5
#guard (sample.onPage 0).map (·.id) == [1, 2, 4] && (sample.onPage 1).map (·.id) == [3]
#guard ({} : Store).addHighlight 0 .red [] |>.isNone
-- Ids are never reused: removing the newest mark and adding again gives a fresh id.
#guard ((sample.remove 4).add 0 .red (.highlight [q1])).2 == 5
#guard (sample.remove 2).marks.map (·.id) == #[1, 3, 4]
#guard (sample.remove 9).marks.size == 4
-- Recolour and edit.
#guard ((sample.recolor 1 .pink).find? 1).map (·.color) == some .pink
#guard ((sample.recolor 1 .pink).find? 3).map (·.color) == some .green
#guard ((sample.setText 2 "new [text] $x").find? 2).map (·.text) == some "new [text] $x"
#guard ((sample.setText 1 "ignored").find? 1).map (·.isNote) == some false
-- Restoring a mark keeps its id and moves `nextId` past it.
#guard let s := sample.restore ⟨40, 0, .red, .highlight [q1]⟩
  s.nextId == 41 && s.marks.size == 5 && (s.add 0 .red (.note "" (.point ⟨0, 0⟩))).2 == 41
#guard (sample.restore ⟨1, 0, .red, .highlight [q2]⟩).marks.size == 4
-- Loaded marks are saved; new ones are not; ids continue after the loaded ones.
#guard let s := Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 1, .blue, .highlight [q2]⟩]
  !s.dirty && s.nextId == 8 && s.isSaved 3 && s.isSaved 7 &&
  let (s', id) := s.add 0 .yellow (.note "x" (.point ⟨0, 0⟩))
  id == 8 && s'.dirty && (s'.unsaved.map (·.id)) == [8] && s'.isSaved 7
#guard (Store.load [⟨2, 0, .red, .highlight [q1]⟩, ⟨2, 0, .green, .highlight [q1]⟩]).marks.size == 1
#guard sample.dirty && sample.unsaved.length == 4 && !({} : Store).dirty
-- Edits of saved marks make the store dirty (9.5g); undoing them makes it clean again.
#guard let s := Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 0, .blue, .note "x" (.quads [q1] none)⟩]
  !s.dirty && (s.recolor 7 .green).dirty && !((s.recolor 7 .green).recolor 7 .red).dirty &&
  (s.setText 3 "y").dirty && (s.setText 3 "y").pending == 1 &&
  (s.remove 3).deletedSaved == [3] && (s.removeWithComment 7).marks.size == 0 &&
  (s.removeWithComment 7).pending == 2
-- The comment of a highlight: the note on its quads with a text.
#guard let s := Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 0, .blue, .note "x" (.quads [q1] none)⟩]
  ((s.find? 7).bind s.commentOf |>.map (·.id)) == some 3 &&
  ((s.find? 3).map s.isComment) == some true &&
  (((s.setText 3 "").find? 7).bind (s.setText 3 "").commentOf).isNone
-- Closing a note popup without Save (9.r12): a new note takes the typed text or goes; a note
-- with a text keeps it; highlights and missing ids are left alone.
#guard let s := (sample.addNote 0 .yellow "" (.point ⟨1, 1⟩)).1
  s.onUnsavedClose 5 "" == .delete && s.onUnsavedClose 5 " \n\t " == .delete &&
  s.onUnsavedClose 5 "typed" == .save "typed" && s.onUnsavedClose 5 " x\n" == .save " x\n"
#guard sample.onUnsavedClose 2 "" == .keep && sample.onUnsavedClose 2 "other" == .keep
#guard sample.onUnsavedClose 1 "" == .keep && sample.onUnsavedClose 9 "" == .keep
#guard ((sample.setText 4 "  ").onUnsavedClose 4 "") == .delete
-- An empty comment goes with `remove`, its highlight stays (the Delete path, `removeWithComment`).
#guard let s := Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 0, .blue, .note "" (.quads [q1] none)⟩]
  s.onUnsavedClose 3 "" == .delete && ((s.removeWithComment 3).marks.map (·.id)) == #[7] &&
  (s.removeWithComment 3).dirty
-- `/NM` names.
#guard ((sample.find? 3).map Mark.nm) == some "safepdf-mark-3"
#guard idOfNm "safepdf-mark-17" == some 17 && idOfNm "other-17" == none &&
  idOfNm "safepdf-mark-" == none
-- Quad points: upper-left, upper-right, lower-left, lower-right.
#guard ((sample.find? 1).map Mark.quadPoints) ==
  some [100, 708, 166, 708, 100, 698, 166, 698, 100, 696, 111, 696, 100, 686, 111, 686]
#guard ((sample.find? 1).bind (Mark.rect pb)) == some ⟨100, 686, 166, 708⟩
-- Note icons (14 × 14 since task 16.1(b)): at the point, right of the first quad, kept
-- inside the page.
#guard ((sample.find? 2).bind (Mark.iconBox pb)) == some ⟨300, 386, 314, 400⟩
#guard ((sample.find? 4).bind (Mark.iconBox pb)) == some ⟨111, 682, 125, 696⟩
#guard (Mark.iconBox pb ⟨9, 0, .yellow, .note "" (.point ⟨605, 5⟩)⟩) == some ⟨598, 0, 612, 14⟩
#guard ((sample.find? 1).bind (Mark.iconBox pb)).isNone
-- The comment of a highlight: the note anchored to the same quads, on the same page.
#guard sample.noteOn 0 [q2] == some 4 && sample.noteOn 1 [q2] == none &&
  sample.noteOn 0 [q1, q2] == none
-- Hit-testing: icons above highlights, later marks above earlier ones, the right page only.
#guard sample.hitAt pb 0 ⟨310, 390⟩ == some 2
#guard sample.hitAt pb 0 ⟨150, 700⟩ == some 1
#guard sample.hitAt pb 0 ⟨105, 690⟩ == some 4
#guard sample.hitAt pb 0 ⟨115, 685⟩ == some 4 && sample.hitAt pb 0 ⟨115, 680⟩ == none
#guard sample.hitAt pb 1 ⟨105, 690⟩ == some 3
#guard sample.hitAt pb 0 ⟨500, 100⟩ == none
-- A highlight's comment (same quads) does not hide the highlight; its icon selects it.
#guard let s := (sample.addNote 1 .green "comment" (.quads [q2] none)).1
  s.hitAt pb 1 ⟨105, 690⟩ == some 3 && s.hitAt pb 1 ⟨120, 690⟩ == some 5
-- Moving notes (task 16.2): a point note moves its point (from the icon's clamped corner), a
-- quad note keeps its quads and its tie and moves only its icon; other marks stay.
#guard ((sample.moveNote pb 2 10 (-5)).find? 2).map (·.kind.same (.note "hello" (.point ⟨310, 395⟩))) ==
  some true
#guard ((sample.moveNote pb 2 10 (-5)).find? 2).bind (Mark.iconBox pb) == some ⟨310, 381, 324, 395⟩
#guard let s := sample.moveNote pb 4 20 30
  ((s.find? 4).map Mark.quads) == some [q2] && ((s.find? 4).map Mark.iconMoved) == some true &&
  ((s.find? 4).map (·.text)) == some "on text" &&
  ((s.find? 4).bind (Mark.iconBox pb)) == some ⟨131, 712, 145, 726⟩ && s.noteOn 0 [q2] == some 4 &&
  s.hitAt pb 0 ⟨140, 720⟩ == some 4 && s.hitAt pb 0 ⟨115, 685⟩ == none
-- Back on the default place, a quad note's icon is unmoved again (`icon := none`).
#guard let s := (sample.moveNote pb 4 20 30).moveNote pb 4 (-20) (-30)
  ((s.find? 4).map Mark.iconMoved) == some false && sameMarks s.marks sample.marks
#guard homeCorner pb [q2] == some ⟨111, 696⟩ && homeCorner pb [] == none &&
  homeCorner pb [⟨600, 780, 611, 791⟩] == some ⟨598, 791⟩
-- A comment's place from its popup's box (Save, XFDF): only an icon-sized box off the
-- highlight is a moved icon; the highlight's own box and other tools' popup windows are not.
#guard iconFromPopup pb [q1] ⟨200, 300, 214, 314⟩ (some q1) == some ⟨200, 314⟩ &&
  iconFromPopup pb [q1] q1 (some q1) == none &&
  iconFromPopup pb [q1] ⟨612, 595, 792, 715⟩ (some q1) == none &&
  iconFromPopup pb [q1] ⟨166, 694, 180, 708⟩ none == none &&
  iconFromPopup pb [q1] ⟨166.001, 693.999, 180.001, 708.001⟩ (some q1) == none
-- An icon stuck at the page edge answers the drag at once (the clamped corner plus the delta).
#guard let s := (Store.load [⟨9, 0, .yellow, .note "" (.point ⟨605, 5⟩)⟩]).moveNote pb 9 (-10) 0
  ((s.find? 9).bind (Mark.iconBox pb)) == some ⟨588, 0, 602, 14⟩
-- Highlights, free text, ink and missing ids are left alone.
#guard sameMarks (sample.moveNote pb 1 5 5).marks sample.marks &&
  sameMarks (sample.moveNote pb 99 5 5).marks sample.marks &&
  sameMarks (sample.moveNote pb 3 5 5).marks sample.marks
-- Moving a saved note is a change (dirty); moving it back makes the store clean again.
private def savedNotes : Store :=
  Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 0, .blue, .note "x" (.quads [q1] none)⟩,
    ⟨5, 0, .yellow, .note "p" (.point ⟨300, 400⟩)⟩]

#guard let s := savedNotes
  !s.dirty && (s.moveNote pb 3 5 5).dirty && (s.moveNote pb 5 5 5).dirty &&
  ((s.moveNote pb 3 5 5).changedSaved.map (·.id)) == [3] && (s.moveNote pb 3 5 5).pending == 1 &&
  !((s.moveNote pb 3 5 5).moveNote pb 3 (-5) (-5)).dirty &&
  !((s.moveNote pb 5 5 5).moveNote pb 5 (-5) (-5)).dirty
-- A moved comment stays its highlight's comment (`noteOn` compares quads only), and goes with
-- it (`removeWithComment`).
#guard let s := savedNotes.moveNote pb 3 40 (-60)
  ((s.find? 7).bind s.commentOf |>.map (·.id)) == some 3 &&
  ((s.find? 3).map s.isComment) == some true && s.noteOn 0 [q1] == some 3 &&
  ((s.removeWithComment 7).marks.map (·.id)) == #[5] &&
  (s.removeWithComment 7).deletedSaved == [7, 3] &&
  ((s.removeWithComment 3).marks.map (·.id)) == #[7, 5]
-- Free text and ink (task 9.9): boxes from the Core layout, hit above highlights, edits.
private def ed : Store :=
  let (s, _) := sample.add 0 .yellow (.freeText "Hi" ⟨100, 710⟩ 12 (255, 0, 0))
  let (s, _) := s.add 0 .yellow (.ink [[⟨400, 400⟩, ⟨420, 430⟩]] 2 100 (0, 0, 255))
  s

private def ftKind (t : String) (sz : Nat) (c : Rgb) : Kind := .freeText t ⟨100, 710⟩ sz c

#guard ((ed.find? 6).bind Mark.box) == some ⟨398, 398, 422, 432⟩
#guard ed.hitAt pb 0 ⟨105, 700⟩ == some 5 && ed.hitAt pb 0 ⟨410, 410⟩ == some 6
#guard ((ed.find? 5).map Mark.hex) == some "#FF0000" && ((ed.find? 6).map Mark.text) == some ""
#guard ((((ed.setText 5 "Bye").setRgb 5 (0, 0, 0)).setSize 5 20).find? 5).map
  (·.kind.same (ftKind "Bye" 20 (0, 0, 0))) == some true
#guard (((ed.translate 6 10 (-5)).addStroke 6 [⟨1, 1⟩]).find? 6).map (·.kind.same
  (.ink [[⟨410, 395⟩, ⟨430, 425⟩], [⟨1, 1⟩]] 2 100 (0, 0, 255))) == some true
#guard ((ed.setOpacity 6 50).find? 6).map
  (·.kind.same (.ink [[⟨400, 400⟩, ⟨420, 430⟩]] 2 50 (0, 0, 255))) == some true
#guard let s := Store.load [⟨7, 0, .yellow, .freeText "x" ⟨1, 2⟩ 10 (0, 0, 0)⟩]
  !s.dirty && (s.translate 7 1 0).dirty && (s.setSize 7 11).dirty && !(s.setOpacity 7 3).dirty
-- Undo/redo (task 10.7). An edit, recorded, then undone gives back the marks; redo again.
private def applyEdit (hs : History × Store) (f : Store → Store) (merge : Bool := false) :
    History × Store :=
  let s := f hs.2
  (hs.1.record s.marks merge, s)

private def undo? (hs : History × Store) : Option (History × Store) := hs.1.undo hs.2
private def redo? (hs : History × Store) : Option (History × Store) := hs.1.redo hs.2

#guard let hs := applyEdit (History.start sample.marks, sample) (·.recolor 1 .pink)
  hs.1.canUndo && !hs.1.canRedo &&
  ((undo? hs).map fun (h, s) => sameMarks s.marks sample.marks && h.canRedo && !h.canUndo) ==
    some true &&
  (((undo? hs).bind redo?).map fun (h, s) => sameMarks s.marks hs.2.marks && h.canUndo) ==
    some true
-- Identical marks record nothing; a new edit clears redo.
#guard (History.start sample.marks |>.record sample.marks).past.isEmpty
#guard let hs := applyEdit (History.start sample.marks, sample) (·.remove 2)
  ((undo? hs).map fun u => (applyEdit u (·.setText 2 "x")).1.canRedo) == some false
-- Saved marks (9.5g): undoing an edit or a delete makes the document clean again, and the
-- deleted saved mark comes back as saved; redo makes it dirty again.
#guard let s0 := Store.load [⟨7, 0, .red, .highlight [q1]⟩, ⟨3, 0, .blue, .note "x" (.quads [q1] none)⟩]
  let hs := applyEdit (applyEdit (History.start s0.marks, s0) (·.recolor 7 .green))
    (·.removeWithComment 7)
  hs.2.dirty && hs.2.pending == 2 &&
  ((undo? hs).map fun (_, s) => s.dirty && s.deletedSaved.isEmpty && (s.find? 3).isSome) ==
    some true &&
  (((undo? hs).bind undo?).map fun (_, s) => !s.dirty && s.isSaved 7) == some true &&
  ((((undo? hs).bind undo?).bind redo?).map fun (_, s) => s.dirty) == some true
-- Ids stay fresh after undoing an addition.
#guard let hs := applyEdit (History.start sample.marks, sample) (·.add 0 .red (.highlight [q1]) |>.1)
  ((undo? hs).map fun (_, s) => (s.add 0 .red (.highlight [q1])).2) == some 6
-- One slider drag (merge steps after a seal) is one undo step; a later drag is another.
#guard let s0 : Store := (sample.add 0 .yellow (.ink [[⟨1, 1⟩, ⟨2, 2⟩]] 2 100 (0, 0, 0))).1
  let hs := (History.start s0.marks, s0)
  let hs := applyEdit hs (·.setSize 5 3) true
  let hs := applyEdit hs (·.setSize 5 4) true
  let hs := applyEdit hs (·.setSize 5 5) true
  let hs := applyEdit (hs.1.seal, hs.2) (·.setSize 5 9) true
  hs.1.past.length == 2 &&
  ((undo? hs).map fun (_, s) => (s.find? 5).map (·.kind.same (.ink [[⟨1, 1⟩, ⟨2, 2⟩]] 5 100 (0, 0, 0)))) ==
    some (some true) &&
  (((undo? hs).bind undo?).map fun (_, s) => sameMarks s.marks s0.marks) == some true
-- One note drag (task 16.2: `seal` on press, every motion step recorded with `merge`) is one
-- undo step; undoing it puts the saved note back and makes the store clean; redo moves it again.
#guard let s0 := savedNotes
  let hs := (History.start s0.marks, s0)
  let hs := applyEdit (hs.1.seal, hs.2) (·.moveNote pb 3 2 1) true
  let hs := applyEdit hs (·.moveNote pb 3 3 (-4)) true
  let hs := applyEdit hs (·.moveNote pb 3 10 10) true
  let hs := applyEdit (hs.1.seal, hs.2) (·.moveNote pb 5 (-7) 0) true
  let hs := applyEdit hs (·.moveNote pb 5 (-7) 0) true
  hs.1.past.length == 2 && hs.2.dirty &&
  ((hs.2.find? 3).bind (Mark.iconBox pb)) == some ⟨181, 701, 195, 715⟩ &&
  ((hs.2.find? 5).bind (Mark.iconBox pb)) == some ⟨286, 386, 300, 400⟩ &&
  ((undo? hs).map fun (_, s) => s.dirty && (s.find? 5).map (·.same ⟨5, 0, .yellow, .note "p" (.point ⟨300, 400⟩)⟩) == some true) ==
    some true &&
  (((undo? hs).bind undo?).map fun (h, s) => !s.dirty && !h.canUndo) == some true &&
  ((((undo? hs).bind undo?).bind redo?).map fun (_, s) =>
    s.dirty && ((s.find? 3).bind (Mark.iconBox pb)) == some ⟨181, 701, 195, 715⟩) == some true
-- A non-merge edit after a drag starts its own step.
#guard let hs := applyEdit (History.start sample.marks, sample) (·.recolor 1 .red) true
  (applyEdit hs (·.recolor 1 .blue)).1.past.length == 2
-- The depth is capped: 150 edits keep the newest 100 steps.
private def edits150 : History × Store :=
  (List.range 150).foldl (fun hs i => applyEdit hs (·.setText 2 (toString i)))
    (History.start sample.marks, sample)

#guard let hs := edits150
  hs.1.past.length == historyCap &&
  ((List.range 100).foldl (fun hs _ => hs.bind undo?) (some hs)).map
    (fun (h, s) => (!h.canUndo, h.future.length, (s.find? 2).map (·.text))) ==
    some (true, 100, some "49")
-- A point note's point counts for `sameMarks` (`Mark.same` ignores it).
#guard !sameMarks #[⟨1, 0, .yellow, .note "" (.point ⟨1, 1⟩)⟩] #[⟨1, 0, .yellow, .note "" (.point ⟨2, 1⟩)⟩]
-- Task 13.45: the indexed queries agree with the scan-based specifications.
private def q3 : Box := ⟨10, 10, 20, 20⟩

/-- The fields of a store as text (`Store` has no `Repr`). -/
private def storeText (s : Store) : String :=
  s!"{reprStr s.marks} {s.nextId} {s.saved} {reprStr s.base}"

/-- Step of a linear congruential generator (deterministic guard stores). -/
private def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- A deterministic store of `n` marks from seed `k`: ids from a small range (so duplicates),
pages 0–2, highlights and notes over a few quad lists (one empty), notes with and without a
text, point notes, free text and ink; `saved` with ids not in the store and duplicates;
`base` with recoloured and duplicate entries. -/
private def genStore (k n : Nat) : Store := Id.run do
  let quads : Array (List Box) := #[[q1], [q2], [q1, q2], [], [q3]]
  let texts : Array String := #["", "c", "d"]
  let mut x := lcg (k + 1)
  let mut ms : Array Mark := #[]
  for _ in [0:n] do
    x := lcg x
    let id := x / 7 % (n / 2 + 2) + 1
    let page := x / 11 % 3
    let qs := quads.getD (x / 13 % quads.size) []
    let t := texts.getD (x / 17 % texts.size) ""
    let kind : Kind := match x / 19 % 6 with
      | 0 | 1 => .highlight qs
      | 2 | 3 => .note t (.quads qs none)
      | 4 => .note t (.point ⟨1, 2⟩)
      | _ => if x / 23 % 2 == 0 then .freeText t ⟨3, 4⟩ 10 (1, 2, 3)
        else .ink [[⟨1, 1⟩]] 2 50 (0, 0, 0)
    ms := ms.push ⟨id, page, if x / 29 % 2 == 0 then .yellow else .red, kind⟩
  let mut saved : List Nat := []
  let mut base : List Mark := []
  for m in ms do
    x := lcg x
    if x / 7 % 3 != 0 then saved := saved ++ [m.id]
    if x / 11 % 4 == 0 then saved := saved ++ [m.id + 100]
    match x / 13 % 4 with
    | 0 => base := base ++ [m]
    | 1 => base := base ++ [{ m with color := .green }]
    | 2 => base := base ++ [m, { m with color := .blue }]
    | _ => pure ()
  return { marks := ms, nextId := n + 3, saved, base }

/-- Hand-made stores: duplicate saved ids, a duplicate base entry whose first copy differs, a
comment before its highlight, two notes with one id on different quads, a comment on another
page than its highlight, an empty comment, a note on no quads. -/
private def handStores : List Store :=
  let hl (id page : Nat) (qs : List Box) : Mark := ⟨id, page, .yellow, .highlight qs⟩
  let nt (id page : Nat) (t : String) (qs : List Box) : Mark := ⟨id, page, .green, .note t (.quads qs none)⟩
  [{}, sample, ed,
    { marks := #[nt 2 0 "c" [q1], hl 1 0 [q1]], saved := [1, 2, 2, 1], base := [hl 1 0 [q1]] },
    { marks := #[hl 1 0 [q1], nt 2 0 "a" [q1], nt 2 0 "b" [q2], hl 3 0 [q2]], saved := [2],
      base := [{ nt 2 0 "a" [q1] with color := .red }, nt 2 0 "a" [q1]] },
    { marks := #[hl 1 0 [q1], nt 2 1 "c" [q1], nt 3 0 "" [q1], nt 4 0 "x" []], saved := [9, 1],
      base := [hl 1 0 [q2]] },
    { marks := #[hl 1 0 [q1], nt 2 0 "x" [q1], nt 3 0 "y" [q1], nt 2 0 "z" [q2], hl 4 0 [q2]] }]

/-- Every store the agreement guards check. -/
private def agreeStores : List Store :=
  handStores ++ ((List.range 200).map fun k => genStore k (k % 17))

-- `unsaved`, `changedSaved`, `deletedSaved`, `dirty`, `pending`, `isComment` (for the marks of
-- the store and for notes that are not in it).
#guard agreeStores.all fun s =>
  reprStr s.unsaved == reprStr s.unsavedSpec &&
  reprStr s.changedSaved == reprStr s.changedSavedSpec &&
  s.deletedSaved == s.deletedSavedSpec && s.dirty == s.dirtySpec &&
  s.pending == s.unsavedSpec.length + s.changedSavedSpec.length + s.deletedSavedSpec.length &&
  (s.marks.toList ++ ([⟨77, 0, .yellow, .note "q" (.quads [q1] none)⟩, ⟨1, 0, .yellow, .note "" (.quads [q2] none)⟩] : List Mark)).all
    fun m => s.isComment m == s.isCommentSpec m
-- Task 13.55: `MarkFacts` (computed once per draw) answers `isSaved` and `isComment` for the
-- marks of the store, notes that are not in it and ids that are only in `saved`.
#guard agreeStores.all fun s =>
  let f := s.markFacts s.commentOf
  (s.marks.toList ++ ([⟨77, 0, .yellow, .note "q" (.quads [q1] none)⟩, ⟨1, 0, .yellow, .note "" (.quads [q2] none)⟩,
      ⟨2, 1, .yellow, .note "c" (.quads [q1] none)⟩] : List Mark)).all
    (fun m => f.isComment m == s.isComment m && f.isComment m == s.isCommentSpec m &&
      f.isSaved m.id == s.isSaved m.id) &&
  ((List.range 210).all fun i => f.isSaved i == s.isSaved i)
-- `load` and `restoreAll` (a fold of `restore`), from the empty store and from stores with
-- marks of their own; the marks forwards, backwards and twice.
#guard agreeStores.all fun s =>
  [s.marks.toList, s.marks.toList.reverse, s.marks.toList ++ s.marks.toList].all fun ms =>
    storeText (Store.load ms) == storeText (Store.loadSpec ms) &&
    storeText (s.restoreAll ms) == storeText (ms.foldl Store.restore s) &&
    storeText (sample.restoreAll ms) == storeText (ms.foldl Store.restore sample)
-- The guard stores do cover the interesting cases.
#guard (agreeStores.filter fun s => s.marks.any s.isComment).length > 10 &&
  (agreeStores.filter fun s => !s.changedSaved.isEmpty).length > 10 &&
  (agreeStores.filter fun s => !s.deletedSaved.isEmpty).length > 10 &&
  (agreeStores.filter fun s => (Store.load s.marks.toList).marks.size < s.marks.size).length > 10
-- Multiply: white takes the colour, black stays black, alpha is kept.
#guard mul8 255 0x98 == 0x98 && mul8 0 0xFF == 0 && mul8 128 128 == 64
#guard (multiplyRect (ByteArray.mk #[255, 255, 255, 255, 0, 0, 0, 255]) 2 0 0 2 1
  Color.green.rgb).toList == [0x53, 0xFF, 0xBC, 255, 0, 0, 0, 255]
#guard (multiplyRect (ByteArray.mk #[255, 255, 255, 255, 255, 255, 255, 255]) 2 1 0 2 1
  Color.yellow.rgb).toList == [255, 255, 255, 255, 255, 255, 0x98, 255]
-- Out-of-range rectangles are clipped.
#guard (multiplyRect (ByteArray.mk #[255, 255, 255, 255]) 1 0 0 5 5 Color.red.rgb).toList ==
  [0xFF, 0x4F, 0x5F, 255]
-- Pixel rectangles at zoom 1 (y flipped about the page box) and zoom 2, rotated 90°.
#guard pixelRect 1 .r0 pb 612 792 q1 == some (100, 84, 166, 94)
#guard pixelRect 2 .r0 pb 1224 1584 q1 == some (200, 168, 332, 188)
#guard (pixelRect 1 .r90 pb 792 612 q1).map (fun (x0, y0, x1, y1) => (x1 - x0, y1 - y0)) ==
  some (10, 66)
#guard pixelRect 1 .r0 pb 612 792 ⟨700, 0, 800, 10⟩ == none
-- Task 16.12: on a window, `pixelRectAt` is `pixelRect` moved by the window's corner.
#guard pixelRectAt 2 .r0 pb 0 0 1224 1584 q1 == pixelRect 2 .r0 pb 1224 1584 q1
#guard pixelRectAt 2 .r0 pb 256 128 64 64 q1 == some (0, 40, 64, 60)

/-- A non-uniform test image (`W × H`, RGBA), so that a multiply lands differently per pixel. -/
private def ramp (W H : Nat) : ByteArray :=
  ByteArray.mk ((Array.range (4 * W * H)).map fun i => UInt8.ofNat (if i % 4 == 3 then 255 else i % 251))

-- **Tiles composite like the whole page** (task 16.12): on a 60 × 40 page box at zoom 3/2 in
-- every rotation, the marks multiplied into each 16 × 16 tile (the last row and column
-- clipped) equal the same crop of the whole image with the marks multiplied in — a highlight
-- with a quad across tile edges, a thin one, and one partly outside the page.
#guard
  let pb : Box := ⟨0, 0, 60, 40⟩
  let m : Mark := ⟨1, 0, .yellow, .highlight [⟨5, 7, 37, 21⟩, ⟨40, 30, 41, 31⟩, ⟨50, -5, 70, 12⟩]⟩
  let m2 : Mark := ⟨2, 0, .pink, .highlight [⟨10, 10, 30, 35⟩]⟩
  [Doc.Rotation.r0, .r90, .r180, .r270].all fun rot =>
    let z : Rat := 3 / 2
    let s := Raster.Geom.screenSize z rot pb
    let W := s.1.ceil.toNat
    let H := s.2.ceil.toNat
    let whole := composite z rot pb W H (ramp W H) [m, m2]
    (List.range ((W + 15) / 16)).all fun c => (List.range ((H + 15) / 16)).all fun r =>
      let ox := 16 * c
      let oy := 16 * r
      let w := min 16 (W - ox)
      let h := min 16 (H - oy)
      compositeAt z rot pb ox oy w h (cropRgba (ramp W H) W ox oy w h) [m, m2] ==
        cropRgba whole W ox oy w h

end SafePdf.Shell.App.Marks
