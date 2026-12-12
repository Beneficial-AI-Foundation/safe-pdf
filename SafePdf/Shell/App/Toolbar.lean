import SafePdf.Shell.App.Menu
import SafePdf.Shell.App.View
import SafePdf.Shell.App.Links
import SafePdf.Shell.App.Bubble

/-!
# Toolbar model after PDF.js (task 9.7; Plan.md §6 Phase 9 "Look and feel: imitate PDF.js", §8 native app, §10 `SafePdf/Shell/`)

The Tk-free description of the viewer's toolbar (unverified shell code, total, checked by
`#guard`s). The design reference is the toolbar of PDF.js, the viewer built into Firefox
(Mozilla, Apache-2.0; `web/viewer.html`, `web/viewer.css`, `web/toolbar.js`): layout, sizes,
colours and behaviour are re-created in Tk by `Viewer`; no PDF.js code or icon file is copied
(icons are drawn with Tk canvas primitives, `docs/viewer.md`).

* **Layout** (`layout`): left — sidebar toggle (shown with a document; task 9.r9: thumbnails need no outline),
  previous / next page arrows, the page-number field and its "of N" label, then the view-mode
  drop-down (task 9.r4, `ViewChoice`); centre — zoom out,
  zoom in and the zoom drop-down; right — the annotation tools (Select text, the default
  tool, task 10.8: `Mode`; Highlight, enabled with a
  document since task 9.4: with a selection it highlights it in the current colour, without
  one it turns the Highlight tool and its pop-over on or off, task 9.8 `Bubble.Ui.toolClick`;
  Add comment: a note on the selection or at the window centre, `Menu.Cmd.addNote`; Add text
  and Draw: the FreeText and Ink editors with their pop-over, task 9.9 `Bubble.Ui.selectEditor`;
  Add image: disabled, after M9), Save (Print has no button for now)
  (task 9.5c: the command `Menu.Cmd.save`, PDF.js's download icon, enabled with unsaved marks)
  and the `»` overflow menu (`overflow`: first/last page, rotate, Find, Go to,
  Open, Import / Export annotations (XFDF, task 9.11), and the scroll and spread modes of
  task 9.3).
* **Enabled states** (`targets`, `states`): menubar entries (`Menu.entryList`), toolbar
  buttons and overflow-menu entries all follow `Menu.Cmd.enabled`; the tool buttons follow
  `Tool.enabled`.
* **Page field** (`entryText`, `ofText`, `pageEntry`): shows the page number, or the page
  label when the document has labels (as PDF.js: "iii" and "(3 of 120)"); Enter jumps to an
  exact label, else a page number, else a label ignoring case (`Links.gotoPage`); anything
  else reverts to the current page.
* **View-mode drop-down** (`ViewChoice`, task 9.r4): a small rounded button next to the page
  count with an icon of the current mode and a chevron; its menu offers Single Page, Vertical
  Scrolling, Two Pages and Two Pages Scrolling (the scroll × spread modes of task 9.3, as the
  scroll/spread pair `ViewChoice.modes`; a two-page choice keeps Even Spreads when they are
  on, else uses Odd Spreads). The checked entry is `ViewChoice.ofModes` of the current scroll
  and spread modes, so it follows the View menu and the `»` menu, and they follow it.
* **Zoom drop-down** (`ZoomChoice`): Automatic Zoom, Actual Size, Page Fit, Page Width,
  50 %–400 %, showing the current choice; a zoom reached with − / + that is not in the list
  shows as a percentage (PDF.js's custom option). Automatic Zoom is PDF.js's `auto` scale: the
  page width for portrait pages, the whole page for landscape ones, at most 125 %.
* **Active tool and cursor** (`Mode`, `cursorFor`, task 10.8; Plan.md §6 Phase 10): one of
  Select text (the default), Highlight, Add text, Draw is active, read off `Bubble.Ui`; its
  button shows pressed; the page canvas cursor telegraphs what a press does there (I-beam over
  text, hand over links and marks, crosshair in Draw).
* **Transients** (`Transient`, task 10.6; Plan.md §6 Phase 10): the note popup, the edit
  bubble's colour picker, the Highlight and Add text / Draw pop-overs, the go-to and find bars.
  One dismissal rule for all of them: Escape closes the topmost open one (`onEscape`); a press
  anywhere in the main window outside a transient (and outside the button that toggles it)
  closes it (`onClick`), and the press is not consumed: it goes on to do what it does (as
  PDF.js's `closeSecondaryToolbar`); opening one closes its rival (`onOpen`: find ↔ go-to,
  Highlight ↔ Add text / Draw pop-over).
-/

namespace SafePdf.Shell.App.Toolbar

open Menu (Cmd Ctx)

/-! ## Zoom choices -/

/-- A choice of the zoom drop-down (or a zoom reached with the − / + buttons). -/
inductive ZoomChoice where
  /-- Automatic Zoom (PDF.js `auto`): page width (portrait) or page fit (landscape), at most
  `autoMaxPct`. -/
  | auto
  /-- Actual Size (100 %). -/
  | actual
  /-- Page Fit: the whole page in the window. -/
  | pageFit
  /-- Page Width: the page width fills the window. -/
  | pageWidth
  /-- A fixed percentage of actual size. -/
  | pct (p : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Largest zoom Automatic Zoom chooses, in percent (PDF.js `MAX_AUTO_SCALE` = 1.25). -/
def autoMaxPct : Nat := 125

/-- The entries of the drop-down, top to bottom (PDF.js `#scaleSelect`). -/
def ZoomChoice.presets : List ZoomChoice :=
  [.auto, .actual, .pageFit, .pageWidth] ++ [50, 75, 100, 125, 150, 200, 300, 400].map .pct

/-- Text of the choice in the drop-down and on its button. -/
def ZoomChoice.label : ZoomChoice → String
  | .auto => "Automatic Zoom"
  | .actual => "Actual Size"
  | .pageFit => "Page Fit"
  | .pageWidth => "Page Width"
  | .pct p => s!"{p}%"

/-- The value of the choice in Tcl (the drop-down's radiobutton value and the argument of
`emit zoom choose`). -/
def ZoomChoice.key : ZoomChoice → String
  | .auto => "auto"
  | .actual => "actual"
  | .pageFit => "page-fit"
  | .pageWidth => "page-width"
  | .pct p => toString p

/-- Parses a `key`; a percentage must lie within `View.minPct`–`View.maxPct`. -/
def ZoomChoice.ofKey (s : String) : Option ZoomChoice :=
  match s with
  | "auto" => some .auto
  | "actual" => some .actual
  | "page-fit" => some .pageFit
  | "page-width" => some .pageWidth
  | _ => match s.toNat? with
    | some p => if View.minPct ≤ p ∧ p ≤ View.maxPct then some (.pct p) else none
    | none => none

/-- The value the drop-down's radio variable gets: the choice's key when it is one of the
presets, else empty (no entry checked; the button shows the percentage, as PDF.js's custom
option). -/
def ZoomChoice.selected (c : ZoomChoice) : String :=
  if ZoomChoice.presets.contains c then c.key else ""

/-- The `View.Mode` of a choice (`none` for Automatic Zoom, which depends on the page). -/
def ZoomChoice.mode : ZoomChoice → Option View.Mode
  | .auto => none
  | .actual => some (.scale 100)
  | .pageFit => some .fitPage
  | .pageWidth => some .fitWidth
  | .pct p => some (.scale p)

/-- The choice for a `View.Mode` (what the − / + buttons, the keys and the menubar set). -/
def ZoomChoice.ofMode : View.Mode → ZoomChoice
  | .fitPage => .pageFit
  | .fitWidth => .pageWidth
  | .scale p => .pct p

/-- Name of the choice for the status line. -/
def ZoomChoice.statusName : ZoomChoice → String
  | .auto => "automatic"
  | .actual => "actual size"
  | .pageFit => "fit page"
  | .pageWidth => "fit width"
  | .pct _ => "fixed"

/-- `ZoomChoice.zoom` with the Automatic Zoom's portrait test given separately (task 9.3: in
the facing modes the fit box is two pages wide, `View.fitBox`, but PDF.js still asks whether
the page itself is portrait). -/
def ZoomChoice.zoomWith (c : ZoomChoice) (cw ch : Nat) (scaling pw ph : Rat) (portrait : Bool) :
    Rat :=
  match c.mode with
  | some m => View.modeZoom m cw ch scaling pw ph
  | none => min (View.fitZoom portrait cw ch pw ph) (View.pctZoom autoMaxPct scaling)

/-- The zoom (pixels per page unit) of choice `c` for a page of `pw × ph` units (after
rotation) in a canvas of `cw × ch` pixels at `scaling` pixels per point. Automatic Zoom is
PDF.js's rule: page width for a portrait page (`pw ≤ ph`), page fit otherwise, at most
`autoMaxPct`. -/
def ZoomChoice.zoom (c : ZoomChoice) (cw ch : Nat) (scaling pw ph : Rat) : Rat :=
  c.zoomWith cw ch scaling pw ph (decide (pw ≤ ph))

#guard ZoomChoice.presets.map ZoomChoice.label ==
  ["Automatic Zoom", "Actual Size", "Page Fit", "Page Width", "50%", "75%", "100%", "125%",
   "150%", "200%", "300%", "400%"]
#guard ZoomChoice.presets.all fun c => ZoomChoice.ofKey c.key == some c
#guard (ZoomChoice.presets.map ZoomChoice.key).eraseDups.length == ZoomChoice.presets.length
#guard ZoomChoice.ofKey "33" == some (.pct 33) && ZoomChoice.ofKey "5" == none &&
  ZoomChoice.ofKey "9000" == none && ZoomChoice.ofKey "x" == none
-- A zoom outside the list shows as a percentage and checks no entry.
#guard (ZoomChoice.pct 33).label == "33%" && (ZoomChoice.pct 33).selected == "" &&
  (ZoomChoice.pct 150).selected == "150" && ZoomChoice.auto.selected == "auto"
-- Automatic Zoom: a portrait Letter page in a wide window is capped at 125 %; in a narrow
-- window it is the page width; a landscape page fits the window.
#guard ZoomChoice.auto.zoom 1900 900 (4 / 3) 612 792 == View.pctZoom 125 (4 / 3)
#guard ZoomChoice.auto.zoom 400 900 (4 / 3) 612 792 == View.fitZoom true 400 900 612 792
#guard ZoomChoice.auto.zoom 1000 300 (4 / 3) 792 612 == View.fitZoom false 1000 300 792 612
#guard ZoomChoice.pageWidth.zoom 400 900 (4 / 3) 612 792 == View.fitZoom true 400 900 612 792
-- Facing (task 9.3): Automatic Zoom fits the width of two portrait pages.
#guard ZoomChoice.zoomWith .auto 1000 900 (4 / 3) 1224 792 true ==
  View.fitZoom true 1000 900 1224 792

/-! ## View modes (task 9.r4) -/

/-- A choice of the view-mode drop-down next to the page count (PDF.js's scroll × spread
modes combined as four entries). -/
inductive ViewChoice where
  /-- One page at a time (Page Scrolling, No Spreads). -/
  | single
  /-- All pages stacked (Vertical Scrolling, No Spreads; the start-up default since 9.r1). -/
  | vertical
  /-- Two pages side by side at a time (Page Scrolling with spreads). -/
  | two
  /-- Two-page spreads stacked (Vertical Scrolling with spreads). -/
  | twoScroll
  deriving DecidableEq, Repr, Inhabited

/-- The entries of the drop-down, top to bottom. -/
def ViewChoice.all : List ViewChoice := [.single, .vertical, .two, .twoScroll]

/-- Text of the entry (and of the button's tooltip). -/
def ViewChoice.label : ViewChoice → String
  | .single => "Single Page"
  | .vertical => "Vertical Scrolling"
  | .two => "Two Pages"
  | .twoScroll => "Two Pages Scrolling"

/-- Value in Tcl (the radio value and the argument of `emit viewMode view KEY`); also the
icon name `::safepdf::icon::view-KEY`. -/
def ViewChoice.key : ViewChoice → String
  | .single => "single"
  | .vertical => "vertical"
  | .two => "two"
  | .twoScroll => "two-scroll"

/-- Parses a `key`. -/
def ViewChoice.ofKey (s : String) : Option ViewChoice :=
  ViewChoice.all.find? (·.key == s)

/-- The choice that the scroll and spread modes show. -/
def ViewChoice.ofModes : View.ScrollMode → View.SpreadMode → ViewChoice
  | .page, .none => .single
  | .vertical, .none => .vertical
  | .page, _ => .two
  | .vertical, _ => .twoScroll

/-- The scroll and spread modes for choice `c` when the spread mode is `sp` now: a two-page
choice keeps Even Spreads when they are on, else takes Odd Spreads. -/
def ViewChoice.modes (c : ViewChoice) (sp : View.SpreadMode) : View.ScrollMode × View.SpreadMode :=
  let two : View.SpreadMode := if sp == .even then .even else .odd
  match c with
  | .single => (.page, .none)
  | .vertical => (.vertical, .none)
  | .two => (.page, two)
  | .twoScroll => (.vertical, two)

/-- Choosing an entry checks that entry (the menus stay in sync). -/
theorem ViewChoice.ofModes_modes (c : ViewChoice) (sp : View.SpreadMode) :
    ViewChoice.ofModes (c.modes sp).1 (c.modes sp).2 = c := by
  cases c <;> cases sp <;> rfl

/-- Choosing the entry that is already checked changes nothing. -/
theorem ViewChoice.modes_ofModes (sc : View.ScrollMode) (sp : View.SpreadMode) :
    (ViewChoice.ofModes sc sp).modes sp = (sc, sp) := by
  cases sc <;> cases sp <;> rfl

#guard ViewChoice.all.map ViewChoice.label ==
  ["Single Page", "Vertical Scrolling", "Two Pages", "Two Pages Scrolling"]
#guard ViewChoice.all.all fun c => ViewChoice.ofKey c.key == some c
#guard ViewChoice.ofKey "x" == none
-- The default view (9.r1: Vertical Scrolling, no spreads) shows as Vertical Scrolling; the
-- `SAFEPDF_VIEWER_VIEW` names map to the four entries.
#guard ViewChoice.ofModes .vertical .none == .vertical
#guard ["single", "continuous", "facing", "continuous-facing"].filterMap
  (fun k => (View.viewModeOf k).map fun (a, b) => ViewChoice.ofModes a b) ==
  [.single, .vertical, .two, .twoScroll]
#guard ViewChoice.two.modes .even == (.page, .even) && ViewChoice.two.modes .none == (.page, .odd)

/-! ## Page field -/

/-- Whether the document has page labels other than the page numbers (PDF.js then shows the
label in the field and "(k of N)" after it). -/
def hasLabels (labels : Array String) : Bool :=
  (List.range labels.size).any fun i =>
    match labels[i]? with
    | some l => !l.isEmpty && l != toString (i + 1)
    | none => false

/-- The text of the page field on page `page` (0-based): the label when the document has
labels, else the page number. -/
def entryText (labels : Array String) (page : Nat) : String :=
  if hasLabels labels then
    match labels[page]? with
    | some l => if l.isEmpty then toString (page + 1) else l
    | none => toString (page + 1)
  else toString (page + 1)

/-- The label after the page field: `of N`, or `(k of N)` with page labels. -/
def ofText (labels : Array String) (page n : Nat) : String :=
  if hasLabels labels then s!"({page + 1} of {n})" else s!"of {n}"

/-- The page (0-based) the page field's input `input` names in a document of `n` pages: an
exact label, else a page number `1..n`, else a label ignoring ASCII case
(`Links.gotoPage`). Without a label table of the right size, page numbers only. -/
def parseEntry (labels : Array String) (n : Nat) (input : String) : Option Nat :=
  let ls := if labels.size == n then labels else (Array.range n).map (toString <| · + 1)
  Links.gotoPage ls input

/-- Enter in the page field on page `cur`: the page to show and whether the input was valid
(an invalid input reverts the field to the current page). -/
def pageEntry (labels : Array String) (n cur : Nat) (input : String) : Nat × Bool :=
  match parseEntry labels n input with
  | some p => (p, true)
  | none => (cur, false)

#guard entryText #["1", "2", "3"] 1 == "2" && ofText #["1", "2", "3"] 1 3 == "of 3"
#guard entryText #["i", "ii", "1"] 1 == "ii" && ofText #["i", "ii", "1"] 1 3 == "(2 of 3)"
#guard entryText #[] 4 == "5" && ofText #[] 4 9 == "of 9"
#guard pageEntry #["1", "2", "3"] 3 0 "3" == (2, true)
#guard pageEntry #["1", "2", "3"] 3 0 " 2 " == (1, true)
#guard pageEntry #["1", "2", "3"] 3 1 "4" == (1, false)
#guard pageEntry #["1", "2", "3"] 3 1 "0" == (1, false)
#guard pageEntry #["1", "2", "3"] 3 2 "abc" == (2, false)
#guard pageEntry #["1", "2", "3"] 3 2 "" == (2, false)
-- Labels win over numbers; labels ignore case.
#guard pageEntry #["i", "ii", "1"] 3 0 "1" == (2, true)
#guard pageEntry #["i", "ii", "1"] 3 0 "II" == (1, true)
#guard pageEntry #[] 3 0 "3" == (2, true)

/-! ## Buttons and layout -/

/-- Toolbar buttons that are not (yet) viewer commands: the annotation tools and Print (Save is
the command `Menu.Cmd.save` since task 9.5c). -/
inductive Tool where
  /-- Select text (task 10.8): the default tool, on whenever no other tool is (`Mode`). -/
  | select
  /-- Highlight (task 9.4; its pop-over and the selection bubble: 9.8, `Bubble`). -/
  | highlight
  /-- Add a comment / note (task 9.9: Add note…). -/
  | comment
  /-- Add text (FreeText, task 9.9). -/
  | text
  /-- Draw (ink, task 9.9). -/
  | draw
  /-- Add an image (stamp; after M9). -/
  | image
  /-- Print (after M9). -/
  | print
  deriving DecidableEq, Repr, Inhabited

/-- Tooltip of a tool button. -/
def Tool.tip : Tool → String
  | .select => "Select text"
  | .highlight => "Highlight"
  | .comment => "Add comment"
  | .text => "Add text"
  | .draw => "Draw"
  | .image => "Add image"
  | .print => "Print"

/-- The task that brings the tool (shown when the disabled button is asked for). -/
def Tool.task : Tool → String
  | .select => "10.8"
  | .highlight => "9.4"
  | .comment | .text | .draw => "9.9"
  | .image | .print => "after M9"

/-- Whether the tool can be used: Select text (task 10.8), Highlight (task 9.4), Add comment,
Add text and Draw (task 9.9) with a document; Add image and Print not yet (after M9). -/
def Tool.enabled (c : Ctx) : Tool → Bool
  | .select | .highlight | .comment | .text | .draw => c.hasDoc
  | .image | .print => false

/-- What a button does. -/
inductive Act where
  /-- A viewer command (`Menu.Cmd`: script and enabled rule). -/
  | cmd (c : Cmd)
  /-- A tool (`Tool`). -/
  | tool (t : Tool)
  /-- Opens the overflow menu. -/
  | more
  deriving DecidableEq, Repr, Inhabited

/-- A toolbar button: Tk path, the icon drawn on it (a Tcl proc `::safepdf::icon::NAME`), the
tooltip and the action. -/
structure Button where
  /-- Tk path (a canvas in `.bar.l`, `.bar.m` or `.bar.r`). -/
  path : String
  /-- Icon name. -/
  icon : String
  /-- Tooltip. -/
  tip : String
  /-- Action. -/
  act : Act
  deriving DecidableEq, Repr, Inhabited

/-- The Tcl script of a button (constant: a command's script, `::safepdf::emit tool NAME`,
or the overflow menu). -/
def Button.script (b : Button) : String :=
  match b.act with
  | .cmd c => c.script
  | .tool _ => s!"::safepdf::emit tool {b.icon}"
  | .more => "::safepdf::postMore"

/-- Whether the button can be pressed in `c`. -/
def Button.enabled (c : Ctx) (b : Button) : Bool :=
  match b.act with
  | .cmd k => k.enabled c
  | .tool t => t.enabled c
  | .more => true

/-- Whether the button is shown in `c`: the sidebar toggle only with a document (task 9.r9:
every document has the thumbnails panel, so an outline is no longer needed); all others
always. -/
def Button.visible (c : Ctx) (b : Button) : Bool :=
  match b.act with
  | .cmd .outline => c.hasDoc
  | _ => true

/-- An item of the toolbar. -/
inductive Item where
  /-- A button. -/
  | button (b : Button)
  /-- A vertical separator (Tk path). -/
  | sep (path : String)
  /-- The page-number field and its "of N" label. -/
  | pageField
  /-- The zoom drop-down. -/
  | zoomBox
  /-- The view-mode drop-down (task 9.r4, `ViewChoice`). -/
  | viewBox
  deriving DecidableEq, Repr, Inhabited

/-- The three groups of the toolbar: Tk path of the frame and the items, left to right. -/
def layout : List (String × List Item) :=
  [ (".bar.l",
      [.button ⟨".bar.sidebar", "sidebar", "Toggle sidebar (F9)", .cmd .outline⟩,
       .sep ".bar.s0",
       .button ⟨".bar.prev", "up", "Previous page", .cmd .prevPage⟩,
       .sep ".bar.s1",
       .button ⟨".bar.next", "down", "Next page", .cmd .nextPage⟩,
       .pageField,
       .viewBox]),
    (".bar.m",
      [.button ⟨".bar.zout", "minus", "Zoom out", .cmd .zoomOut⟩,
       .sep ".bar.s2",
       .button ⟨".bar.zin", "plus", "Zoom in", .cmd .zoomIn⟩,
       .zoomBox]),
    (".bar.r",
      [.button ⟨".bar.select", "select", Tool.tip .select, .tool .select⟩,
       .button ⟨".bar.highlight", "highlight", Tool.tip .highlight, .tool .highlight⟩,
       .button ⟨".bar.comment", "comment", Tool.tip .comment, .tool .comment⟩,
       .button ⟨".bar.text", "text", Tool.tip .text, .tool .text⟩,
       .button ⟨".bar.draw", "draw", Tool.tip .draw, .tool .draw⟩,
       .button ⟨".bar.image", "image", Tool.tip .image, .tool .image⟩,
       .sep ".bar.s3",
       .button ⟨".bar.save", "save", "Save (Ctrl+S)", .cmd .save⟩,
       .sep ".bar.s4",
       .button ⟨".bar.more", "more", "Tools", .more⟩]) ]

/-- Every button of the toolbar, left to right. -/
def buttons : List Button :=
  layout.flatMap fun (_, items) => items.filterMap fun
    | .button b => some b
    | _ => none

/-- The tool named by `emit tool NAME` (its button's icon name). -/
def toolOf (name : String) : Option Tool :=
  buttons.findSome? fun b =>
    match b.act with
    | .tool t => if b.icon == name then some t else none
    | _ => none

/-- Tk path of the overflow menu (posted by the `»` button). -/
def morePath : String := ".more"

/-- Entries of the overflow menu (`none`: separator): PDF.js's secondary toolbar items that
the viewer has (first/last page, rotate) plus Find, Go to and Open, which no longer have
toolbar buttons, Import / Export annotations (XFDF, task 9.11), and the scroll and spread modes (task 9.3; radio entries, `Menu.Cmd.radio?`).
Document properties are not available yet. -/
def overflow : List (Option Cmd) :=
  [some .openFile, some .importXfdf, some .exportXfdf, none, some .find, some .gotoPage, none, some .firstPage, some .lastPage,
   none, some .rotateCw, some .rotateCcw, none, some .scrollPage, some .scrollVertical, none,
   some .spreadNone, some .spreadOdd, some .spreadEven]

/-- The command entries of the overflow menu with their Tk menu indices. -/
def overflowEntries : List (Nat × Cmd) :=
  ((List.range overflow.length).zip overflow).filterMap fun (i, e) => e.map (i, ·)

/-! ## Enabled states -/

/-- A widget whose enabled state follows the rules: a menu entry (menu path and index) or a
toolbar button. -/
inductive Target where
  /-- Entry `index` of menu `menu`. -/
  | entry (menu : String) (index : Nat)
  /-- A toolbar button. -/
  | button (path : String)
  deriving DecidableEq, Repr, Inhabited

/-- Every target: the menubar entries, the overflow-menu entries, the toolbar buttons. -/
def targets : List Target :=
  Menu.entryList.map (fun (p, i, _) => .entry p i) ++
  overflowEntries.map (fun (i, _) => .entry morePath i) ++
  buttons.map (fun b => .button b.path)

/-- The enabled state of every target in `c` (`targets` order). -/
def states (c : Ctx) : List Bool :=
  Menu.entryStates c ++ overflowEntries.map (fun (_, k) => k.enabled c) ++
  buttons.map (·.enabled c)

-- Paths are unique; the tool names map back to their tools.
#guard (buttons.map (·.path)).eraseDups.length == buttons.length
#guard buttons.length == 13
#guard [Tool.select, .highlight, .comment, .text, .draw, .image].all fun t =>
  buttons.any fun b => b.act == .tool t && toolOf b.icon == some t
-- Print has no button for now (removed 2026-11-27); the tool stays in `Tool` for its return.
#guard !buttons.any fun b => b.act == .tool .print
#guard targets.length == (states {}).length
#guard targets.eraseDups.length == targets.length
-- Without a document only Open, Quit and the overflow button work; the sidebar toggle hides.
#guard (buttons.filter (·.enabled {})).map (·.path) == [".bar.more"]
#guard (buttons.filter (·.visible {})).length == buttons.length - 1
-- First page of three with an outline: prev disabled, next enabled, of the tools Select text,
-- Highlight, Add comment, Add text and Draw (Add image after M9).
#guard let c : Ctx := { hasDoc := true, page := 0, pages := 3, hasOutline := true }
  (buttons.filter (·.enabled c)).map (·.path) ==
    [".bar.sidebar", ".bar.next", ".bar.zout", ".bar.zin", ".bar.select", ".bar.highlight", ".bar.comment",
     ".bar.text", ".bar.draw", ".bar.more"] &&
  buttons.all (·.visible c)
-- No outline: the toggle still shows (thumbnails, task 9.r9).
#guard let c : Ctx := { hasDoc := true, page := 1, pages := 3 }
  buttons.all (·.visible c) && (buttons.filter (·.enabled c)).any (·.path == ".bar.sidebar")
-- Save follows the unsaved marks.
#guard let c : Ctx := { hasDoc := true, page := 0, pages := 1 }
  !(buttons.filter (·.enabled c)).any (·.path == ".bar.save") &&
  (buttons.filter (·.enabled { c with dirty := true })).any (·.path == ".bar.save")
#guard (overflowEntries.map (·.2.label)) ==
  ["Open...", "Import annotations...", "Export annotations...", "Find...", "Go to page...", "First page", "Last page", "Rotate right",
   "Rotate left", "Page Scrolling", "Vertical Scrolling", "No Spreads", "Odd Spreads",
   "Even Spreads"]
#guard overflowEntries.map (·.1) == [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 18]
-- Every overflow command is also in the menubar (one vocabulary).
#guard overflowEntries.all fun (_, k) => (Menu.locate k).isSome

/-! ## The active tool and the pointer cursor (task 10.8) -/

/-- The tool the page responds to (Plan.md §6 Phase 10: "an explicit select-text tool (the
default)"). It is read off the tool state `Bubble.Ui`, never stored apart from it: Add text
or Draw when that editor mode is on, else Highlight when the Highlight tool is on, else
Select text. So exactly one tool is active at any time, and turning another tool off returns
to Select text (PDF.js: the editor mode buttons toggle, "no editor" is the default). -/
inductive Mode where
  /-- Select text (the default): a drag selects text, a click selects a mark or follows a
  link. -/
  | select
  /-- Highlight (task 9.8): a text selection is highlighted on mouse-up. -/
  | highlight
  /-- Add text (FreeText, task 9.9): a click places a text box. -/
  | text
  /-- Draw (Ink, task 9.9): a drag draws a stroke. -/
  | draw
  deriving DecidableEq, Repr, Inhabited

/-- The active tool of tool state `u`. -/
def Mode.of (u : Bubble.Ui) : Mode :=
  match u.editor with
  | .text => .text
  | .draw => .draw
  | .none => if u.tool then .highlight else .select

/-- The toolbar tool (`Tool`) of a mode: its button is the one shown pressed. -/
def Mode.tool : Mode → Tool
  | .select => .select
  | .highlight => .highlight
  | .text => .text
  | .draw => .draw

/-- The tools that are modes, in toolbar order (their buttons show the active one pressed). -/
def modeTools : List Tool := [.select, .highlight, .text, .draw]

/-- Whether the button of tool `t` shows pressed in tool state `u`: exactly the active
mode's. -/
def pressed (u : Bubble.Ui) (t : Tool) : Bool := (Mode.of u).tool == t

/-- The Select text button: turns the other tools off (with their pop-overs). -/
def selectTool (u : Bubble.Ui) : Bubble.Ui :=
  { u with tool := false, popover := false, editor := .none, edPop := false }

/-- What lies under the mouse pointer on the page canvas. -/
inductive Hit where
  /-- A glyph box of the page text (`Select.Cell.box`). -/
  | text
  /-- A link annotation (`Links.linkAt`). -/
  | link
  /-- A mark: a highlight, a note, free text or a drawing (`Marks.Store.hitAt`). -/
  | mark
  /-- Nothing of these (the page background, or off the pages). -/
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- The hit of a pointer over a mark, a link and text (any of them): the same order a click
uses (`Viewer.dragTo`: marks lie above links, and links above the text). -/
def hitOf (mark link text : Bool) : Hit :=
  if mark then .mark else if link then .link else if text then .text else .empty

/-- The Tk cursor of the page canvas for tool `m` over `h` (`""`: the widget default, the
platform arrow). The names are Tk's portable ones that Tk Aqua maps to native cursors
(`xterm` → I-beam, `hand2` → pointing hand, `crosshair` → crosshair):

* Draw: `crosshair` everywhere (a press always starts a stroke; PDF.js shows a pen).
* A mark (other tools): `hand2` — a click selects it (a text box or drawing is also grabbed
  and moved), as a link click follows the link. A drag that starts on a highlight still
  selects the text under it.
* Add text: `xterm` elsewhere (PDF.js: `--editorFreeText-editing-cursor: text`): a click
  places a text box, also over a link.
* Select text and Highlight: `hand2` over a link, `xterm` over text, else the arrow. (PDF.js's
  free highlight, a crosshair-like pen over non-text in Highlight mode, is not implemented
  here: the Highlight tool only highlights selected text.) -/
def cursorFor : Mode → Hit → String
  | .draw, _ => "crosshair"
  | _, .mark => "hand2"
  | .text, _ => "xterm"
  | _, .link => "hand2"
  | _, .text => "xterm"
  | _, .empty => ""

/-- The default tool state has Select text active. -/
theorem Mode.of_default : Mode.of {} = .select := rfl

/-- The Select text button always makes Select text the active tool. -/
theorem Mode.of_selectTool (u : Bubble.Ui) : Mode.of (selectTool u) = .select := rfl

/-- Exactly one tool button shows pressed, whatever the tool state. -/
theorem pressed_unique (u : Bubble.Ui) : (modeTools.filter (pressed u)).length = 1 := by
  unfold pressed Mode.of
  cases u.editor <;> (try cases u.tool) <;> decide

/-- Turning Add text or Draw off (its button again) returns to Select text when it was the
active tool before. -/
theorem Mode.of_selectEditor_twice (u : Bubble.Ui) (e : Bubble.Editor) (h : Mode.of u = .select) :
    Mode.of ((u.selectEditor e).selectEditor e) = .select := by
  unfold Mode.of at h ⊢
  unfold Bubble.Ui.selectEditor
  cases hu : u.editor <;> cases e <;> rw [hu] at h <;> simp_all <;> split <;> simp_all

/-- Turning Highlight off (its button again, without a selection) returns to Select text when
it was the active tool before. -/
theorem Mode.of_toolClick_twice (u : Bubble.Ui) (h : Mode.of u = .select) :
    Mode.of ((u.toolClick false).1.toolClick false).1 = .select := by
  unfold Mode.of at h ⊢
  unfold Bubble.Ui.toolClick
  cases hu : u.editor <;> rw [hu] at h <;> simp_all <;> split <;> simp_all

-- Select text is the default and pressed; Highlight, Add text, Draw take over and give back.
#guard Mode.of {} == .select && modeTools.filter (pressed {}) == [.select]
#guard Mode.of ({} : Bubble.Ui).toggleTool == .highlight &&
  Mode.of (({} : Bubble.Ui).selectEditor .draw) == .draw &&
  Mode.of (({} : Bubble.Ui).selectEditor .text) == .text
#guard Mode.of ((({} : Bubble.Ui).selectEditor .draw).selectEditor .draw) == .select
#guard Mode.of (((({} : Bubble.Ui).toolClick false).1).toolClick false).1 == .select
#guard Mode.of (selectTool (({} : Bubble.Ui).selectEditor .draw)) == .select &&
  !(selectTool (({} : Bubble.Ui).selectEditor .draw)).edPop &&
  !(selectTool ({ tool := true, popover := true } : Bubble.Ui)).popover
-- Escape closes the pop-over and keeps the tool (task 10.6).
#guard Mode.of ({ editor := .draw, edPop := true } : Bubble.Ui).escape == .draw
#guard Mode.of ({ tool := true, popover := true } : Bubble.Ui).escape == .highlight
-- The hit order: mark, link, text.
#guard hitOf true true true == .mark && hitOf false true true == .link &&
  hitOf false false true == .text && hitOf false false false == .empty
-- The cursor table.
#guard cursorFor .select .text == "xterm" && cursorFor .select .link == "hand2" &&
  cursorFor .select .mark == "hand2" && cursorFor .select .empty == ""
#guard cursorFor .highlight .text == "xterm" && cursorFor .highlight .link == "hand2" &&
  cursorFor .highlight .empty == ""
#guard [Hit.text, .link, .mark, .empty].all (cursorFor .draw · == "crosshair")
#guard cursorFor .text .text == "xterm" && cursorFor .text .link == "xterm" &&
  cursorFor .text .empty == "xterm" && cursorFor .text .mark == "hand2"

/-! ## Transients and their dismissal (task 10.6) -/

/-- A transient: a part of the window that opens on request and goes away on Escape or a click
elsewhere (Plan.md §6 Phase 10). The selection bubble is not one of them: it belongs to the
selection, which Escape and a click on the page clear (task 9.8). -/
inductive Transient where
  /-- The note popup `.note` (a toplevel; Escape and a click-away go to the note editor's mode
  machine, `Note.step`, task 16.4: in edit mode Escape only leaves edit mode). -/
  | note
  /-- The edit bubble's colour picker (canvas items on `.c`). -/
  | picker
  /-- The Highlight tool's pop-over `.hlbar` (the tool stays on when it closes). -/
  | hlPop
  /-- The Add text / Draw pop-over `.edbar` (the mode stays on when it closes). -/
  | edPop
  /-- The go-to-page bar `.goto`. -/
  | goto
  /-- The find bar `.find`. -/
  | find
  deriving DecidableEq, Repr, Inhabited

/-- Tk path of the page canvas. -/
def pagePath : String := ".c"

/-- The transients from the topmost down (the order Escape closes them in): the note popup is
its own window above everything; the picker sits on the bubble on the page; the pop-overs
hang over the page from the toolbar; the bars sit under the toolbar. -/
def Transient.order : List Transient := [.note, .picker, .hlPop, .edPop, .goto, .find]

/-- The Tk paths (with their descendants) where a press leaves transient `t` open: `t`'s own
widgets, the toolbar button that toggles it (its own click decides), and for the picker and
the tool pop-overs the page canvas. A press on the page goes to the viewer's `press`, which
closes the picker unless it hits the picker or its colour button (task 9.8); the tool
pop-overs stay open over the page because a click there uses their tool, and their swatches
restyle what it selects (PDF.js keeps the parameters toolbar open with the editor mode). -/
def Transient.keepPaths : Transient → List String
  | .note => [".note"]
  | .picker => [pagePath]
  | .hlPop => [".hlbar", ".bar.highlight", pagePath]
  | .edPop => [".edbar", ".bar.text", ".bar.draw", pagePath]
  | .goto => [".goto"]
  | .find => [".find"]

/-- Whether Tk path `w` is `p` or one of its descendants. -/
def within (w p : String) : Bool := w == p || w.startsWith (p ++ ".")

/-- Whether a press on widget `w` leaves `t` open. -/
def Transient.keeps (t : Transient) (w : String) : Bool := t.keepPaths.any (within w)

/-- The transients that cannot be open together with `t` (opening `t` closes them): the two
bars share the place under the toolbar; the two tool pop-overs belong to exclusive modes
(`Bubble.Ui.selectEditor`, `Bubble.Ui.toolClick`). -/
def Transient.rivals : Transient → List Transient
  | .find => [.goto]
  | .goto => [.find]
  | .hlPop => [.edPop]
  | .edPop => [.hlPop]
  | _ => []

/-- The topmost of the open transients `opened`. -/
def topmost (opened : List Transient) : Option Transient :=
  Transient.order.find? (opened.contains ·)

/-- Escape: the transients to close, the topmost open one (none when nothing is open; then
Escape goes on to its other jobs, such as leaving full screen). -/
def onEscape (opened : List Transient) : List Transient := (topmost opened).toList

/-- A mouse press on widget `w`: the open transients it closes (every one that does not keep
`w`). The press itself is not consumed. -/
def onClick (opened : List Transient) (w : String) : List Transient :=
  opened.filter (!·.keeps w)

/-- Opening `t`: the open transients to close first (its rivals). -/
def onOpen (opened : List Transient) (t : Transient) : List Transient :=
  opened.filter (t.rivals.contains ·)

/-- Whether the press that dismisses a transient is consumed: no, it still selects, places or
activates what it hits (PDF.js closes the secondary toolbar and lets the click through). -/
def clickConsumed : Bool := false

/-- Closing transient `t` in the tool state (`Bubble.Ui`): the picker and the pop-overs are
flags there (the tool and the mode stay on); the others live in Tk only. -/
def Transient.closeUi : Transient → Bubble.Ui → Bubble.Ui
  | .picker, u => { u with picker := false }
  | .hlPop, u => { u with popover := false }
  | .edPop, u => { u with edPop := false }
  | _, u => u

/-- Every transient is in `Transient.order`. -/
theorem Transient.mem_order (t : Transient) : t ∈ Transient.order := by
  cases t <;> simp [Transient.order]

/-- Escape closes at most one transient, and only an open one. -/
theorem onEscape_sub (opened : List Transient) :
    (onEscape opened).length ≤ 1 ∧ ∀ t ∈ onEscape opened, t ∈ opened := by
  unfold onEscape topmost
  cases h : Transient.order.find? (opened.contains ·) with
  | none => simp
  | some t =>
    have := List.find?_some h
    simp only [Option.toList_some, List.length_singleton, Nat.le_refl, List.mem_singleton,
      forall_eq, true_and]
    simpa using this

/-- Escape closes something whenever something is open. -/
theorem onEscape_nonempty (opened : List Transient) (h : opened ≠ []) : onEscape opened ≠ [] := by
  unfold onEscape topmost
  cases hf : Transient.order.find? (opened.contains ·) with
  | some _ => simp
  | none =>
    exfalso
    match opened, h with
    | t :: _, _ =>
      have := List.find?_eq_none.mp hf t (Transient.mem_order t)
      simp at this

/-- A press closes exactly the open transients that do not keep the pressed widget. -/
theorem mem_onClick (opened : List Transient) (w : String) (t : Transient) :
    t ∈ onClick opened w ↔ t ∈ opened ∧ t.keeps w = false := by
  simp [onClick]

/-- After opening `t` and closing `onOpen opened t`, none of `t`'s rivals is left open. -/
theorem onOpen_rivals (opened : List Transient) (t u : Transient) (hu : u ∈ opened)
    (hr : u ∈ t.rivals) : u ∈ onOpen opened t := by
  simp [onOpen, hu, hr]

/-- No transient is its own rival (opening one never closes itself). -/
theorem Transient.not_self_rival (t : Transient) : t ∉ t.rivals := by
  cases t <;> simp [Transient.rivals]

-- Escape: the note popup first, then the picker, a pop-over, a bar; nothing open, nothing.
#guard onEscape [.find, .hlPop, .note] == [.note]
#guard onEscape [.find, .hlPop] == [.hlPop]
#guard onEscape [.find, .picker, .edPop] == [.picker]
#guard onEscape [.find] == [.find] && onEscape [.goto] == [.goto] && onEscape [] == []
-- A press inside a transient, or on the button that toggles it, keeps it open.
#guard onClick [.find] ".find.e" == [] && onClick [.find] ".find.close" == []
#guard onClick [.goto] ".goto" == [] && onClick [.note] ".note.t" == []
#guard onClick [.hlPop] ".hlbar" == [] && onClick [.hlPop] ".bar.highlight" == []
#guard onClick [.edPop] ".edbar" == [] && onClick [.edPop] ".bar.draw" == [] &&
  onClick [.edPop] ".bar.text" == []
-- A press elsewhere closes it: the toolbar, the sidebar, the other bar.
#guard onClick [.find] ".c" == [.find] && onClick [.goto] ".c" == [.goto]
#guard onClick [.hlPop] ".bar.zin" == [.hlPop] && onClick [.hlPop] ".ol.th" == [.hlPop]
#guard onClick [.edPop] ".bar.highlight" == [.edPop] && onClick [.edPop] ".ol.t" == [.edPop]
#guard onClick [.find, .hlPop] ".goto.e" == [.find, .hlPop]
#guard onClick [.note] ".c" == [.note] && onClick [.note] ".bar.more" == [.note]
-- The page keeps the tool pop-overs and the picker (`press` handles the picker), and its
-- children (the free-text editor `.c.ft`) count as the page; `.cx` would not.
#guard onClick [.hlPop, .edPop, .picker, .find, .note] ".c" == [.find, .note]
#guard onClick [.edPop, .find] ".c.ft" == [.find]
#guard !within ".findx" ".find" && within ".find.e" ".find" && !within ".cx" ".c"
#guard onClick [.picker] ".bar.zin" == [.picker]
-- Opening a bar closes the other; opening a pop-over closes the other one.
#guard onOpen [.find, .hlPop] .goto == [.find] && onOpen [.goto, .note] .find == [.goto]
#guard onOpen [.hlPop, .find] .edPop == [.hlPop] && onOpen [.find] .note == []
#guard !clickConsumed
-- Closing a pop-over keeps its tool or mode on.
#guard (Transient.hlPop.closeUi { tool := true, popover := true }) ==
  ({ tool := true, popover := false } : Bubble.Ui)
#guard (Transient.edPop.closeUi { editor := .text, edPop := true }).editor == .text

/-- The zoom choice for an open destination's zoom (task 9.r8, rule O5 of
`Core.Doc.OpenSettings`): a percentage clamped to the viewer's 25–800 %; Fit and FitR → Page
Fit; FitH → Page Width; FitV → Page Fit (best effort: there is no fit-height choice; for a
portrait page in a landscape window it is the same zoom); `keep` → unchanged. Moved here from
the Tk viewer (`Viewer.applyOpenSettings`) for the native shell (task 11.3c2). -/
def zoomChoiceOf (z : Core.Doc.OpenSettings.Zoom) (cur : ZoomChoice) : ZoomChoice :=
  match z with
  | .keep => cur
  | .percent p => .pct (max View.minPct (min View.maxPct p))
  | .fitPage | .fitHeight => .pageFit
  | .fitWidth => .pageWidth

#guard zoomChoiceOf (.percent 150) .auto == .pct 150 && zoomChoiceOf (.percent 5) .auto == .pct 25 &&
  zoomChoiceOf (.percent 6400) .auto == .pct 800 && zoomChoiceOf .keep .auto == .auto &&
  zoomChoiceOf .fitHeight .auto == .pageFit && zoomChoiceOf .fitWidth .auto == .pageWidth

end SafePdf.Shell.App.Toolbar
