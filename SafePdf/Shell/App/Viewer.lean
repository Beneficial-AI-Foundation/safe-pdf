import SafePdf.Shell.App.Ops
import SafePdf.Shell.App.Tcl
import SafePdf.Shell.App.View
import SafePdf.Shell.App.Select
import SafePdf.Shell.App.Links
import SafePdf.Shell.App.Menu
import SafePdf.Shell.App.Toolbar
import SafePdf.Shell.App.Sidebar
import SafePdf.Shell.App.Attach
import SafePdf.Shell.App.Marks
import SafePdf.Shell.App.Note
import SafePdf.Shell.App.Bubble
import SafePdf.Shell.App.Save
import SafePdf.Shell.App.Xfdf
import SafePdf.Shell.App.Icons
import SafePdf.Shell.App.Budget
import SafePdf.Core.Annot
import SafePdf.Shell.Read
import SafePdf.Shell.Views.Common
import SafePdf.Shell.Fonts
import SafePdf.Shell.Worker.ClientApp
import SafePdf.Shell.App.Fallback

/-!
# Native viewer (tasks 8.2a–8.2d, 9.1–9.4, 9.5c, 9.7, 9.8; Plan.md §6 Phases 8–9, §8 native app, §10 `SafePdf/Shell/`)

The unverified, replaceable shell of the viewer (Plan.md §8): one Tk window with a menubar
(File / Edit / View / Go, built from the Tk-free model `Menu.menubar`, entries enabled by
`Menu.Cmd.enabled` and kept in step after every event by `syncMenus`; task 9.1), a toolbar and
a sidebar imitating PDF.js, Firefox's viewer (task 9.7; built from the Tk-free models
`Toolbar.layout` and `Sidebar.rows`; since task 9.r9 with view buttons for its panels
(`Sidebar.panels`): the outline, lazily rendered page thumbnails (`thumbView`), attachments
(task 9.r10) and layers (task 9.r11b, `fillLayers`, `layerClick`)): sidebar toggle, page arrows, page field, zoom −/+ and
drop-down, the Highlight tool (task 9.4) and disabled placeholders for the other annotation
tools, `»` overflow menu; the design reference is
cited in `docs/viewer.md`, nothing of PDF.js is copied), a scrollable canvas showing the
current page as a Tk photo image, and a status line.
Ledger Decisions 8.1 chose Tcl/Tk through the C shim `c/tk_shim.c`.

* **Opening.** A file named on the command line, else `tk_getOpenFile` (also Ctrl+O and the
  Open… button). The file is read through the cap (`Shell.Read.readFile`, at most
  `Limits.maxInputBytes`, task 12.1) and, since task 13.14a, **not parsed here**: the document
  worker opens the bytes and answers the document facts (`docFacts`: page boxes and rotations,
  labels, open settings, layers, attachments, saved marks), which fill the window
  (`openWith`, `checkOpen`, `finishOpen`); the open waits at most 100 ms, then the window keeps
  running; an open past the worker deadline ends with "cannot open: the document took too
  long". Release builds have no in-process fallback (`Fallback`, ledger Decision 13.12).
* **Rendering.** The verified full-page renderer `Core.Raster.Glyph.renderDocPage` with a
  fresh decoded-bytes budget per page (as the inspector's `raster` view), at the zoom of the
  current `View.Mode` (fit page, fit width, or a percentage of actual size: 100 % = 72 dpi ×
  `tk scaling`) and the user rotation (added to the page's `/Rotate` by the renderer through
  `rotAdd`). A page whose whole image at the zoom would exceed `Budget.Ceilings.pagePixels`
  (10 Mpx) is **tiled** (task 16.12, issue #38; Decisions 16.8): laid out at the real zoom and
  drawn as 512-pixel tile photos (`View.tilesFor`, rendered by the document worker's region
  requests, `Worker.ClientApp.Session.submitRegion`) for the visible band plus a one-tile
  ring, budgeted per view (`View.viewTiles`), over its white frame while they arrive
  (`tileView`); until 16.12 the zoom was lowered instead ("zoom limited"). An untiled page
  whose side exceeds `Limits.maxPageSide` is cropped by the renderer (status line says so).
  Non-embedded fonts are painted with the substitute programs `Shell.Fonts.loadSubstFonts`
  finds at start-up (task 7.7, `docs/raster.md`; `State.subst`).
* **Page cache** (`View.RenderCache`): render results keyed by (document generation, page, zoom,
  rotation) and, for tiles, the tile's column and row (task 16.12), LRU, at most `Budget.Ceilings.cacheBytes` (96 MiB) of images. After a page is shown the
  next page is prefetched 100 ms later (on a worker, below) when it is at most
  `prefetchPixels` pixels.
* **Rendering on worker threads** (task 8.8). Every render runs on a dedicated thread
  (`submit`: `IO.asTask` around the pure renderer; at most `maxJobs` at once, one kept free for
  the current page); Tk is only touched on the main thread. An event that must show the
  current page (its spread) waits for its render at most `State.syncWaitMs` (100 ms; smoke
  mode: until done), so fast pages appear at once; otherwise the page shows its white frame
  with a small "Rendering…" (`showWaiting`) and a `poll` event every `pollMs` while renders
  run takes the finished ones (`finish`, into the cache) and shows those still wanted
  (`place`): the same document, zoom and rotation (the cache key, which carries the document
  generation), page in view. Results for an old zoom, rotation or document are dropped
  (`staleDropped`); a render cannot be interrupted (the renderer is pure), so it keeps its
  slot until it ends. `main` exits the process when the window closes instead of waiting for
  a running render.
* **Scrolling.** The canvas has scroll bars; its scroll region is the page image plus a margin.
  Keys (Tcl proc `::safepdf::step`): `Down`/`Up` and `Right`/`Left` scroll by a tenth of the window,
  `Next`/`space` and `Prior`/`BackSpace`/`Shift+space` by a window. Past the bottom (right) edge
  they move to the top of the next page; past the top they move to the bottom of the previous
  page (page-at-a-time). The mouse wheel does the same (task 9.2, `wheel`, logic in
  `View.wheelStep`: small deltas accumulate, the page turns only after the view reached the
  edge and the wheel pushes on past it; task 9.r1: each axis has its own state, nothing is
  swallowed after a turn and the push beyond the threshold flows on into the new page);
  Shift+wheel scrolls horizontally without turning pages; Ctrl+wheel zooms about the mouse
  pointer.
* **View modes** (task 9.3, pure layout in `View`): the View menu and the overflow menu choose
  the scroll mode (Page / Vertical Scrolling) and the spread mode (No / Odd / Even Spreads):
  single page, continuous, facing, continuous facing. Files open in continuous (Vertical
  Scrolling, No Spreads; task 9.r1). `computeLayout` places the pages
  (`View.layoutRows`) as `Slot`s; every page on the canvas has a white frame and its own photo
  `::safepdf::pgN`; the current page (its spread in the facing view) is shown first, the
  other pages in view and their neighbours follow (`viewChanged`, `renderMore`, workers and
  `poll`), and photos of pages out of view are deleted. In the continuous modes the
  current page is the page under the window centre, the wheel just scrolls, and paging moves by
  spreads. Pointer positions map through the slot of the page under them (`pagePointAt`), so
  selection, links, marks, bubbles and search work on every page shown.
* **Anchoring (C2).** Before a zoom or rotation change the viewer reads the canvas point under
  the mouse (Ctrl+wheel) or at the window centre, maps it to page space with `Geom.toPage`;
  after the new image is shown it maps that page point back with `Geom.toScreen`
  (`View.reanchor`) and scrolls so it lies under the same window position.
* **Selection and copy** (task 8.2c, pure logic in `Select`). A page's text is extracted on
  first use (`Annot.extractDocPageAnnots`, fresh budget, as the text view) and cached per page
  as a `Select.PageIndex` (glyph cells in reading order with page-space boxes, plus the
  normalised search text). A mouse press/drag/release maps the window positions to page space
  with `Geom.toPage` and selects the glyphs between the nearest glyphs in reading order;
  double-click selects a word; Ctrl+A the page. The selection is drawn over the page image
  (tag `sel`; the image is not re-rendered) as one translucent light-blue band per line on
  both platforms (task 10.18, `Select.selBands`: full line height, consecutive lines of a
  paragraph touching; photo image items, `Tint`, `::safepdf::tint` of task 10.10). Ctrl+C or the
  context menu (right button) copies `Select.rangeText` to the clipboard (`clipboard append`,
  the text passed as one quoted word).
* **Search** (Ctrl+F opens the find bar; Enter/F3 next, Shift+Enter/Shift+F3 previous, Escape
  closes): case-insensitive, whitespace-normalised (`Select.normQuery`), page by page from the
  current hit, wrapping around the document; pages are extracted lazily. All hits of the
  current page are highlighted (tag `hit`, the current one in orange) and the current hit is
  scrolled into view; the status line says `"q": hit k/n on page p` (k of the n hits of that
  page) or `"q": not found`.
* **Navigation** (task 8.2d, pure logic in `Links`). The outline (`Nav.outline`) fills a
  tree (a text widget, task 9.7) in the left pane of a paned window (the sidebar, opened as the
  page mode says, `Sidebar.onLoad`; F9, the sidebar button or the context menu toggle it); clicking an item jumps to its
  destination page, scrolled to the destination's position (`/XYZ`, `/FitH`, `/FitR`, … left/top
  mapped with `Geom.toScreen`, C2). Links (`Links.pageLinks`, read per page on first use):
  over a link the cursor is a hand and the status line shows the target (`go to page …`, or
  the full address of a URI as `Links.uriText`); a click in place on an internal link (also
  through a named destination) jumps; a click on a URI link opens the `::safepdf::askUri`
  dialog showing the exact address and, only when confirmed, copies it to the clipboard —
  nothing is ever opened or launched. Jumps (links, outline, Ctrl+G) record the previous place
  (page and scroll fractions) in a back/forward history (Alt+Left/Alt+Right, toolbar). Page
  labels (`Nav.labelTable`) appear in the title, toolbar and status line (`page iii (3/120)`);
  Ctrl+G opens a go-to bar accepting a label or a page number (`Links.gotoPage`).
* **Attachments** (task 9.r10, data from the verified `Core.Doc.Attachments`, model in
  `Attach`): the sidebar's attachments panel (`.ol.at`, plugged into 9.r9's switcher) lists
  the embedded files (name, size known without decoding; description and details as a
  tooltip). Files are decoded only on demand: Save attachment as… (double-click, Return, the
  context menu; `saveAttachment` writes the decoded bytes to a file chosen with
  `tk_getSaveFile`, the opened PDF, read-only files and folders refused, `Save.writeAtomic`)
  and the tooltip's probe (at most 16 MB, `attProbe`). An attachment is never opened or run.
  A click on a file attachment annotation's icon selects its row.
* **Marks** (task 9.4, pure model in `Marks`): highlights of the selection in PDF.js's five
  colours (toolbar Highlight button, `h`, Edit menu, context-menu colour cascade) and notes
  (Add note… on the selection or at the right-clicked point; a popup edits the text), kept in
  memory per document in page space (`Marks.Store`, stable ids). Highlights are multiplied
  into the shown page image (`Marks.composite`, PDF.js's `mix-blend-mode: multiply`); note
  icons, note anchors and the selected-mark outline are canvas items (tag `mark`). A click on
  a mark selects it (a note also opens its popup); Delete or Edit → Delete mark removes it,
  a colour entry recolours it.
* **Notes UX** (task 16.4, Plan.md §6 Phase 16): the note icon is the rounded sticky note of
  `Core.Write.Annots.noteGlyph` (`drawNoteIcon`: the saved appearance's geometry as `-smooth
  raw` polygons, mapped through the page transform); a moved quad note's icon has a dashed
  leader line to its first quad (`drawNote`, `leaderEnds`). Dragging a note icon moves the
  note (`noteDrag`: past `noteDragPx` the canvas items follow the pointer under a move cursor,
  the release applies `Marks.Store.moveNote` as one undo step; a point note moves its point, a
  quad note only its icon and stays a highlight's comment; saved notes through the preview);
  less movement is a click, which opens the note, and a double click on the icon edits it.
  The note popup is the mode machine `Note.step` (`noteStep`, `noteApply`): read-only on open
  (Edit, Delete), a double click or Edit edits (Save, Cancel), Return saves and returns to
  view, Ctrl+Return (⌘Return) inserts a newline, Escape discards in edit and closes in view, a
  click-away saves and closes, the close button follows 9.r12; opening another note, a delete
  elsewhere and undo/redo (`changed`) go through it too; a new note opens in edit.
* **Selection bubble and Highlight pop-over** (task 9.8, pure logic in `Bubble`): after a
  text selection a floating bubble at the selection's end with Highlight and Add comment (task
  9.r4: a note anchored to the selection; tooltips on both); on a selected highlight
  the edit bubble (colour swatch with a picker, Comment, Delete), canvas items placed again on
  every redraw (`drawBubble`); the toolbar's Highlight button without a selection toggles the
  Highlight tool and its pop-over `.hlbar` (swatches, thickness slider, "Show all"; `syncTool`,
  `drawPopover`); with the tool on a mouse-up that selects text highlights it at once; Escape
  closes the pop-over and dismisses the bubble.
* **Dismissal** (task 10.6, rule in `Toolbar.Transient`): the note popup, the colour picker,
  the Highlight and Add text / Draw pop-overs and the go-to / find bars all close on Escape
  (the topmost one; only with none open does Escape leave full screen) and on a mouse press
  elsewhere in the main window (`::safepdf::clickAway` on the tag `all`, `clickAway`; the
  press is not consumed). A press on the page keeps the tool pop-overs (their tool is in use
  there) and is the picker's own (`press`); the note editor gets Escape or the click-away
  as an event of its mode machine (task 16.4, `dismiss`; a press on the shown note's own
  icon is none); opening the find or go-to bar closes the other (`opening`).
* **Review 2026-11-23** (task 9.r4): the toolbar's view-mode drop-down `.bar.vmode` after the
  page count (`Toolbar.ViewChoice`, kept in sync with the View and `»` menus by
  `setViewMode` / `showViewChoice`); opening or closing the outline sidebar lays the pages out
  for the canvas's new width from inside its `<Configure>` binding (`showOutline`,
  `::safepdf::resizeSoon`), so the page never shows at the old offset (the Page Fit flicker).
* **Add text and Draw** (task 9.9, PDF.js's FreeText and Ink editors; pure state in
  `Bubble.Ui`/`Bubble.EdPop`, marks in `Marks`): the toolbar's Add text and Draw buttons turn
  their mode on with a parameter pop-over `.edbar` (`drawEdPop`: colour swatches, Font size /
  Thickness / Opacity sliders), exclusive with the Highlight tool. Add text: a click on the
  page opens a text box (a Tk text widget in a canvas window, tag `ftedit`, Helvetica at the
  font size × zoom in the chosen colour); a click elsewhere or Escape commits it as a free-text
  mark (an empty box is dropped); a double click on a text box edits it again. Draw: each
  press–drag–release draws a stroke (canvas line `inkcur`); the strokes of one session (until
  the mode is left, Escape, or the drawing is on another page) form one ink mark. Free text
  and drawings are selected by a click, moved by dragging them (`Marks.Store.translate`),
  deleted with Delete or their bubble's Delete; the pop-over's colour and sliders apply to the
  selected one of the mode's kind. Unsaved ones are canvas items (`drawMarks`), saved ones are
  drawn by the renderer from their appearance streams (edits through the preview). Add
  comment adds a note (`addNote`).
* **The readers' annotation cap** (task 13.42, fuzz finding F5): an add (highlight, note,
  text box, a new drawing, an XFDF import as a whole) that would leave its page with more
  annotations than `Annot.maxAnnots` (4,096, what every reader here reads back) is refused
  with a status-line message (`capCheck`, `Marks.Store.capCheck`, `Marks.Store.overCap`,
  `Marks.capRefusal`) and changes nothing; Save would refuse it anyway. The count is what Save
  writes for the store (`Marks.Store.slotsByPage`) plus the page's other annotations
  (`othersOn`, task 13.59: the worker facts' `/Annots` count of the page, as the writer counts
  it, minus our saved entries and their popups on the page, `Protocol.DocFacts.othersOn`).
* **Delete, undo and redo** (task 10.7): Delete or Backspace removes the selected mark
  (Backspace without one scrolls back, as before); Ctrl+Z / Edit → Undo and Ctrl+Shift+Z /
  Edit → Redo (Command+Z / Command+Shift+Z on macOS) step through `Marks.History`: every edit
  is recorded by `marksChanged` (one slider drag is one step), at most 100 steps, cleared
  when a document is opened (also the reopen after Save: the file's marks are read back
  rounded, so the steps before it would not line up). Only the marks are restored, so the
  title's `*` and Save follow `Marks.Store.dirty`: undoing back to the opened state is clean.
  The text fields (note popup, find and go-to bars, page field, text box) have their own bind
  tags, so their Backspace, Delete and Ctrl+Z stay theirs.
* **macOS keys and the icon** (task 9.r3): after the window is built, `Menu.platformScript`
  gives every Ctrl binding its Command twin on aqua (menu labels `Command-S`, ⌘ in the Save
  tooltip and status hints via `keyText`, `::tk::mac::Quit` → Quit); `setIcon` sets the
  embedded `Icons` PNGs with `wm iconphoto . -default`. Task 10.9 adds the macOS
  conventions (`Menu.Cmd.macKeys`, `Menu.Action`: ⌘G / ⇧⌘G find, ⌥⌘G go to page, ⌘[ / ⌘],
  ⌘↑ / ⌘↓, ⌃⌘S, ⌃⌘H, ⌘R / ⌘L, ⌘9) and ⌘. in the dialogs (`::safepdf::cancelBind`).
* **Saving** (tasks 9.5c, 9.r2; Tk-free flow and decisions in `Save`): Ctrl+S / File → Save /
  the toolbar's Save writes the unsaved marks **into the opened file** as an incremental
  update (Plan S8/C7, Decision 2026-11-23), checked by a strict reopen and read-back, refused
  when the file changed on disk since it was opened (then Save As… is offered) or is
  read-only, written to a temporary file next to it and renamed over it (permissions kept),
  then reopened in place; the first overwrite of a session asks Overwrite / Save As… / Cancel
  (`overwriteInto`). Save As… (Ctrl+Shift+S) writes a chosen new file, proposing
  `STEM-annotated.pdf`. On open our marks (`/NM safepdf-mark-ID`) are restored as saved marks, drawn by the
  renderer. Saved marks can be recoloured, deleted and their text edited (task 9.5g): Save
  writes one update with additions, supersessions and removals (writer rule W11); until then
  the pages are rendered from a **preview** (`State.view`, `updatePreview`: the same writer's
  output with only the edits of saved marks, built in memory and reopened strictly), so an
  edit shows at once. A highlight's comment is written into it (`/Contents` + `/Popup`, as
  pdf.js); its icon is drawn by the viewer. The title starts with `* ` while there are
  unsaved changes; Close, Quit (menu, Ctrl+Q, `::safepdf::quit`, `::tk::mac::Quit` on aqua),
  the window's close button and Open… ask Save / Don't Save / Cancel (`confirmDiscard`; a
  failed save or Cancel keeps the document). Writer errors go to the status line.
* **XFDF** (task 9.11, Tk-free reader/writer in `Xfdf`): File → Import annotations… /
  Export annotations… (also in the `»` menu) with Tk file dialogs filtered to `.xfdf`. Import
  reads the file bounded and total (`Xfdf.readFile`, pages checked against the document),
  adds the marks not already present as unsaved marks (`Xfdf.importItems`) and reports
  "N imported, D already present, S skipped"; a refused file (DTD, unknown entity, limits,
  not XFDF, unreadable) only puts `Xfdf.Error.message` into the status line and changes
  nothing. Export writes every mark (`Xfdf.toXfdf`, a highlight's comment as `<contents>` of
  the `<highlight>`) atomically (`Save.writeAtomic`) to the chosen file, `STEM.xfdf` next to
  the PDF by default.
* **Errors** (unreadable file, parse error, render error, Tcl error) are shown in the status
  line; the window stays usable. Every event handler catches its own exceptions.
* **No data in script text.** Every Tcl command that carries data (file names, error messages,
  numbers) is built with `Tcl.cmd`/`Script.render`, whose literal words go through the proved
  `Tcl.quote` (`Tcl.parseScript_render`); the only raw script text is the constant UI setup.
* **No Tcl from other X clients** (task 8.7, defence in depth): Tk's `send` would let any
  client of the display evaluate Tcl in the viewer, so the shim deletes the `send` command
  inside `Shim.init`, right after Tk starts (`c/tk_shim.c`, the belt of task 17.6, together
  with `exec` and `socket`), which also withdraws the application from the display's registry
  (`winfo interps`); only the test executable `viewer-test` can keep `send`
  (`Shim.setTestOptions`, for `scripts/viewer-corpus.sh`). The X resource database
  (also writable by any client of the display) could give widgets script-valued options
  (`*Entry.validateCommand`, `*Menu.postCommand`, `*takeFocus`, …); `setupScript` first
  overrides every such option name (`resourceGuardScript`).
* **Document worker** (task 12.2c, Plan.md §6 Phase 12; `Worker.ClientApp.Session` in
  `SafePdf/Shell/Worker/Client.lean`). Pages and thumbnails are rendered, and the outline is
  read, by the `worker` executable found next to the viewer's (`workerExe`): one process per
  open document, sent the bytes the viewer read (capped, task 12.1; Save keeps using them).
  `submit`/`thumbSubmit` queue a render (`renderTask`: priority 0 for the current page or
  spread, 1 for other pages and the prefetch, 2 for thumbnails) and get a task, so `poll` and
  `showNow` work as with the render threads of task 8.8 and no event waits on the worker's
  pipes (except where it did before: `showNow`'s 100 ms and smoke mode). Superseded renders
  (an old zoom, rotation or document) are cancelled (`cancelStale`): dropped while queued,
  the worker killed and restarted when one runs longer than `preemptMs`; a page that blocks
  the current page is preempted the same way and rendered again later. A render without an
  answer within `workerDeadlineMs` (20 s) kills the worker: the page shows "rendering stopped:
  the document took too long", and the next request starts a fresh worker with the bytes
  again. Task 12.2d: renders carry the layers state (`State.oc`); the worker is started with
  the viewer's limits and font search as flags (`workerStart`: `SAFEPDF_SUBST_FONTS=0`,
  `$HOME`, `$SAFEPDF_FONT_DIR`); the selection/search text index (`pageIndex`) and the links
  (`linksOf`) come from the worker (`workerForText`; also while edited saved marks are
  previewed: from the document's own session, task 13.14b), asked for when a page is rendered
  so that pointer motion never waits (`wait := false`) and never extracts in this process. The
  outline is asynchronous (task 13.14a; no event waits for it; a failure says "outline
  unavailable: …"). Task 13.14b: **Save** is the worker's `saveBuild` (the update only, with an
  IV seed and a date from this process) appended to the bytes read, checked by `strictCheck` in a
  fresh worker, then written atomically (`Op.writeFileAtomic`; `buildSave`, `writeBuilt`; the
  window keeps running meanwhile, `awaitUi`); the **preview** of edited saved marks is the worker's
  `preview` update, rendered from `bytes ++ update` by a second session (`previewWorker`). The
  only in-process work left is the whole viewer in the development build `viewer-dev` without a
  worker (`State.inProcess`, always said on the status line; `docs/viewer.md`).
* **Test hooks** (task 17.4a, ledger Decisions 17.1 §8): the smoke drivers of
  `scripts/viewer-smoke.sh`, the corpus driver's Tk `send` and their environment variables
  live in the test executable `viewer-test` (`SafePdf.Shell.App.Smoke.*`), which runs this
  viewer through `mainWith` with a filled `Hooks` record. The shipped `viewer` passes the empty
  record, so it contains no test driver.

* **An `App` program** (task 17.4b, Plan.md §6 "Phase 17 — Capability theorems"): every
  function here is an `Effect.App` program; `program` is the viewer, run by the interpreter
  with the Tk backend (`Run.Tk.backend`). The state stays one `IO.Ref State` (`Op.newRef`/
  `getRef`/`modifyGetRef`); Tcl is `Op.tcl` (`run`) and `Op.tclScript` (`script`, the constant
  scripts); pixels `Op.photoPut`; renders and the worker's tasks `Op.fork`/`await`/`poll`; the
  worker `Worker.ClientApp` over `Op.worker*`; fonts the startup exception
  (`Fonts.substFontsApp`). Files only through grants: the open dialog (`openChosen`, XFDF
  import), the save dialog (Save As…, XFDF export, attachments; `checkTarget`), the overwrite
  question with the opened file as target (`chooseGrant`: `Op.askChoice` mints a `confirmed`
  grant; `State.ownGrants` keeps it for later saves) and the command line (`Op.cliGrant`).
  Window titles and clipboard text go through Tcl variables (`setTitle`, `setVar`), so a title
  containing `file` passes the monitor's deep scan of `wm`.

`docs/viewer.md` describes building and running it.
-/

namespace SafePdf.Shell.App.Viewer

open SafePdf.Shell
open SafePdf.Shell.Effect (App Grant DialogSpec ChoiceSpec)
open SafePdf.Core.Doc (Doc)
open SafePdf.Core.Raster (Clip.Image)
open SafePdf.Core.Raster.Geom (Pt Box rotAdd toPage toScreen)

/-! ## State -/

/-- Where to scroll after the next page image is shown. -/
inductive ScrollTo where
  /-- Top of the page (left edge kept). -/
  | top
  /-- Bottom of the page. -/
  | bottom
  /-- Keep the point `p` of page `page` under the window position `(wx, wy)` (C2 anchoring). -/
  | anchor (page wx wy : Nat) (p : Pt)
  /-- Show the page point (`left`, `top`) at the window's top-left corner (a destination's
  position; a missing coordinate is the page's left or top edge). -/
  | dest (left top : Option Rat)
  /-- Restore the scroll fractions `(x, y)` (history). -/
  | frac (x y : Rat)
  /-- Put the view's top `f` page heights below the top of page `page` (task 9.3: a new
  layout of the vertical modes keeps the place in the current page). -/
  | within (page : Nat) (f : Rat)

/-- How page `p` is displayed: zoom, total rotation (`/Rotate` + user rotation), page box,
whether it is tiled and whether the image is cropped. -/
structure ViewParams where
  /-- Zoom in pixels per page unit. -/
  zoom : Rat
  /-- Total rotation. -/
  rot : SafePdf.Core.Doc.Rotation
  /-- CropBox. -/
  box : Box
  /-- Task 16.12: the page's whole image at `zoom` exceeds `Budget.Ceilings.pagePixels`
  (`View.tiled`): it is drawn as tiles (`tileView`), never as one photo. -/
  tiled : Bool
  /-- The (untiled) image is cropped to `Limits.maxPageSide`. -/
  cropped : Bool

/-- A page laid out in the scroll region (task 9.3): its place (`View.layoutRows`) and how it
is displayed. -/
structure Slot where
  /-- Canvas position and pixel size of the page image. -/
  place : View.Place
  /-- Zoom, rotation and box it is drawn with. -/
  vp : ViewParams

/-- What a layout depends on (task 9.3): a change means a new layout. In the page scroll mode
the spread shown is part of it; in the vertical modes the current page is not (scrolling never
lays the pages out again). -/
structure LayoutKey where
  /-- Document generation. -/
  gen : Nat
  /-- Scroll mode. -/
  scroll : View.ScrollMode
  /-- Spread mode. -/
  spread : View.SpreadMode
  /-- Zoom choice. -/
  zoomSel : Toolbar.ZoomChoice
  /-- User rotation. -/
  rot : SafePdf.Core.Doc.Rotation
  /-- Canvas width. -/
  canvasW : Nat
  /-- Canvas height. -/
  canvasH : Nat
  /-- The spread shown (page scroll mode), else 0. -/
  spreadIx : Nat
  deriving DecidableEq

/-- How many partial pages `State.partialKeys` remembers (task 13.4d). -/
def partialKeysMax : Nat := 256

/-- What a render job gives: the result and the render time (ns), or `none` when it was
cancelled (task 12.2c: superseded before the worker answered; nothing is shown or cached). -/
abbrev RenderOut := Option (Except Error Clip.Image × Nat)

/-- A page render running on a worker thread (task 8.8) or queued for the document worker
(task 12.2c): what it renders, when it was asked for (`App.monoNanosNow`), the task, which
returns the result and the render time in nanoseconds, and the worker request id. -/
structure Job where
  /-- Document generation, page, zoom and rotation rendered. -/
  key : View.Key
  /-- Submission time (ns). -/
  start : Nat
  /-- The render (`IO.asTask` on a dedicated thread, or the worker's reply). -/
  task : Task RenderOut
  /-- The worker request (`Worker.ClientApp.Session.cancel`); `none` for an in-process render. -/
  id : Option Nat := none
  /-- Its reservation in `State.pool` (task 12.3), released when the job leaves its list. -/
  ticket : Option Budget.Ticket := none
  /-- Task 13.4d: finishes with `task`; `true` when the image is a **partial page** (the
  render work allowance was spent: the document worker answered `image … (complete := false)`,
  or the in-process render's `PageRender.exceeded`). -/
  incomplete : Task Bool := .pure false
  /-- Task 13.14b: the render was queued in the **preview session** (`State.previewWorker`),
  not the document's (its `id` is that session's). -/
  preview : Bool := false

/-- A text-index or links request queued for the document worker (task 12.2d): the page, the
document generation it was asked for, the worker request id and the reply. -/
structure SideJob where
  /-- Page index. -/
  page : Nat
  /-- `State.gen` when it was asked for (a reply for another generation is not cached). -/
  gen : Nat
  /-- The worker request (`Worker.ClientApp.Session.cancel`, `raise`). -/
  id : Nat
  /-- The worker's reply. -/
  task : Task Worker.Reply
  /-- Its reservation in `State.pool` (task 12.3), released when the reply is there or the
  request is dropped (`sweepSide`, `dropSideJob`). -/
  ticket : Option Budget.Ticket := none

/-- A tile of a tiled page (task 16.12; Decisions 16.8 (b)): the page's render key (document
generation, page, zoom, user rotation; the layers state is covered by the generation) and the
tile's grid column and row. -/
structure TileKey where
  /-- The page's key. -/
  key : View.Key
  /-- Grid column. -/
  col : Nat
  /-- Grid row. -/
  row : Nat
  deriving DecidableEq

/-- The render cache key of a tile. -/
def TileKey.render (k : TileKey) : View.RenderKey := .tile k.key k.col k.row

/-- A tile render queued for the document worker (`Worker.ClientApp.Session.submitRegion`) or
running on a thread in this process (task 16.12): as `Job`, with the tile. -/
structure TileJob where
  /-- The tile rendered. -/
  key : TileKey
  /-- Its rectangle in page-image pixels. -/
  tile : View.Tile
  /-- Submission time (ns). -/
  start : Nat
  /-- The render. -/
  task : Task RenderOut
  /-- The worker request; `none` for an in-process render. -/
  id : Option Nat := none
  /-- Its reservation in `State.pool`, released when the job leaves `State.tileJobs`. -/
  ticket : Option Budget.Ticket := none
  /-- Whether it went to the preview's worker (task 13.14b, `State.sessionOf`). -/
  preview : Bool := false

/-- A tile on the canvas (task 16.12): its key and rectangle, the render result before the
highlights are multiplied in (`Marks.compositeAt`), or why it is not shown, and whether it is
in the visible band (else in the ring). An `ok` tile holds a photo (`tilePhoto`) with a
reservation in `State.photoPool`. -/
structure TileShown where
  /-- The tile. -/
  key : TileKey
  /-- Its rectangle in page-image pixels. -/
  tile : View.Tile
  /-- The image, or the error text. -/
  res : Except String Clip.Image
  /-- In the visible band (not the ring). -/
  visible : Bool

/-- The free-text editor open on the canvas (task 9.9). -/
structure FtEdit where
  /-- The mark it edits (`none`: a new one). -/
  id : Option Nat
  /-- Page index. -/
  page : Nat
  /-- Upper-left corner of the box (page space). -/
  pos : Pt
  /-- Font size. -/
  size : Nat
  /-- Text colour. -/
  rgb : Marks.Rgb

/-- One page as the window lays it out (task 13.14a, from the worker's `docFacts`): the
effective CropBox (page space, origin included: `Box.ofRect page.cropBox`) and `/Rotate`. -/
structure PageGeom where
  /-- The effective CropBox. -/
  box : Box
  /-- The page's own rotation. -/
  rotate : SafePdf.Core.Doc.Rotation

/-- **The open document as the window holds it** (task 13.14a): the bytes the viewer read
(capped, task 12.1; the worker gets the same bytes, Save keeps using them) and the facts the
document worker sent (`Worker.Protocol.DocFacts`: page boxes and rotations, labels, open
settings, layers, attachments, protection, the saved marks). No parse of this process. -/
structure Opened where
  /-- The bytes the viewer read. -/
  bytes : ByteArray
  /-- Per page: CropBox and rotation. -/
  pages : Array PageGeom
  /-- Everything the worker said about the document at open. -/
  facts : Worker.Protocol.DocFacts

/-- The `Opened` of `bytes` and the worker's `facts` (a page rotation outside 0–3 counts as 0). -/
def Opened.ofFacts (bytes : ByteArray) (facts : Worker.Protocol.DocFacts) : Opened :=
  { bytes, facts,
    pages := (facts.pages.map fun p =>
      ({ box := p.crop, rotate := (Worker.rotationOfNat? p.rotation).getD .r0 } : PageGeom)).toArray }

/-- What follows a successful open (task 13.14a: the reopen after a save goes to its page and
reports there). Data, not a program: the state holding it lives in an `IO.Ref`. -/
structure AfterOpen where
  /-- The page to go to. -/
  page : Nat
  /-- The status line to show. -/
  status : String

/-- An open waiting for the document worker (task 13.14a): the session's document id, what is
opened, the `docFacts` reply, how the open goes on (`keepView`, the layers
state and sidebar to keep) and what runs after it succeeded (`after`: the reopen after a save
goes to its page and reports). -/
structure PendingOpen where
  /-- `State.srcSerial` of this open. -/
  serial : Nat
  /-- The name it is opened under. -/
  path : String
  /-- The grant it was read through (task 17.4b). -/
  grant : Grant
  /-- The bytes read. -/
  bytes : ByteArray
  /-- The `docFacts` reply. -/
  facts : Task Worker.Reply
  /-- The reopen after a save: the user's view stays. -/
  keepView : Bool
  /-- The layers state to keep (`keepView`). -/
  prevOC : Option SafePdf.Core.Doc.OptionalContent.State
  /-- Whether the sidebar was shown. -/
  wasShown : Bool
  /-- When it started (`App.monoMsNow`). -/
  started : Nat
  /-- What follows a successful open. -/
  after : Option AfterOpen

/-- A preview of edited saved marks asked of the document worker (task 13.14b, `updatePreview`):
the document it is for (`State.srcSerial`), the request id in the document's session and the
`preview` reply. -/
structure PendingPreview where
  /-- `State.srcSerial` when it was asked (a reply for another document is dropped). -/
  src : Nat
  /-- The request id (`Worker.ClientApp.Session.cancel` when a newer edit supersedes it). -/
  id : Nat
  /-- The `preview` reply. -/
  task : Task Worker.Reply

/-- The viewer's state, kept in one `IO.Ref`. -/
structure State where
  /-- Path of the open file, if any. -/
  path : Option String := none
  /-- The grant the open file was read through (task 17.4b: an open dialog's answer, the
  command line, or the grant of the file a save wrote); Save reads the disk through it and asks
  to write into it (`Op.askChoice`). -/
  grant : Option Grant := none
  /-- The opened document (`none`: no file, it failed to open or is still opening): the bytes
  read and the document worker's facts (task 13.14a: no parse of this process). -/
  doc : Option Opened := none
  /-- **The parse of this process** (task 13.14a): only in the in-process fallback
  (the development build `viewer-dev`, `Hooks.fallback`, without a worker: made at open by
  `Ops.openDoc`). Since task
  13.14b nothing else parses here: Save, the saved-mark preview and XFDF go through the worker
  (only the smoke test's comparisons parse, `Smoke.localDoc`). -/
  parsed : Option Doc := none
  /-- An open waiting for the document worker (task 13.14a, `checkOpen`). -/
  opening : Option PendingOpen := none
  /-- The outline reply still awaited, with the `gen` it is for and, on a first open, the page
  mode that decides the sidebar (task 13.14a: the outline is asynchronous; `checkOpen` fills the
  panel when it arrives, `applyOutline`). -/
  outlineTask : Option (Nat × Task Worker.Reply × Option (Option Core.Doc.OpenSettings.PageMode)) := none
  /-- An `openPoll` event is scheduled (`ensureOpenPoll`). -/
  openPollQueued : Bool := false
  /-- Task 13.14a: everything runs in this process — no worker session and the fallback is
  allowed (the development build `viewer-dev`, `Hooks.fallback`). Task 13.16: the in-process
  operations themselves, handed over by `startWorker` from the hooks (never named
  here, so the release program does not reach them). -/
  inproc : Option Fallback.Ops := none
  /-- The document the pages are rendered from while saved marks are edited, **in the in-process
  fallback** only (task 9.5g: `doc` with those edits applied in memory, `Save.preview`);
  `none`: `doc` itself. With the worker the preview is `preview` (task 13.14b). -/
  view : Option Doc := none
  /-- **The preview of edited saved marks** (task 13.14b): `bytes ++ update`, the update from
  the document worker's `preview`; the pages are rendered from it by a second worker session
  (`previewWorker`) while text and links keep coming from the document's session. -/
  preview : Option ByteArray := none
  /-- The second worker session that renders `preview` (task 13.14b; started on the first
  preview, its document dropped when the preview ends). -/
  previewWorker : Option Worker.ClientApp.Session := none
  /-- The preview session's document id, bumped with every new preview. -/
  previewSerial : Nat := 0
  /-- The `previewSerial` whose bytes the preview session has. -/
  previewSrc : Option Nat := none
  /-- A preview asked of the document worker and not answered yet (task 13.14b; `checkPreview`
  applies it when it arrives). -/
  previewAsk : Option PendingPreview := none
  /-- Task 13.14b: what the window is waiting for while it keeps running (`awaitUi`: a save's
  worker requests); meanwhile only view events are handled (`busyAllowed`). -/
  busy : Option String := none
  /-- Document generation, bumped on every open (part of the cache key). -/
  gen : Nat := 0
  /-- Current page, 0-based. -/
  page : Nat := 0
  /-- Canvas width in pixels (last `<Configure>`). -/
  canvasW : Nat := 800
  /-- Canvas height in pixels (last `<Configure>`). -/
  canvasH : Nat := 1000
  /-- Zoom choice (task 9.7: the zoom drop-down's value; Automatic Zoom by default, as PDF.js). -/
  zoomSel : Toolbar.ZoomChoice := .auto
  /-- User rotation (added to each page's `/Rotate`). -/
  rot : SafePdf.Core.Doc.Rotation := .r0
  /-- Screen scale: pixels per point (`tk scaling`). -/
  scaling : Rat := 4 / 3
  /-- Rendered pages and tiles (task 12.3b: at most `Budget.ceilings.cacheBytes`; task 16.12:
  tiles share the budget). -/
  cache : View.RenderCache := { budget := Budget.ceilings.cacheBytes }
  /-- Task 13.4d: the keys of the cached pages that are **partial** (the render work allowance
  was spent; the image holds the pixels painted until then). They are shown with the
  stopped-page message and never rendered again for the same key. The newest
  `partialKeysMax` are kept (a lost entry only loses the message). -/
  partialKeys : Array View.Key := #[]
  /-- Substitute programs for non-embedded fonts (task 7.7, `Shell.Fonts`), found at start-up
  and parsed on first use. -/
  subst : SafePdf.Core.Raster.Subst.SubstFonts := {}
  /-- Key of what is on screen (successful or failed render). -/
  shown : Option View.Key := none
  /-- Canvas position of the current page's image, zoom and total rotation it is drawn with
  (the current page's `Slot`, mirrored for anchoring and the smoke tests). -/
  imgX : Nat := View.margin
  /-- See `imgX`. -/
  imgY : Nat := View.margin
  /-- See `imgX`. -/
  shownZoom : Rat := 1
  /-- See `imgX`. -/
  shownRot : SafePdf.Core.Doc.Rotation := .r0
  /-- Scroll to apply after the next image is shown. -/
  pending : Option ScrollTo := none
  /-- Scroll region size (pixels; the whole document in the vertical modes). -/
  regionW : Nat := 1
  /-- See `regionW`. -/
  regionH : Nat := 1
  /-- Text index per page of the open document (`none`: not extracted yet; an error message
  when extraction failed). -/
  texts : Array (Option (Except String Select.PageIndex)) := #[]
  /-- The selection: page, first and last cell (reading order). -/
  sel : Option (Nat × Nat × Nat) := none
  /-- Page point of the mouse press that starts a drag selection. -/
  pressPt : Option Pt := none
  /-- The normalised search query (`Select.normQuery`; empty: no search). -/
  query : Array Char := #[]
  /-- The current search hit: page and index among that page's hits. -/
  hit : Option (Nat × Nat) := none
  /-- The last search's status text (task 13.68) with the render key of the page shown when it
  ended: `showStatus` keeps it while the search is open and that page is current, so a later
  redraw of the page does not replace the search result (`findStatusText`). -/
  findNote : Option (View.Key × String) := none
  /-- Search hits are stippled fills (X11); `false` on Aqua, which has no stipples:
  translucent photo fills (`::safepdf::tint`, task 10.10). The selection is a photo fill on
  both (task 10.18). -/
  stipple : Bool := true
  /-- Smoke-test output directory (`SAFEPDF_VIEWER_SMOKE`). -/
  smokeDir : Option String := none
  /-- Smoke-test variant: `text` runs the selection/search steps (`smokeText`). -/
  smokeMode : String := ""
  /-- Smoke-test step counter. -/
  smokeStep : Nat := 0
  /-- Page labels of the open document as text (task 8.2d). -/
  labels : Array String := #[]
  /-- Outline entries of the open document (outline row `oK` is entry `K`). -/
  outline : Array Links.Entry := #[]
  /-- Whether the sidebar is shown (task 9.r9: with the panel `panel`; the name is from the
  time it only held the outline). -/
  outlineShown : Bool := false
  /-- The sidebar panel shown, or the last one shown while the sidebar is closed (task 9.r9). -/
  panel : Sidebar.Panel := .outline
  /-- The panel buttons last shown (`Sidebar.buttons` keys; `none`: not applied yet). -/
  panelButtons : Option (List String) := none
  /-- Thumbnail layout (task 9.r9, `Sidebar.thumbLayout`) and its height. -/
  thSlots : Array Sidebar.ThumbSlot := #[]
  /-- See `thSlots`. -/
  thHeight : Nat := 0
  /-- Document generation and user rotation the thumbnails are laid out for (`none`: not
  laid out). -/
  thKey : Option (Nat × SafePdf.Core.Doc.Rotation) := none
  /-- Pages with a thumbnail image (photo `::safepdf::thN`), at most `Sidebar.thumbBudget`. -/
  thHave : List Nat := []
  /-- Thumbnail renders running on worker threads (at most `thumbJobs`). -/
  thJobs : Array Job := #[]
  /-- The page whose thumbnail is highlighted as the current one. -/
  thMarked : Option Nat := none
  /-- The keyboard selection in the thumbnails (Up/Down; Return goes there). -/
  thSel : Option Nat := none
  /-- Thumbnails rendered for the open document (smoke tests: lazy rendering). -/
  thRendered : Nat := 0
  /-- When the document was opened (`App.monoNanosNow`) and how long after that the first
  thumbnail was shown (ns; the `thumbperf` measurement). -/
  thOpenNs : Nat := 0
  /-- See `thOpenNs`. -/
  thFirstNs : Option Nat := none
  /-- Links per page (`none`: not read yet). -/
  links : Array (Option (Array Links.Link)) := #[]
  /-- The link under the mouse pointer: its page and index on that page. -/
  hover : Option (Nat × Nat) := none
  /-- The status line text from before the pointer entered a link (restored on leaving). -/
  savedStatus : String := ""
  /-- The last pointer position over the page canvas (window coordinates; `none` after it
  left), to update the cursor when the tool changes (task 10.8). -/
  pointer : Option (Int × Int) := none
  /-- Back/forward history of jumps. -/
  history : Links.History := {}
  /-- Enabled states last applied to the menubar entries and toolbar buttons
  (`Menu.entryStates` order; empty: not applied yet). -/
  menuStates : List Bool := []
  /-- Wheel state of each axis: movement owed and push past the page edge (tasks 9.2, 9.r1). -/
  wheel : View.Wheels := {}
  /-- Rows of the outline tree (task 9.7, `Sidebar.rows`). -/
  olRows : List Sidebar.Row := []
  /-- Which outline rows are open (`Sidebar.toggle`). -/
  olOpen : Array Bool := #[]
  /-- The document's attachments (task 9.r10, `Core.Doc.Attachments.list`; since task 13.14a
  from the worker's `docFacts`). -/
  attList : Array Core.Doc.Attachments.Attachment := #[]
  /-- The file attachment annotations' icons (task 9.r10): page, rectangle, row. -/
  attIcons : List Core.Doc.Attachments.Icon := []
  /-- What decoding each attachment gave, once it was decoded (saved or probed). -/
  attStatus : Array (Option Attach.Probe) := #[]
  /-- The document's optional content (task 9.r11b, `Core.Doc.OptionalContent.read`; since task
  13.14a from the worker's `docFacts`); `none`
  without `/OCProperties` (no Layers panel). -/
  ocCfg : Option Core.Doc.OptionalContent.Config := none
  /-- The visibility state the pages, thumbnails and text are made with (task 9.r11b): the
  document's default (`Config.initial`) at every open, changed by the layers panel; `none`
  without optional content (the renderer then uses the document's default itself). -/
  oc : Option Core.Doc.OptionalContent.State := none
  /-- Rows of the layers panel (`Sidebar.layerRows`; row `K` is `.ol.ly`'s row `K`). -/
  lyRows : List Sidebar.LayerRow := []
  /-- The layers tree (`Sidebar.rows` of `Sidebar.layerEntries lyRows`). -/
  lyTree : List Sidebar.Row := []
  /-- Which layers tree rows are open (`Sidebar.toggle`). -/
  lyOpen : Array Bool := #[]
  /-- Whether the sidebar toggle is shown (`none`: not applied yet). -/
  toggleShown : Option Bool := none
  /-- The user's highlights and notes of the open document (task 9.4). -/
  marks : Marks.Store := {}
  /-- The selected mark (its id). -/
  markSel : Option Nat := none
  /-- Undo/redo history of the marks (task 10.7; `marksChanged` records every edit). -/
  markHist : Marks.History := {}
  /-- The current highlight colour (`::safepdf::hlColor`). -/
  hlColor : Marks.Color := .yellow
  /-- The pages with a photo on the canvas (task 9.3: `::safepdf::pgN`, the visible pages and
  one more on each side) and their render result before the highlights are multiplied in
  (`Marks.composite`), or the render error. -/
  photos : Array (Nat × Except String Clip.Image) := #[]
  /-- Scroll mode (task 9.3, PDF.js "Page Scrolling" / "Vertical Scrolling"); files open in
  vertical scrolling (task 9.r1, as in PDF.js). -/
  scroll : View.ScrollMode := .vertical
  /-- Spread mode (task 9.3, PDF.js "No / Odd / Even Spreads"). -/
  spread : View.SpreadMode := .none
  /-- The view a file without `/PageLayout` opens in (task 9.r8): Vertical Scrolling without
  spreads, or what `SAFEPDF_VIEWER_VIEW` asks for at start-up. -/
  defaultView : View.ScrollMode × View.SpreadMode := (.vertical, .none)
  /-- Spreads run right to left (task 9.r8, `/ViewerPreferences /Direction /R2L`): the first
  page of a spread is on the right. -/
  rtl : Bool := false
  /-- The window is in full screen (task 9.r8, `/PageMode /FullScreen`); Escape leaves. -/
  fullScreen : Bool := false
  /-- The page mode applied on leaving full screen (`/NonFullScreenPageMode`). -/
  afterFullScreen : Core.Doc.OpenSettings.PageMode := .useNone
  /-- The document's `/Title` as display text, when `/DisplayDocTitle` asks for it in the
  window title (task 9.r8). -/
  docTitle : Option String := none
  /-- What the document's viewer preferences hide (task 9.r8): toolbar, menubar, scroll bars
  (`/HideToolbar`, `/HideMenubar`, `/HideWindowUI`); Escape shows them again. -/
  hidden : Bool × Bool × Bool := (false, false, false)
  /-- Notes about open settings that were not honoured (task 9.r8), added to the status line
  until the next open. -/
  openNote : String := ""
  /-- The laid-out pages (one spread in the page scroll mode, all pages in the vertical ones),
  in page order. -/
  slots : Array Slot := #[]
  /-- What `slots` was computed for (`none`: no layout). -/
  layoutKey : Option LayoutKey := none
  /-- A `renderMore` event is scheduled. -/
  renderQueued : Bool := false
  /-- Renders running on worker threads (task 8.8), at most `maxJobs`. -/
  jobs : Array Job := #[]
  /-- Task 12.3: the reservations of the work in flight (`Budget.Pool`, ceiling
  `Budget.ceilings.poolBytes`): every render, thumbnail and text or links request reserves its
  bytes before it is dispatched and releases them where its job leaves its list. -/
  pool : Budget.Pool := Budget.Pool.empty Budget.ceilings.poolBytes
  /-- A page render waits for the pool (`renderMore` runs again from `poll`). -/
  budgetWait : Bool := false
  /-- Most bytes ever reserved at once (the interleave scenario's measurement). -/
  poolPeak : Nat := 0
  /-- Operations that waited for the pool, thumbnails rendered smaller for it, operations
  refused by it, text requests dispatched without a reservation (expected 0), searches stopped
  by their work allowance. -/
  budgetWaits : Nat := 0
  /-- See `budgetWaits`. -/
  budgetDegraded : Nat := 0
  /-- See `budgetWaits`. -/
  budgetRefused : Nat := 0
  /-- See `budgetWaits`. -/
  budgetUnreserved : Nat := 0
  /-- See `budgetWaits`. -/
  searchStops : Nat := 0
  /-- Task 12.3b: the reservations of the live Tk photos (`Budget.Pool`, ceiling
  `Budget.ceilings.photoPoolBytes`): every page photo and thumbnail holds one
  (`Budget.photoBytes`) from its `put` until its `image delete`. -/
  photoPool : Budget.Pool := Budget.Pool.empty Budget.ceilings.photoPoolBytes
  /-- The photo each ticket of `photoPool` belongs to (its Tk image name). -/
  photoTix : Array (String × Budget.Ticket) := #[]
  /-- Most bytes the live photos ever held at once (the interleave scenario's measurement). -/
  photoPeak : Nat := 0
  /-- Page photos evicted to make room for a page in view, and page photos refused for lack of
  room (pages in view: a message in the page frame; neighbours: deferred). -/
  photoEvicted : Nat := 0
  /-- See `photoEvicted`. -/
  photoRefused : Nat := 0
  /-- Neighbouring pages (not in view) whose photo did not fit: not rendered or shown again
  until a photo is released (`missingPages` leaves them out). -/
  photoDeferred : List Nat := []
  /-- A `poll` event is scheduled (`ensurePoll`). -/
  pollQueued : Bool := false
  /-- How long (ms) an event that must show pages now (`showNow`) waits for their renders
  before it shows placeholders and leaves them to the workers; `none`: until they are done
  (smoke mode, so its steps see the pages at once). -/
  syncWaitMs : Option Nat := some 100
  /-- Task 13.14a: how long an open waits for the document worker's facts (and outline) before
  the event returns (`none`: until they are there — smoke mode); then `checkOpen` finishes it. -/
  openWaitMs : Option Nat := some 100
  /-- Render results not shown because the document, zoom or rotation changed while they ran
  (task 8.8; the smoke test checks it). -/
  staleDropped : Nat := 0
  /-- The view top (scroll-region pixel) the viewer itself scrolled to (a jump, a page key):
  while the view stays there the current page is the one it went to, not the one under the
  window centre (vertical modes). -/
  ownTop : Option Nat := none
  /-- The page of the last mouse press (the drag selects on it). -/
  pressPage : Nat := 0
  /-- Pages rendered so far and the time spent rendering them (ns; the `scroll` benchmark). -/
  renders : Nat := 0
  /-- See `renders`. -/
  renderNs : Nat := 0
  /-- Highlight tool, pop-over, colour picker, thickness and "Show all" (task 9.8). -/
  ui : Bubble.Ui := {}
  /-- The bubble on screen: its kind and canvas rectangle (task 9.8). -/
  bubble : Option (Bubble.Kind × Bubble.Rect) := none
  /-- The edit bubble's colour picker on screen (canvas rectangle). -/
  pickerAt : Option Bubble.Rect := none
  /-- The last mouse press hit a bubble or the picker: the drag, release and double click that
  follow it are not text selection. -/
  bubblePress : Bool := false
  /-- The last press in the pop-over was on the thickness slider (drags move it). -/
  popSlide : Bool := false
  /-- The writable grants of the files this session wrote (task 9.5c; grants since task
  17.4b): saving into one of them again asks nothing. -/
  ownGrants : List Grant := []
  /-- The window title last applied (`syncMenus` keeps it in step with `State.title`). -/
  titleShown : String := ""
  /-- The free-text editor on the canvas (task 9.9). -/
  ftEdit : Option FtEdit := none
  /-- The ink mark of the current drawing session (task 9.9): further strokes join it. -/
  inkSession : Option Nat := none
  /-- The stroke being drawn: its page and points (page space). -/
  inkStroke : Option (Nat × Array Pt) := none
  /-- A free text, drawing or note (task 16.4) being dragged: its id, the press point and the
  last point. -/
  moveFrom : Option (Nat × Pt × Pt) := none
  /-- The note editor's mode (task 16.4, `Note.Mode`; `noteModeNow` reads it, closed when
  the `.note` window is gone). -/
  noteMode : Note.Mode := .closed
  /-- The last press was on the icon of the note whose editor is open (task 16.4): that press
  is no click-away for it (`clickAway` clears this). -/
  keepNote : Bool := false
  /-- The pop-over slider row being dragged (task 9.9). -/
  edSlide : Option Nat := none
  /-- The document worker session (task 12.2c); `none`: everything renders in this process. -/
  worker : Option Worker.ClientApp.Session := none
  /-- Why there is no worker session (shown in the status line after every open). -/
  workerNote : String := ""
  /-- Bumped whenever the document the pages are rendered from changes (an open, a preview of
  edited saved marks, Close): the worker's document id. -/
  srcSerial : Nat := 0
  /-- The `srcSerial` whose bytes the worker session has (`Worker.ClientApp.Session.setDoc`). -/
  workerSrc : Option Nat := none
  /-- Renders the worker answered and their total time (ns, request to answer; smoke
  measurements). -/
  workerRenders : Nat := 0
  /-- See `workerRenders`. -/
  workerNs : Nat := 0
  /-- Worker renders cancelled (superseded) before they were answered. -/
  cancelledRenders : Nat := 0
  /-- Text-index requests queued for the document worker (task 12.2d, `pageIndex`). -/
  textJobs : Array SideJob := #[]
  /-- Links requests queued for the document worker (task 12.2d, `linksOf`). -/
  linkJobs : Array SideJob := #[]
  /-- Text indexes and link lists the worker answered (smoke measurements, task 12.2d). -/
  workerTexts : Nat := 0
  /-- See `workerTexts`. -/
  workerLinks : Nat := 0
  /-- Task 16.12: the tiles on the canvas (photos `tilePhoto`, items `tile pN tN_C_R`). -/
  tiles : Array TileShown := #[]
  /-- Tile renders in flight (at most `maxTileJobs`). -/
  tileJobs : Array TileJob := #[]
  /-- The tiles the view keeps (`View.viewTiles` at the last `tileView`), in priority order,
  with whether each is in the visible band. -/
  tileWant : List (TileKey × View.Tile × Bool) := []
  /-- When the current page's missing visible tiles were asked for (`App.monoNanosNow`; the
  status line's "tiles in N ms"); `none` when none is missing. -/
  tileT0 : Option Nat := none
  /-- Tile photos put on the canvas, tile renders finished and their time (ns), tile renders
  cancelled because the view left them (smoke measurements). -/
  tilesPut : Nat := 0
  /-- See `tilesPut`. -/
  tileRenders : Nat := 0
  /-- See `tilesPut`. -/
  tileNs : Nat := 0
  /-- See `tilesPut`. -/
  tilesCancelled : Nat := 0

/-- The limits the viewer parses and renders with. -/
def limits : Limits := Limits.default

/-- Name of the Tk photo image that shows page `p` (task 9.3: one per page on the canvas). -/
def photoOf (p : Nat) : String := s!"::safepdf::pg{p}"

/-- Pages up to this many pixels are prefetched (2²² ≈ 4 Mpx, e.g. Letter at 250 %). -/
def prefetchPixels : Nat := 1 <<< 22

/-- Most renders running at once (task 8.8). The pages that must be shown now may use every
slot; neighbours and the prefetch leave one free for them. A render cannot be interrupted
(the renderer is pure), so renders whose page scrolled away or whose zoom changed keep their
slot until they finish (their result goes to the cache when it is still for the open
document). -/
def maxJobs : Nat := 4

/-- Interval (ms) of the `poll` event while renders are running. -/
def pollMs : Nat := 15

/-! ## Pure helpers -/

/-- Whether everything runs in this process (task 13.14a; the development build without a
worker): the in-process operations were handed over (`State.inproc`). -/
def State.inProcess (s : State) : Bool := s.inproc.isSome

/-- Number of pages of the open document (0 when none). -/
def State.pageCount (s : State) : Nat :=
  match s.doc with
  | some d => d.pages.size
  | none => 0

/-- View parameters of page `p` of `doc` at the layout zoom `z0`. Task 16.12 (Decisions 16.8
(a)): the page is laid out at `z0` itself — no longer lowered to `Budget.Ceilings.pagePixels`
(`View.capZoom`, task 12.3b) — and is **tiled** when its whole image would exceed that cap
(`View.tiled`); only an untiled page can be cropped at `Limits.maxPageSide`. -/
def viewParamsAt (s : State) (doc : Opened) (p : Nat) (z0 : Rat) : Option ViewParams :=
  doc.pages[p]?.map fun page =>
    let r := rotAdd page.rotate s.rot
    let bx := page.box
    let tiled := View.tiled Budget.ceilings.pagePixels z0 r bx
    ⟨z0, r, bx, tiled, !tiled && View.cropped limits.maxPageSide z0 r bx⟩

/-- The pixel size of a page's image in the layout: the renderer's (`Clip.pageSize`, cropped
at `Limits.maxPageSide`) for an untiled page, the whole uncropped image (`View.pageImageSize`,
the space of its tiles) for a tiled one. -/
def ViewParams.size (vp : ViewParams) : Nat × Nat :=
  if vp.tiled then View.pageImageSize vp.zoom vp.rot vp.box
  else SafePdf.Core.Raster.Clip.pageSize limits.maxPageSide vp.zoom vp.rot vp.box

/-- The zoom of a layout, chosen (`Toolbar.ZoomChoice.zoomWith`) for page `basis`: its size,
or twice its width in the facing modes (`View.fitBox`, PDF.js), in the canvas less the gap
between the pages of a spread (task 9.3). In the single-page view this is the zoom of the page
itself, as before. -/
def baseZoom (s : State) (doc : Opened) (basis : Nat) : Rat :=
  match doc.pages[basis]? with
  | some page =>
    let r := rotAdd page.rotate s.rot
    let (pw, ph) := View.boxSize r page.box
    let (fw, fh) := View.fitBox s.spread pw ph
    s.zoomSel.zoomWith (View.fitCanvasW s.spread s.canvasW) s.canvasH s.scaling fw fh
      (decide (pw ≤ ph))
  | none => 1

/-- The rows of the layout (task 9.3): the current spread in the page scroll mode, every
spread in the vertical ones (`View.spreads`). -/
def layoutRowsOf (s : State) (n : Nat) : List (List Nat) :=
  match s.scroll with
  | .page => [View.spreadPages s.spread n (View.spreadOf s.spread s.page)]
  | .vertical => View.spreads s.spread n

/-- Lays out the pages of `doc` (task 9.3): zoom from the current page (`baseZoom`), page
images of `ViewParams.size` pixels (`Clip.pageSize`; a tiled page its whole uncropped image,
task 16.12) placed by `View.layoutRows` (centred vertically in the page scroll mode). Returns
the slots in page order and the scroll region's size. -/
def computeLayout (s : State) (doc : Opened) : Array Slot × Nat × Nat :=
  let n := doc.pages.size
  let rows := layoutRowsOf s n
  let z0 := baseZoom s doc s.page
  let vps : Array (Option ViewParams) := (Array.range n).map fun p =>
    if s.scroll == .vertical || rows.any (·.contains p) then viewParamsAt s doc p z0 else none
  let sizes := vps.map fun o => match o with
    | some vp => vp.size
    | none => (0, 0)
  let (ps, rw, rh) := View.layoutRows sizes rows s.canvasW s.canvasH (s.scroll == .page)
  -- Task 9.r8, `/Direction /R2L`: spreads mirrored, the first page of each on the right (rows
  -- are centred in the region, so mirroring the region keeps them centred).
  let ps := if s.rtl && s.spread != .none then ps.map (View.mirrorPlace rw) else ps
  (ps.filterMap fun pl => (vps[pl.page]?.join).map (⟨pl, ·⟩), rw, rh)

/-- The layout key of the state (task 9.3). -/
def layoutKeyOf (s : State) : LayoutKey :=
  ⟨s.gen, s.scroll, s.spread, s.zoomSel, s.rot, s.canvasW, s.canvasH,
   if s.scroll == .page then View.spreadOf s.spread s.page else 0⟩

/-- The slot of page `p`, when it is laid out. -/
def slotOf (s : State) (p : Nat) : Option Slot :=
  s.slots.find? (·.place.page == p)

/-- The places of the layout. -/
def State.places (s : State) : Array View.Place :=
  s.slots.map (·.place)

/-- Canvas rectangle `(x0, y0, x1, y1)` of a page-space box on the page of slot `sl`. -/
def Slot.rect (sl : Slot) (b : Box) : Rat × Rat × Rat × Rat :=
  let p0 := toScreen sl.vp.zoom sl.vp.rot sl.vp.box ⟨b.llx, b.lly⟩
  let p1 := toScreen sl.vp.zoom sl.vp.rot sl.vp.box ⟨b.urx, b.ury⟩
  let x : Rat := sl.place.x
  let y : Rat := sl.place.y
  (min p0.x p1.x + x, min p0.y p1.y + y, max p0.x p1.x + x, max p0.y p1.y + y)

/-- The page point (of slot `sl`'s page) at canvas point `(cx, cy)` (`Geom.toPage`, C2). -/
def Slot.toPage (sl : Slot) (cx cy : Rat) : Pt :=
  SafePdf.Core.Raster.Geom.toPage sl.vp.zoom sl.vp.rot sl.vp.box
    ⟨cx - (sl.place.x : Rat), cy - (sl.place.y : Rat)⟩

/-- Whether page `p` has a photo (or a render error) on the canvas. -/
def State.hasPhoto (s : State) (p : Nat) : Bool :=
  s.photos.any (·.1 == p)

/-- Whether page `p` is laid out tiled (task 16.12). -/
def State.isTiled (s : State) (p : Nat) : Bool :=
  (slotOf s p).any (·.vp.tiled)

/-- Whether page `p` has tiles on the canvas (task 16.12). -/
def State.hasTiles (s : State) (p : Nat) : Bool :=
  s.tiles.any (·.key.key.page == p)

/-- What the status line adds for the view mode (nothing in the default view, vertical
scrolling without spreads, task 9.r1). -/
def modeNote (s : State) : String :=
  let sc := match s.scroll with
    | .page => "page scrolling"
    | .vertical => ""
  let sp := match s.spread with
    | .none => ""
    | .odd => "odd spreads"
    | .even => "even spreads"
  let sp := if s.rtl && s.spread != .none then s!"{sp}, right to left" else sp
  match sc, sp with
  | "", "" => ""
  | a, "" => s!"; {a}"
  | "", b => s!"; {b}"
  | a, b => s!"; {a}, {b}"

#guard modeNote {} == "" && modeNote { scroll := .page, spread := .odd } ==
  "; page scrolling, odd spreads" && modeNote { spread := .even } == "; even spreads" &&
  modeNote { spread := .odd, rtl := true } == "; odd spreads, right to left" &&
  modeNote { rtl := true } == ""

/-- Last path component of a file name (for the window title). -/
def baseName (path : String) : String :=
  (System.FilePath.mk path).fileName.getD path

/-- Window title: `SafePDF`, or `NAME - page k/n - SafePDF`, with `* ` in front while there
are unsaved marks (task 9.5c); `NAME` is the
file name, or the document's `/Title` when its `/DisplayDocTitle` asks for it (task 9.r8,
`docTitle`). -/
def State.title (s : State) : String :=
  match s.path, s.doc with
  | some p, some _ =>
    let star := if s.marks.dirty then "* " else ""
    s!"{star}{s.docTitle.getD (baseName p)} - {Links.pageText s.labels s.page s.pageCount} - {Menu.appName}"
  | some p, none => s!"{baseName p} - {Menu.appName}"
  | none, _ => Menu.appName

#guard ({} : State).title == "SafePDF"
#guard ({ path := some "/a/b.pdf" } : State).title == "b.pdf - SafePDF"

/-- A fraction in `[0, 1]` as a decimal with six digits (for `xview`/`yview moveto`). -/
def fmtFrac (r : Rat) : String :=
  let r := max 0 (min 1 r)
  let n := (r * 1000000).floor.toNat
  s!"{n / 1000000}.{padLeft 6 '0' (toString (n % 1000000))}"

/-- A canvas coordinate with two decimals (truncated toward −∞), for Tk. -/
def num (r : Rat) : String :=
  let c := (r * 100).floor
  let a := c.natAbs
  s!"{if c < 0 then "-" else ""}{a / 100}.{padLeft 2 '0' (toString (a % 100))}"

#guard num 12 = "12.00" && num (3 / 2) = "1.50" && num (-1 / 4) = "-0.25"
#guard fmtFrac (1 / 4) = "0.250000"

/-- A fraction in `[0, 1]` with twelve digits, for the wheel's `moveto` (task 9.r1): Tk rounds
`moveto` to the nearest pixel, and six digits are off by up to `region / 10⁶` pixels, over
half a pixel in the vertical modes of a document taller than 500 000 pixels (some 450 pages
at Page Width), where a one-pixel trackpad step would round back to where it started and the
wheel would stall. -/
def fmtFracFine (r : Rat) : String :=
  let r := max 0 (min 1 r)
  let n := (r * 1000000000000).floor.toNat
  s!"{n / 1000000000000}.{padLeft 12 '0' (toString (n % 1000000000000))}"

-- Pixel 400 001 of a 900 000-pixel region: six digits land 0.6 px short (Tk rounds that to
-- 400 000), twelve digits within 10⁻⁶ px.
#guard fmtFracFine (1 / 4) = "0.250000000000" && fmtFracFine 1 = "1.000000000000"
#guard fmtFrac ((400001 : Rat) / 900000) = "0.444445" &&
  fmtFracFine ((400001 : Rat) / 900000) = "0.444445555555"
#guard fmtFrac 2 = "1.000000"
#guard fmtFrac (-1) = "0.000000"

/-- Name of a zoom choice for the status line. -/
def modeName (c : Toolbar.ZoomChoice) : String := c.statusName

/-! ## Tcl -/

/-- Evaluates a command built from literal words (every word quoted by `Tcl.quote`;
`Op.tcl`, checked by the reference monitor). -/
def run (words : List String) : App String :=
  App.perform (.tcl words)

/-- Evaluates one of the viewer's constant scripts (`Op.tclScript`). -/
def script (sc : String) : App String :=
  App.perform (.tclScript sc)

/-- Replaces the pixels of the photo image `name` (`Op.photoPut`). -/
def photoPut (name : String) (w h : UInt32) (rgba : ByteArray) : App Unit :=
  App.perform (.photoPut name w h rgba)

/-- **Sets the Tcl variable `var` to the data `value`** (task 17.4b). A data word equal to a
word the monitor refuses (`Effect.Tcl.forbidden`: `open`, `file`, …; e.g. a copied word, a
title) is passed as its character codes to the constant procedure `::safepdf::setCodes`, which
only builds the string (`format %c`); any other value with `set`. The variable is data for the
constant scripts that use it (`wm title . $::safepdf::title`), never evaluated. -/
def setVar (var value : String) : App Unit := do
  if Effect.Tcl.forbidden.contains value then
    discard <| run (["::safepdf::setCodes", var] ++ value.toList.map fun c => toString c.toNat)
  else discard <| run ["set", var, value]

#guard Menu.wordsPass (["::safepdf::setCodes", "::safepdf::title"] ++
  "open".toList.map fun c => toString c.toNat)

/-- Sets the window title (`wm title`, whose words the monitor scans deeply: the title is
passed through `::safepdf::title`, `setVar`). -/
def setTitle (title : String) : App Unit := do
  setVar "::safepdf::title" title
  discard <| script "wm title . $::safepdf::title"

#guard Menu.scriptPasses "wm title . $::safepdf::title"

/-- The platform the keys are bound and labelled for (task 9.r3; set once at start-up from
`tk windowingsystem`, `Menu.Platform`). -/
initialize platformRef : IO.Ref Menu.Platform ← IO.mkRef .other

/-- A constant UI text naming keys the X11 way (`Ctrl+O`) in the platform's form (`⌘O` on
macOS, `Menu.Platform.keyText`). Only for the viewer's own texts, never document data. -/
def keyText (s : String) : App String :=
  return (← App.getRef platformRef).keyText s

/-- The current time as a PDF date (UTC; Tcl's `clock seconds`). -/
def nowDate : App String := do
  return Save.pdfDate ((← run ["clock", "seconds"]).toInt?.getD 0)

/-- Shows `msg` in the status line. -/
def setStatus (msg : String) : App Unit := do
  discard <| run [".status", "configure", "-text", msg]

/-- After a change of `State.marks`: records it in the undo history (task 10.7,
`Marks.History.record`; `merge`: a further step of a slider drag). -/
def marksChanged (st : IO.Ref State) (merge : Bool := false) : App Unit := do
  App.modifyRef st fun s => { s with markHist := s.markHist.record s.marks.marks merge }

/-- The X resource database guard (task 8.7, run first in `setupScript`). Tk fills widget
options not given at creation from the option database, which Tk loads from the display's
`RESOURCE_MANAGER` property (any client of the display can set it) or `~/.Xdefaults`, at
priority `userDefault` (60). Several options are scripts or redirect a window: `-command`,
`-validatecommand` (with `-validate`), `-invalidcommand`, `-postcommand`,
`-tearoffcommand`, `-xscrollcommand`/`-yscrollcommand`, `-takefocus` (a script for keyboard
traversal), `-textvariable`/`-listvariable`, and a toplevel's `-use`, `-screen`,
`-container`. Entries for them at priority `interactive` (80) win over every resource loaded
from the display (Tk ranks by priority before specificity), so a widget created without such
an option gets the harmless default; options the viewer passes explicitly are unaffected.
The main window `.` existed before this ran, so its `-takefocus` is reset explicitly. -/
def resourceGuardScript : String := "
foreach o {command validateCommand invalidCommand postCommand tearOffCommand xScrollCommand
           yScrollCommand takeFocus textVariable listVariable use screen} {
  option add *$o {} interactive
}
option add *validate none interactive
option add *container 0 interactive
. configure -takefocus {}
"

/-- The constant UI setup script (no data in it). It starts with `resourceGuardScript`
(task 8.7). Widgets: the toolbar `.bar` after PDF.js
(task 9.7: groups `.bar.l`, `.bar.m` (centred), `.bar.r`, filled from `Toolbar.layout` by
`buildToolbar` with the procs defined here: canvas icon buttons `::safepdf::iconButton`, the
page field `.bar.pg` + `.bar.of`, the zoom drop-down `.bar.zoom` + menu `.zoommenu`, the
overflow menu `.more`), the outline sidebar `.ol` (a text widget `.ol.t` drawn as a tree),
canvas `.c` with scroll bars `.xs`/`.ys` gridded in frame `.v`, the photo image
`::safepdf::page` on canvas item tag `page`, status line `.status`. Key bindings on the
toplevel's bind tag `.`; canvas resizes are debounced and reported as `emit resize W H`.
Colours and sizes follow PDF.js's light theme (`web/viewer.css`: toolbar `#f9f9fa`, 40 px
high with 32 px round buttons and 16 px icons, separators, field and drop-down borders). -/
def setupScript : String := "
namespace eval ::safepdf { variable resizeId {}; variable query {}; variable outlineOn 0; variable panel outline }
namespace eval ::safepdf::icon {}
" ++ resourceGuardScript ++ "
wm title . SafePDF
wm geometry . 1200x960
wm minsize . 480 240
array set ::safepdf::col {
  bar #f9f9fa line #d7d7db ink #3b3b44 inkOff #b6b6bd hover #e4e4e9 press #d2d2d9
  toggled #dddde3 sep #d0d0d7 field #ffffff fieldLine #8f8f9d focus #0a84ff text #15141a
  body #f0f0f4 panel #ffffff tri #5b5b66 olHover #ededf1 olCur #e0e0e6 dim #5b5b66
}
set ::safepdf::family [font actual TkDefaultFont -family]
font create ::safepdf::fBar -family $::safepdf::family -size -13
font create ::safepdf::fZoom -family $::safepdf::family -size -14 -weight bold
font create ::safepdf::fOl -family $::safepdf::family -size -13
font create ::safepdf::fOlHead -family $::safepdf::family -size -15
font create ::safepdf::fTri -family $::safepdf::family -size -9
# A rounded rectangle (a smoothed polygon with doubled corner points).
proc ::safepdf::rrect {c x0 y0 x1 y1 r args} {
  set a [expr {$x0 + $r}]; set b [expr {$x1 - $r}]; set u [expr {$y0 + $r}]; set v [expr {$y1 - $r}]
  $c create polygon $a $y0 $a $y0 $b $y0 $b $y0 $x1 $y0 $x1 $u $x1 $u $x1 $v $x1 $v $x1 $y1 \\
    $b $y1 $b $y1 $a $y1 $a $y1 $x0 $y1 $x0 $v $x0 $v $x0 $u $x0 $u $x0 $y0 -smooth 1 {*}$args
}
# Translucent highlight fills (task 10.10; Tk Aqua has no stipples): a canvas image item showing
# a photo filled with colour rgb (6 hex digits) at alpha a (2 hex digits), one photo per colour,
# alpha and size, shared by every item of that size (search hits of one word, full lines).
# Task 10.c1: Tk 9 takes `#RRGGBBAA` in `photo put`; Tk 8.6 (Ubuntu's tk-dev) does not (\"can't
# parse color\") and has no `get -withalpha`. There the fill tiles a one-pixel RGBA PNG (built
# here; Tk 8.6 reads PNG alpha and blends partly transparent photos on X11) with `copy -to`,
# and `::safepdf::pixel` reads a pixel back as a one-pixel PNG. Decided once, at start;
# SAFEPDF_TINT_PNG=1 forces the Tk 8.6 paths (the smoke test runs them on Aqua).
set ::safepdf::tintRgba [expr {![catch {
  image create photo ::safepdf::tintProbe -width 1 -height 1
  ::safepdf::tintProbe put {{#3874f25a}}
}]}]
catch {image delete ::safepdf::tintProbe}
set ::safepdf::getAlpha [expr {![catch {
  image create photo ::safepdf::tintProbe -width 1 -height 1
  ::safepdf::tintProbe get 0 0 -withalpha
}]}]
catch {image delete ::safepdf::tintProbe}
if {[info exists ::env(SAFEPDF_TINT_PNG)] && $::env(SAFEPDF_TINT_PNG) eq \"1\"} {
  set ::safepdf::tintRgba 0; set ::safepdf::getAlpha 0
}
# A PNG chunk: length, type, data, CRC-32 of type and data.
proc ::safepdf::pngChunk {type data} {
  set td [encoding convertto iso8859-1 $type]$data
  return [binary format I [string length $data]]$td[binary format I [zlib crc32 $td]]
}
# A one-pixel PNG (8-bit RGBA, colour type 6) of colour rgb (6 hex digits) at alpha a (2 hex
# digits).
proc ::safepdf::rgbaPng {rgb a} {
  scan $rgb$a %2x%2x%2x%2x r g b al
  set px [binary format c5 [list 0 $r $g $b $al]]
  return [binary format H* 89504e470d0a1a0a][::safepdf::pngChunk IHDR [binary format IIc5 1 1 {8 6 0 0 0}]][::safepdf::pngChunk IDAT [zlib compress $px]][::safepdf::pngChunk IEND {}]
}
# Fills photo img (w x h) with colour rgb at alpha a.
proc ::safepdf::tintFill {img rgb a w h} {
  if {$::safepdf::tintRgba} {
    $img put [list [list #$rgb$a]] -to 0 0 $w $h
    return
  }
  set src ::safepdf::tintpx_${rgb}_$a
  if {[catch {image type $src}]} {
    image create photo $src -format png -data [binary encode base64 [::safepdf::rgbaPng $rgb $a]]
  }
  $img copy $src -to 0 0 $w $h -compositingrule set
}
proc ::safepdf::tint {c x0 y0 x1 y1 rgb a tags} {
  set w [expr {$x1 - $x0}]; set h [expr {$y1 - $y0}]
  if {$w < 1 || $h < 1} return
  set img ::safepdf::tint_${rgb}_${a}_${w}_$h
  if {[catch {image type $img}]} {
    image create photo $img -width $w -height $h
    ::safepdf::tintFill $img $rgb $a $w $h
  }
  $c create image $x0 $y0 -anchor nw -image $img -tags $tags
}
# The pixel (x, y) of photo img as `R G B A` (smoke probes): Tk 9's `get -withalpha`; on Tk 8.6
# the pixel written as a one-pixel PNG and decoded (IHDR colour type, inflated IDAT; with one
# pixel every PNG filter leaves the bytes as they are).
proc ::safepdf::pixel {img x y} {
  if {$::safepdf::getAlpha} { return [$img get $x $y -withalpha] }
  set d [$img data -format png -from $x $y [expr {$x + 1}] [expr {$y + 1}]]
  if {[string range $d 1 3] ne \"PNG\"} { set d [binary decode base64 $d] }
  set i 8; set idat {}; set ct 6
  while {$i + 12 <= [string length $d]} {
    binary scan $d @${i}Iua4 n t
    set body [string range $d [expr {$i + 8}] [expr {$i + 7 + $n}]]
    if {$t eq \"IHDR\"} { binary scan $body @9cu ct }
    if {$t eq \"IDAT\"} { append idat $body }
    incr i [expr {12 + $n}]
  }
  binary scan [zlib decompress $idat] @1cu* px
  switch -- $ct {
    0 { return [list [lindex $px 0] [lindex $px 0] [lindex $px 0] 255] }
    4 { return [list [lindex $px 0] [lindex $px 0] [lindex $px 0] [lindex $px 1]] }
    2 { return [concat [lrange $px 0 2] 255] }
    default { return [lrange $px 0 3] }
  }
}
# Deletes the tint photos no canvas item shows any more (after a redraw of the overlays).
proc ::safepdf::tintGc {} {
  foreach img [image names] {
    if {[string match ::safepdf::tint_* $img] && ![image inuse $img]} { image delete $img }
  }
}
# Icons (16 px, centred on a 32 px button; PDF.js's icons re-drawn, not copied). Items tagged
# inkf are coloured through -fill, inko through -outline.
proc ::safepdf::icon::sidebar {c} {
  ::safepdf::rrect $c 8 9 24 23 2 -fill {} -outline black -width 1.5 -tags inko
  $c create line 13 9 13 23 -width 1.5 -tags inkf
}
proc ::safepdf::icon::up {c} {
  $c create line 10 19 16 13 22 19 -width 1.8 -capstyle round -joinstyle round -tags inkf
}
proc ::safepdf::icon::down {c} {
  $c create line 10 13 16 19 22 13 -width 1.8 -capstyle round -joinstyle round -tags inkf
}
proc ::safepdf::icon::minus {c} { $c create line 10 16 22 16 -width 1.8 -capstyle round -tags inkf }
proc ::safepdf::icon::plus {c} {
  $c create line 10 16 22 16 -width 1.8 -capstyle round -tags inkf
  $c create line 16 10 16 22 -width 1.8 -capstyle round -tags inkf
}
proc ::safepdf::icon::select {c} {
  $c create line 12.5 8.5 14.5 8.5 16 10 17.5 8.5 19.5 8.5 -width 1.5 -capstyle round -joinstyle round -tags inkf
  $c create line 12.5 23.5 14.5 23.5 16 22 17.5 23.5 19.5 23.5 -width 1.5 -capstyle round -joinstyle round -tags inkf
  $c create line 16 10 16 22 -width 1.5 -tags inkf
  $c create line 13.5 16 18.5 16 -width 1.2 -capstyle round -tags inkf
}
proc ::safepdf::icon::highlight {c} {
  $c create polygon 19 8 24 13 15 22 10 17 -fill {} -outline black -width 1.5 -joinstyle round -tags inko
  $c create polygon 10 17 15 22 12 24 8 24 8 20 -fill black -outline {} -tags inkf
}
proc ::safepdf::icon::comment {c} {
  ::safepdf::rrect $c 8 8 24 20 3 -fill {} -outline black -width 1.5 -tags inko
  $c create line 12 20 12 25 17 20 -width 1.5 -joinstyle round -tags inkf
  $c create line 12 12 20 12 -width 1.2 -tags inkf
  $c create line 12 15.5 18 15.5 -width 1.2 -tags inkf
}
proc ::safepdf::icon::text {c} {
  $c create line 9 10 23 10 -width 2 -capstyle round -tags inkf
  $c create line 16 10 16 23 -width 2 -capstyle round -tags inkf
}
proc ::safepdf::icon::draw {c} {
  $c create polygon 20 8 24 12 13 23 9 23 9 19 -fill {} -outline black -width 1.5 -joinstyle round -tags inko
  $c create line 18 10 22 14 -width 1.5 -tags inkf
}
proc ::safepdf::icon::image {c} {
  ::safepdf::rrect $c 8 9 24 23 2 -fill {} -outline black -width 1.5 -tags inko
  $c create line 9 21 14 15 18 19 20 17 23 20 -width 1.5 -joinstyle round -tags inkf
  $c create oval 18 11.5 21 14.5 -fill black -outline {} -tags inkf
}
proc ::safepdf::icon::print {c} {
  $c create rectangle 11 8 21 13 -outline black -width 1.5 -tags inko
  ::safepdf::rrect $c 8 13 24 21 2 -fill {} -outline black -width 1.5 -tags inko
  $c create rectangle 11 18 21 24 -fill $::safepdf::col(bar) -outline black -width 1.5 -tags {inko paper}
}
proc ::safepdf::icon::save {c} {
  $c create line 16 8 16 19 -width 1.6 -capstyle round -tags inkf
  $c create line 11.5 14.5 16 19 20.5 14.5 -width 1.6 -capstyle round -joinstyle round -tags inkf
  $c create line 9 19 9 24 23 24 23 19 -width 1.6 -joinstyle round -tags inkf
}
# Sidebar view buttons (9.r9): thumbnails, outline, attachments, layers.
proc ::safepdf::icon::thumbs {c} {
  ::safepdf::rrect $c 11 7 21 14.5 1.5 -fill {} -outline black -width 1.5 -tags inko
  ::safepdf::rrect $c 11 17.5 21 25 1.5 -fill {} -outline black -width 1.5 -tags inko
}
proc ::safepdf::icon::outline {c} {
  foreach {x y} {8 10 11 16 11 22} {
    $c create oval $x [expr {$y - 1.2}] [expr {$x + 2.4}] [expr {$y + 1.2}] -fill black -outline {} -tags inkf
    $c create line [expr {$x + 5}] $y 24 $y -width 1.5 -capstyle round -tags inkf
  }
}
proc ::safepdf::icon::attach {c} {
  $c create line 20 12 13.5 18.5 13.5 21 15.5 22.5 17.5 21.5 23 16 23.5 12 21 9 18 9 \\
    10.5 16.5 10 21 -smooth 1 -width 1.5 -capstyle round -tags inkf
}
proc ::safepdf::icon::layers {c} {
  $c create polygon 16 8 24 12 16 16 8 12 -fill {} -outline black -width 1.5 -joinstyle round -tags inko
  $c create line 8 16 16 20 24 16 -width 1.5 -joinstyle round -capstyle round -tags inkf
  $c create line 8 20 16 24 24 20 -width 1.5 -joinstyle round -capstyle round -tags inkf
}
proc ::safepdf::icon::more {c} {
  $c create line 10 11 15 16 10 21 -width 1.6 -capstyle round -joinstyle round -tags inkf
  $c create line 17 11 22 16 17 21 -width 1.6 -capstyle round -joinstyle round -tags inkf
}
# Toolbar buttons: a 32 px canvas with a round background (hover, pressed, toggled as in
# PDF.js) and an icon; disabled buttons draw the icon dimmed and ignore clicks. State in
# ::safepdf::btn(KEY,PATH). The optional bg names the colour behind the button (col(bg)).
set ::safepdf::tipId {}
proc ::safepdf::iconButton {w icon tip cmd {bg bar}} {
  canvas $w -width 32 -height 32 -background $::safepdf::col($bg) -highlightthickness 0 \\
    -borderwidth 0 -takefocus 0
  $w create oval 1 1 31 31 -fill $::safepdf::col($bg) -outline {} -tags bg
  ::safepdf::icon::$icon $w
  foreach {k v} [list st normal tog 0 in 0 down 0 cmd $cmd tip $tip bg $bg] { set ::safepdf::btn($k,$w) $v }
  bind $w <Enter> {::safepdf::btnEnter %W}
  bind $w <Leave> {::safepdf::btnLeave %W}
  bind $w <ButtonPress-1> {set ::safepdf::btn(down,%W) 1; ::safepdf::btnPaint %W}
  bind $w <ButtonRelease-1> {::safepdf::btnRelease %W %x %y}
  ::safepdf::btnPaint $w
}
proc ::safepdf::btnPaint {w} {
  upvar #0 ::safepdf::btn b ::safepdf::col c
  set on [expr {$b(st,$w) eq {normal}}]
  if {$on && $b(down,$w) && $b(in,$w)} { set bg $c(press) } elseif {$on && $b(in,$w)} {
    set bg $c(hover) } elseif {$b(tog,$w)} { set bg $c(toggled) } else { set bg $c($b(bg,$w)) }
  $w itemconfigure bg -fill $bg
  $w itemconfigure paper -fill $bg
  set ink [expr {$on ? $c(ink) : $c(inkOff)}]
  $w itemconfigure inkf -fill $ink
  $w itemconfigure inko -outline $ink
}
proc ::safepdf::btnEnter {w} {
  set ::safepdf::btn(in,$w) 1
  ::safepdf::btnPaint $w
  after cancel $::safepdf::tipId
  set ::safepdf::tipId [after 600 [list ::safepdf::tipShow $w]]
}
proc ::safepdf::btnLeave {w} {
  set ::safepdf::btn(in,$w) 0
  ::safepdf::btnPaint $w
  after cancel $::safepdf::tipId
  destroy .tip
}
proc ::safepdf::btnRelease {w x y} {
  set was $::safepdf::btn(down,$w)
  set ::safepdf::btn(down,$w) 0
  ::safepdf::btnPaint $w
  if {$was && $x >= 0 && $y >= 0 && $x < [winfo width $w] && $y < [winfo height $w]} {
    ::safepdf::btnInvoke $w
  }
}
proc ::safepdf::btnInvoke {w} {
  if {$::safepdf::btn(st,$w) eq {normal}} { uplevel #0 $::safepdf::btn(cmd,$w) }
}
proc ::safepdf::btnState {w {s {}}} {
  if {$s ne {}} { set ::safepdf::btn(st,$w) $s; ::safepdf::btnPaint $w }
  return $::safepdf::btn(st,$w)
}
proc ::safepdf::btnToggled {w on} { set ::safepdf::btn(tog,$w) $on; ::safepdf::btnPaint $w }
proc ::safepdf::tipShow {w} {
  if {![winfo exists $w] || !$::safepdf::btn(in,$w)} return
  destroy .tip
  toplevel .tip -background $::safepdf::col(fieldLine) -borderwidth 0
  wm overrideredirect .tip 1
  label .tip.l -text $::safepdf::btn(tip,$w) -font ::safepdf::fBar -background white \\
    -foreground $::safepdf::col(text) -padx 6 -pady 3
  pack .tip.l -padx 1 -pady 1
  wm geometry .tip +[winfo rootx $w]+[expr {[winfo rooty $w] + [winfo height $w] + 6}]
}
proc ::safepdf::vsep {w} {
  frame $w -width 1 -height 20 -background $::safepdf::col(sep)
}
# Packs toolbar widget w into group frame g (w is a child of .bar, so raise it above g).
proc ::safepdf::barPack {w g args} {
  pack $w -in $g -side left {*}$args
  raise $w
}
frame .bar -background $::safepdf::col(bar) -height 40
pack propagate .bar 0
foreach g {.bar.l .bar.m .bar.r} { frame $g -background $::safepdf::col(bar) }
pack .bar.l -side left -padx 4
pack .bar.r -side right -padx 4
place .bar.m -relx 0.5 -rely 0.5 -anchor center
frame .barline -height 1 -background $::safepdf::col(line)
# Page field (PDF.js #pageNumber + #numPages): Enter jumps, Escape or leaving reverts.
proc ::safepdf::pageField {} {
  upvar #0 ::safepdf::col c
  canvas .bar.pg -width 56 -height 28 -background $c(bar) -highlightthickness 0 -borderwidth 0
  ::safepdf::rrect .bar.pg 1 1 55 27 4 -fill $c(field) -outline $c(fieldLine) -tags frame
  entry .bar.pg.e -textvariable ::safepdf::pageText -width 4 -justify right -borderwidth 0 \\
    -relief flat -highlightthickness 0 -background $c(field) -foreground $c(text) \\
    -disabledbackground $c(field) -font ::safepdf::fBar -insertwidth 1
  .bar.pg create window 49 14 -anchor e -window .bar.pg.e -width 42 -height 20
  label .bar.of -text {} -background $c(bar) -foreground $c(text) -font ::safepdf::fBar
  ::safepdf::barPack .bar.pg .bar.l -padx {6 0}
  ::safepdf::barPack .bar.of .bar.l -padx {6 4}
  bindtags .bar.pg.e [list .bar.pg.e Entry all]
  bind .bar.pg.e <Return> {::safepdf::emit pageEntry $::safepdf::pageText; break}
  bind .bar.pg.e <KP_Enter> {::safepdf::emit pageEntry $::safepdf::pageText; break}
  bind .bar.pg.e <Escape> {focus .c; ::safepdf::emit pageRevert; break}
  bind .bar.pg.e <FocusIn> {.bar.pg itemconfigure frame -outline $::safepdf::col(focus); %W selection range 0 end}
  bind .bar.pg.e <FocusOut> {.bar.pg itemconfigure frame -outline $::safepdf::col(fieldLine); ::safepdf::emit pageRevert}
  bind .bar.pg.e <Control-q> {::safepdf::emit quit}
}
proc ::safepdf::setPage {text of on} {
  set ::safepdf::pageText $text
  .bar.of configure -text $of
  .bar.pg.e configure -state [expr {$on ? {normal} : {disabled}}]
}
# Zoom drop-down (PDF.js #scaleSelect): a rounded button showing the current choice; the
# menu .zoommenu holds the choices (radio entries on ::safepdf::zoomSel).
set ::safepdf::zoomSel auto
set ::safepdf::zoomOn 0
proc ::safepdf::zoomBox {} {
  upvar #0 ::safepdf::col c
  canvas .bar.zoom -width 192 -height 32 -background $c(bar) -highlightthickness 0 \\
    -borderwidth 0 -takefocus 0
  ::safepdf::rrect .bar.zoom 1 1 191 31 15 -fill $c(field) -outline $c(fieldLine) -tags frame
  .bar.zoom create text 16 16 -anchor w -text {} -font ::safepdf::fZoom -fill $c(text) -tags label
  .bar.zoom create line 164 13.5 169 18.5 174 13.5 -width 1.6 -fill $c(ink) -capstyle round \\
    -joinstyle round -tags chev
  ::safepdf::barPack .bar.zoom .bar.m -padx {8 0}
  bind .bar.zoom <Enter> {if {$::safepdf::zoomOn} {.bar.zoom itemconfigure frame -fill $::safepdf::col(hover)}}
  bind .bar.zoom <Leave> {.bar.zoom itemconfigure frame -fill $::safepdf::col(field)}
  bind .bar.zoom <ButtonPress-1> ::safepdf::postZoom
  menu .zoommenu -tearoff 0 -background white -activebackground $c(hover) \\
    -activeforeground $c(text) -foreground $c(text) -font ::safepdf::fBar -relief solid \\
    -borderwidth 1 -activeborderwidth 0 -selectcolor $c(ink)
}
proc ::safepdf::postZoom {} {
  if {!$::safepdf::zoomOn} return
  tk_popup .zoommenu [winfo rootx .bar.zoom] [expr {[winfo rooty .bar.zoom] + [winfo height .bar.zoom] + 2}]
}
proc ::safepdf::zoomShow {label sel on} {
  set ::safepdf::zoomOn $on
  set ::safepdf::zoomSel $sel
  .bar.zoom itemconfigure label -text $label \\
    -fill [expr {$on ? $::safepdf::col(text) : $::safepdf::col(inkOff)}]
  .bar.zoom itemconfigure chev -fill [expr {$on ? $::safepdf::col(ink) : $::safepdf::col(inkOff)}]
}
# View-mode drop-down (9.r4) next to the page count: a small rounded button with the icon of
# the current mode (::safepdf::icon::view-KEY) and a chevron; the menu .viewmenu holds the four
# modes (radio entries on ::safepdf::viewSel, set by Lean from the scroll and spread modes).
proc ::safepdf::icon::view-single {c} {
  $c create rectangle 11 8 21 24 -outline black -width 1.5 -tags inko
}
proc ::safepdf::icon::view-vertical {c} {
  $c create rectangle 11 6 21 14 -outline black -width 1.5 -tags inko
  $c create rectangle 11 18 21 26 -outline black -width 1.5 -tags inko
}
proc ::safepdf::icon::view-two {c} {
  $c create rectangle 7 9 15 23 -outline black -width 1.5 -tags inko
  $c create rectangle 17 9 25 23 -outline black -width 1.5 -tags inko
}
proc ::safepdf::icon::view-two-scroll {c} {
  $c create rectangle 8 6 15 14 -outline black -width 1.5 -tags inko
  $c create rectangle 17 6 24 14 -outline black -width 1.5 -tags inko
  $c create rectangle 8 18 15 26 -outline black -width 1.5 -tags inko
  $c create rectangle 17 18 24 26 -outline black -width 1.5 -tags inko
}
set ::safepdf::viewSel vertical
set ::safepdf::viewOn 0
set ::safepdf::viewShown {}
proc ::safepdf::viewBox {} {
  upvar #0 ::safepdf::col c
  canvas .bar.vmode -width 56 -height 32 -background $c(bar) -highlightthickness 0 \
    -borderwidth 0 -takefocus 0
  ::safepdf::rrect .bar.vmode 1 1 55 31 15 -fill $c(field) -outline $c(fieldLine) -tags frame
  .bar.vmode create line 36 13.5 40.5 18 45 13.5 -width 1.6 -fill $c(ink) -capstyle round \
    -joinstyle round -tags chev
  ::safepdf::barPack .bar.vmode .bar.l -padx {2 0}
  foreach {k v} {in 0 tip {}} { set ::safepdf::btn($k,.bar.vmode) $v }
  bind .bar.vmode <Enter> {
    if {$::safepdf::viewOn} {.bar.vmode itemconfigure frame -fill $::safepdf::col(hover)}
    set ::safepdf::btn(in,.bar.vmode) 1
    after cancel $::safepdf::tipId
    set ::safepdf::tipId [after 600 [list ::safepdf::tipShow .bar.vmode]]
  }
  bind .bar.vmode <Leave> {
    .bar.vmode itemconfigure frame -fill $::safepdf::col(field)
    set ::safepdf::btn(in,.bar.vmode) 0
    after cancel $::safepdf::tipId
    destroy .tip
  }
  bind .bar.vmode <ButtonPress-1> ::safepdf::postView
  menu .viewmenu -tearoff 0 -background white -activebackground $c(hover) \
    -activeforeground $c(text) -foreground $c(text) -font ::safepdf::fBar -relief solid \
    -borderwidth 1 -activeborderwidth 0 -selectcolor $c(ink)
}
proc ::safepdf::postView {} {
  if {!$::safepdf::viewOn} return
  after cancel $::safepdf::tipId
  destroy .tip
  tk_popup .viewmenu [winfo rootx .bar.vmode] [expr {[winfo rooty .bar.vmode] + [winfo height .bar.vmode] + 2}]
}
# Shows mode KEY (tooltip TIP) on the button, enabled or not; the icon is redrawn on change.
proc ::safepdf::viewShow {key tip on} {
  set ::safepdf::viewOn $on
  set ::safepdf::viewSel $key
  set ::safepdf::btn(tip,.bar.vmode) $tip
  set w .bar.vmode
  if {$::safepdf::viewShown ne $key} {
    set ::safepdf::viewShown $key
    $w delete vicon
    ::safepdf::icon::view-$key $w
    $w addtag vicon withtag inkf
    $w addtag vicon withtag inko
    $w dtag inkf inkf
    $w dtag inko inko
    $w move vicon 3 0
  }
  set ink [expr {$on ? $::safepdf::col(ink) : $::safepdf::col(inkOff)}]
  foreach i [$w find withtag vicon] {
    if {[$w type $i] eq {line}} { $w itemconfigure $i -fill $ink } else { $w itemconfigure $i -outline $ink }
  }
  $w itemconfigure chev -fill $ink
}
# Overflow menu (PDF.js's secondary toolbar), posted under the right edge of the » button.
menu .more -tearoff 0 -background white -activebackground $::safepdf::col(hover) \\
  -activeforeground $::safepdf::col(text) -foreground $::safepdf::col(text) \\
  -font ::safepdf::fBar -relief solid -borderwidth 1 -activeborderwidth 0
proc ::safepdf::postMore {} {
  set x [expr {[winfo rootx .bar.more] + [winfo width .bar.more] - [winfo reqwidth .more]}]
  tk_popup .more $x [expr {[winfo rooty .bar.more] + [winfo height .bar.more] + 2}]
}
# The sidebar toggle is shown with a document (9.r9: thumbnails need no outline).
proc ::safepdf::showToggle {on} {
  if {$on} {
    if {![winfo ismapped .bar.sidebar]} {
      pack .bar.sidebar .bar.s0 -in .bar.l -side left -padx 2 -before .bar.prev
      raise .bar.sidebar; raise .bar.s0
    }
  } else { pack forget .bar.sidebar .bar.s0 }
}
# Outline sidebar (8.2d, restyled after PDF.js in 9.7): a panel titled Document outline with
# a text widget drawn as a tree; row K has tag oK (title), tK (disclosure triangle), the
# margin tag dN/lN of its depth and uA for every ancestor A (a closed ancestor elides it).
ttk::panedwindow .pw -orient horizontal
frame .ol -background $::safepdf::col(body) -padx 6 -pady 6
frame .ol.p -background $::safepdf::col(panel) -highlightthickness 1 \\
  -highlightbackground $::safepdf::col(line) -highlightcolor $::safepdf::col(line)
label .ol.h -text {Document outline} -font ::safepdf::fOlHead -background $::safepdf::col(panel) \\
  -foreground $::safepdf::col(text) -anchor w -padx 10 -pady 8
text .ol.t -wrap word -width 30 -height 10 -borderwidth 0 -highlightthickness 0 \\
  -background $::safepdf::col(panel) -foreground $::safepdf::col(text) -font ::safepdf::fOl \\
  -cursor arrow -padx 4 -pady 2 -spacing1 4 -spacing3 4 -state disabled -takefocus 0 \\
  -insertwidth 0 -yscrollcommand ::safepdf::olScroll -selectbackground $::safepdf::col(panel) \\
  -inactiveselectbackground {} -exportselection 0
ttk::scrollbar .ol.s -orient vertical -command {.ol.t yview}
pack .ol.p -in .ol -fill both -expand 1
grid .ol.h -in .ol.p -row 0 -column 0 -columnspan 2 -sticky ew
grid .ol.t -in .ol.p -row 1 -column 0 -sticky nsew -padx {4 0} -pady {0 6}
grid .ol.s -in .ol.p -row 1 -column 1 -sticky ns
grid rowconfigure .ol.p 1 -weight 1
grid columnconfigure .ol.p 0 -weight 1
raise .ol.h; raise .ol.t; raise .ol.s
.ol.t tag configure tri -foreground $::safepdf::col(tri) -font ::safepdf::fTri -offset 1
# The sidebar scroll bar shows only when the tree does not fit (PDF.js has overlay bars).
proc ::safepdf::olScroll {a b} {
  .ol.s set $a $b
  if {$::safepdf::panel ne {outline}} return
  if {$a <= 0.0 && $b >= 1.0} { grid remove .ol.s } else { grid .ol.s }
}
# Sidebar panels (9.r9, after PDF.js's sidebar views): a row of view buttons .ol.sw above
# the panel (made by buildToolbar from Sidebar.panels, shown per content); each panel grids
# its widgets into row 1 of .ol.p (::safepdf::panelWidgets(KEY)), ::safepdf::showPanel KEY
# TITLE shows one and runs ::safepdf::panelShown::KEY when it exists (scroll bar state).
frame .ol.sw -background $::safepdf::col(body)
pack .ol.sw -in .ol -side top -fill x -pady {0 6} -before .ol.p
namespace eval ::safepdf::panelShown {}
set ::safepdf::panelWidgets(outline) {.ol.t .ol.s}
proc ::safepdf::panelShown::outline {} { ::safepdf::olScroll {*}[.ol.t yview] }
proc ::safepdf::showPanel {key title} {
  foreach k [array names ::safepdf::panelWidgets] {
    if {$k ne $key} { foreach w $::safepdf::panelWidgets($k) { grid remove $w } }
  }
  set ::safepdf::panel $key
  .ol.h configure -text $title
  foreach w $::safepdf::panelWidgets($key) { grid $w }
  if {[info procs ::safepdf::panelShown::$key] ne {}} { ::safepdf::panelShown::$key }
}
# Thumbnails (9.r9): a canvas whose scroll region is centred on x = 0 (thRegion), one image
# per page (tags thi thiN, photo ::safepdf::thN) on a white frame (thf thfN) with its page
# label (thl); the current page has a rounded background (thsel), the keyboard selection a
# focus ring (thfocus). Every change of the view is reported once per idle moment (thView).
canvas .ol.th -width 200 -height 10 -background $::safepdf::col(panel) -highlightthickness 0 \\
  -borderwidth 0 -takefocus 1 -yscrollincrement 20 -confine 1 -yscrollcommand ::safepdf::thScroll
ttk::scrollbar .ol.ts -orient vertical -command {.ol.th yview}
grid .ol.th -in .ol.p -row 1 -column 0 -sticky nsew -padx {4 0} -pady {0 6}
grid .ol.ts -in .ol.p -row 1 -column 1 -sticky ns
raise .ol.th; raise .ol.ts
grid remove .ol.th .ol.ts
set ::safepdf::panelWidgets(thumbnails) {.ol.th .ol.ts}
set ::safepdf::thH 1
set ::safepdf::thPending 0
proc ::safepdf::thRegion {} {
  set w [winfo width .ol.th]
  if {$w < 2} { set w [winfo reqwidth .ol.th] }
  set x0 [expr {-($w / 2)}]
  .ol.th configure -scrollregion [list $x0 0 [expr {$x0 + $w}] $::safepdf::thH]
}
proc ::safepdf::thScroll {a b} {
  .ol.ts set $a $b
  if {$::safepdf::panel eq {thumbnails}} {
    if {$a <= 0.0 && $b >= 1.0} { grid remove .ol.ts } else { grid .ol.ts }
  }
  if {!$::safepdf::thPending} {
    set ::safepdf::thPending 1
    after idle {set ::safepdf::thPending 0; ::safepdf::emit thView}
  }
}
proc ::safepdf::panelShown::thumbnails {} {
  ::safepdf::thRegion
  ::safepdf::thScroll {*}[.ol.th yview]
}
bind .ol.th <Configure> {::safepdf::thRegion}
# Attachments panel (9.r10): the embedded files as a list .ol.at in row 1 of .ol.p (item aN =
# attachment N: name and size; description and details as a tooltip, ::safepdf::attTip(aN),
# refreshed by `attProbe N` before it shows). Double-click, Return and the context menu's
# Save attachment as... save the decoded bytes to a chosen path; nothing here ever starts or
# runs an attachment.
ttk::style configure Att.Treeview -font ::safepdf::fOl -background $::safepdf::col(panel) -fieldbackground $::safepdf::col(panel) -foreground $::safepdf::col(text) -borderwidth 0 -rowheight [expr {[font metrics ::safepdf::fOl -linespace] + 10}]
ttk::treeview .ol.at -style Att.Treeview -columns size -show tree -selectmode browse -height 10 -yscrollcommand ::safepdf::attScroll
.ol.at column #0 -stretch 1 -width 150 -minwidth 60
.ol.at column size -stretch 0 -width 70 -anchor e
ttk::scrollbar .ol.as -orient vertical -command {.ol.at yview}
grid .ol.at -in .ol.p -row 1 -column 0 -sticky nsew -padx {4 0} -pady {0 6}
grid .ol.as -in .ol.p -row 1 -column 1 -sticky ns
raise .ol.at; raise .ol.as
grid remove .ol.at .ol.as
set ::safepdf::panelWidgets(attachments) {.ol.at .ol.as}
proc ::safepdf::attScroll {a b} {
  .ol.as set $a $b
  if {$::safepdf::panel ne {attachments}} return
  if {$a <= 0.0 && $b >= 1.0} { grid remove .ol.as } else { grid .ol.as }
}
proc ::safepdf::panelShown::attachments {} { ::safepdf::attScroll {*}[.ol.at yview] }
menu .attmenu -tearoff 0
.attmenu add command -label {Save attachment as…} -command ::safepdf::attSaveSel
proc ::safepdf::attSaveSel {} {
  set i [lindex [.ol.at selection] 0]
  if {$i ne {}} { ::safepdf::emit attSave [string range $i 1 end] }
}
proc ::safepdf::attMenu {x y rx ry} {
  set i [.ol.at identify item $x $y]
  if {$i eq {}} return
  .ol.at selection set $i
  .ol.at focus $i
  tk_popup .attmenu $rx $ry
}
set ::safepdf::attHoverItem {}
proc ::safepdf::attHover {x y} {
  set i [.ol.at identify item $x $y]
  if {$i eq $::safepdf::attHoverItem} return
  set ::safepdf::attHoverItem $i
  after cancel $::safepdf::tipId
  destroy .tip
  if {$i ne {}} { set ::safepdf::tipId [after 600 [list ::safepdf::attTipShow $i]] }
}
proc ::safepdf::attTipShow {i} {
  if {![.ol.at exists $i]} return
  ::safepdf::emit attProbe [string range $i 1 end]
  set b [.ol.at bbox $i]
  if {$b eq {} || ![info exists ::safepdf::attTip($i)] || $::safepdf::attTip($i) eq {}} return
  destroy .tip
  toplevel .tip -background $::safepdf::col(fieldLine) -borderwidth 0
  wm overrideredirect .tip 1
  label .tip.l -text $::safepdf::attTip($i) -font ::safepdf::fBar -background white -foreground $::safepdf::col(text) -padx 6 -pady 3 -justify left -wraplength 360
  pack .tip.l -padx 1 -pady 1
  wm geometry .tip +[expr {[winfo rootx .ol.at] + [lindex $b 0] + 16}]+[expr {[winfo rooty .ol.at] + [lindex $b 1] + [lindex $b 3] + 4}]
}
proc ::safepdf::attTipHide {} {
  set ::safepdf::attHoverItem {}
  after cancel $::safepdf::tipId
  destroy .tip
}
proc ::safepdf::attClear {} {
  ::safepdf::attTipHide
  .ol.at delete [.ol.at children {}]
  array unset ::safepdf::attTip
}
bind .ol.at <Double-Button-1> {if {[.ol.at identify item %x %y] ne {}} ::safepdf::attSaveSel}
bind .ol.at <Return> ::safepdf::attSaveSel
bind .ol.at <<TreeviewSelect>> {set ::safepdf::attSel [lindex [.ol.at selection] 0]; if {$::safepdf::attSel ne {}} {::safepdf::emit attSelect [string range $::safepdf::attSel 1 end]}}
bind .ol.at <Button-3> {::safepdf::attMenu %x %y %X %Y}
if {[tk windowingsystem] eq {aqua}} {
  # The secondary click on a Mac: Button-2 or Button-3 (depending on the Tk version) and
  # Control-click.
  bind .ol.at <Button-2> {::safepdf::attMenu %x %y %X %Y}
  bind .ol.at <Control-Button-1> {::safepdf::attMenu %x %y %X %Y; break}
}
bind .ol.at <Motion> {::safepdf::attHover %x %y}
bind .ol.at <Leave> ::safepdf::attTipHide
# The save dialog of an attachment (no -filetypes: any type; on aqua the Format pop-up
# would overflow, 9.r6); ::safepdf::autoPath answers it in smoke mode.
proc ::safepdf::askAttachSave {dir name args} {
  set ::safepdf::lastDialog [list $dir $name {*}$args]
  if {$::safepdf::autoPath ne {}} { return $::safepdf::autoPath }
  return [tk_getSaveFile -parent . -title {Save attachment as} -initialdir $dir -initialfile $name {*}$args]
}
# Layers panel (9.r11b, after PDF.js's layer viewer): a text widget .ol.ly drawn as a tree as
# the outline is. Row K is a heading (tag hK: an /Order label) or a group with a
# ttk::checkbutton .ol.ly.cK on ::safepdf::ly(K), disabled when the group is locked; tK is its
# disclosure triangle, dN/lN the margin of its depth, uA every ancestor A (a closed ancestor
# elides the row, its checkbox included). A checkbox emits `layer K`; the Lean side then sets
# every ::safepdf::ly from the new state (radio buttons, locked groups).
ttk::style configure Ly.TCheckbutton -font ::safepdf::fOl -background $::safepdf::col(panel) -foreground $::safepdf::col(text)
ttk::style map Ly.TCheckbutton -background [list disabled $::safepdf::col(panel) active $::safepdf::col(panel)]
font create ::safepdf::fLyHead -family $::safepdf::family -size -13 -weight bold
font create ::safepdf::fLyItal -family $::safepdf::family -size -13 -slant italic
text .ol.ly -wrap word -width 30 -height 10 -borderwidth 0 -highlightthickness 0 -background $::safepdf::col(panel) -foreground $::safepdf::col(text) -font ::safepdf::fOl -cursor arrow -padx 4 -pady 2 -spacing1 2 -spacing3 2 -state disabled -takefocus 0 -insertwidth 0 -yscrollcommand ::safepdf::lyScroll -selectbackground $::safepdf::col(panel) -inactiveselectbackground {} -exportselection 0
ttk::scrollbar .ol.ls -orient vertical -command {.ol.ly yview}
grid .ol.ly -in .ol.p -row 1 -column 0 -sticky nsew -padx {4 0} -pady {0 6}
grid .ol.ls -in .ol.p -row 1 -column 1 -sticky ns
raise .ol.ly; raise .ol.ls
grid remove .ol.ly .ol.ls
set ::safepdf::panelWidgets(layers) {.ol.ly .ol.ls}
.ol.ly tag configure tri -foreground $::safepdf::col(tri) -font ::safepdf::fTri -offset 1
.ol.ly tag configure head -font ::safepdf::fLyHead
.ol.ly tag configure headi -font ::safepdf::fLyItal
.ol.ly tag configure locked -foreground #8f8f9d
bindtags .ol.ly [list .ol.ly . all]
proc ::safepdf::lyScroll {a b} {
  .ol.ls set $a $b
  if {$::safepdf::panel ne {layers}} return
  if {$a <= 0.0 && $b >= 1.0} { grid remove .ol.ls } else { grid .ol.ls }
}
proc ::safepdf::panelShown::layers {} { ::safepdf::lyScroll {*}[.ol.ly yview] }
proc ::safepdf::lyClear {} {
  foreach w [winfo children .ol.ly] { destroy $w }
  .ol.ly configure -state normal
  .ol.ly delete 1.0 end
  foreach t [.ol.ly tag names] { if {$t ni {sel tri head headi locked}} { .ol.ly tag delete $t } }
  .ol.ly configure -state disabled
  array unset ::safepdf::ly
}
# lyRow K TRI TAGS LABEL KIND LOCKED: appends row K (KIND group: a checkbox and its name, tag
# gK, which wraps in the panel's width and toggles the checkbox when clicked, as PDF.js's
# <label>; heading: a bold label; italic: the Additional Layers heading) with the disclosure triangle TRI (empty for a leaf) and TAGS.
proc ::safepdf::lyRow {k tri tags label kind locked} {
  .ol.ly configure -state normal
  set a [.ol.ly index {end - 1c}]
  if {$tri ne {}} { .ol.ly insert end $tri [list tri t$k] }
  if {$kind eq {group}} {
    set ::safepdf::ly($k) 0
    set w .ol.ly.c$k
    ttk::checkbutton $w -style Ly.TCheckbutton -variable ::safepdf::ly($k) -takefocus 0 -command [list ::safepdf::emit layer $k]
    if {$locked} { $w state disabled }
    bindtags $w [list $w TCheckbutton LyWheel . all]
    .ol.ly window create end -window $w -align center -padx 2
    .ol.ly insert end $label [expr {$locked ? [list g$k locked] : [list g$k]}]
  } else {
    .ol.ly insert end $label [list [expr {$kind eq {italic} ? {headi} : {head}}] h$k]
  }
  .ol.ly insert end \\n
  foreach t $tags { .ol.ly tag add $t $a {end - 1c} }
  .ol.ly configure -state disabled
}
proc ::safepdf::lySetTri {n tri} {
  lassign [.ol.ly tag ranges t$n] a b
  if {$a eq {}} return
  set tags [.ol.ly tag names $a]
  .ol.ly configure -state normal
  .ol.ly delete $a $b
  .ol.ly insert $a $tri $tags
  .ol.ly configure -state disabled
}
proc ::safepdf::lyClick {x y} {
  set i [.ol.ly index @$x,$y]
  set d [.ol.ly dlineinfo $i]
  if {$d eq {} || $y > [lindex $d 1] + [lindex $d 3]} return
  foreach t [.ol.ly tag names $i] {
    if {[regexp {^[th]([0-9]+)$} $t -> n]} { ::safepdf::emit lyToggle $n; return }
    if {[regexp {^g([0-9]+)$} $t -> n]} { .ol.ly.c$n invoke; return }
  }
}
bind .ol.ly <ButtonRelease-1> {::safepdf::lyClick %x %y}
foreach w {.ol.ly LyWheel} {
  bind $w <MouseWheel> {.ol.ly yview scroll [expr {%D > 0 ? -2 : 2}] units; break}
  bind $w <Button-4> {.ol.ly yview scroll -2 units; break}
  bind $w <Button-5> {.ol.ly yview scroll 2 units; break}
  catch {
    bind $w <TouchpadScroll> {
      lassign [tk::PreciseScrollDeltas %D] ::safepdf::tdx ::safepdf::tdy
      if {$::safepdf::tdy != 0} { .ol.ly yview scroll [expr {-int($::safepdf::tdy)}] pixels }
      break
    }
  }
}
bind .ol.th <ButtonRelease-1> {focus .ol.th; ::safepdf::emit thClick [%W canvasy %y]}
bind .ol.th <Key-Up> {::safepdf::emit thKey up; break}
bind .ol.th <Key-Down> {::safepdf::emit thKey down; break}
bind .ol.th <Key-Return> {::safepdf::emit thKey go; break}
bind .ol.th <Key-KP_Enter> {::safepdf::emit thKey go; break}
bind .ol.th <FocusOut> {::safepdf::emit thBlur}
bind .ol.th <MouseWheel> {.ol.th yview scroll [expr {%D > 0 ? -2 : 2}] units; break}
bind .ol.th <Button-4> {.ol.th yview scroll -2 units; break}
bind .ol.th <Button-5> {.ol.th yview scroll 2 units; break}
catch {
  bind .ol.th <TouchpadScroll> {
    lassign [tk::PreciseScrollDeltas %D] ::safepdf::tdx ::safepdf::tdy
    lassign [.ol.th yview] ::safepdf::tha ::safepdf::thb
    .ol.th yview moveto [expr {$::safepdf::tha - $::safepdf::tdy / double(max($::safepdf::thH, 1))}]
    break
  }
}
.ol.t tag configure hover -background $::safepdf::col(olHover)
.ol.t tag configure cur -background $::safepdf::col(olCur)
bindtags .ol.t [list .ol.t . all]
proc ::safepdf::olRowAt {x y} {
  set i [.ol.t index @$x,$y]
  set d [.ol.t dlineinfo $i]
  if {$d eq {} || $y > [lindex $d 1] + [lindex $d 3]} return
  foreach t [.ol.t tag names $i] {
    if {[regexp {^([ot])([0-9]+)$} $t -> k n]} { return [list $k $n] }
  }
}
proc ::safepdf::olClick {x y} {
  lassign [::safepdf::olRowAt $x $y] k n
  if {$k eq {t}} { ::safepdf::emit olToggle $n } elseif {$k eq {o}} { ::safepdf::emit outline o$n }
}
proc ::safepdf::olHover {x y} {
  .ol.t tag remove hover 1.0 end
  lassign [::safepdf::olRowAt $x $y] k n
  if {$k ne {}} {
    set i [.ol.t index @$x,$y]
    .ol.t tag add hover \"$i linestart\" \"$i lineend + 1c\"
  }
}
proc ::safepdf::olMark {n} {
  .ol.t tag remove cur 1.0 end
  set r [.ol.t tag ranges o$n]
  if {$r ne {}} {
    .ol.t tag add cur \"[lindex $r 0] linestart\" \"[lindex $r 0] lineend + 1c\"
    .ol.t see [lindex $r 0]
  }
}
proc ::safepdf::olSetTri {n tri} {
  lassign [.ol.t tag ranges t$n] a b
  if {$a eq {}} return
  set tags [.ol.t tag names $a]
  .ol.t configure -state normal
  .ol.t delete $a $b
  .ol.t insert $a $tri $tags
  .ol.t configure -state disabled
}
proc ::safepdf::olClear {} {
  .ol.t configure -state normal
  .ol.t delete 1.0 end
  foreach t [.ol.t tag names] {
    if {$t ni {sel tri hover cur}} { .ol.t tag delete $t }
  }
}
bind .ol.t <ButtonRelease-1> {::safepdf::olClick %x %y}
bind .ol.t <Motion> {::safepdf::olHover %x %y}
bind .ol.t <Leave> {.ol.t tag remove hover 1.0 end}
bind .ol.t <MouseWheel> {.ol.t yview scroll [expr {%D > 0 ? -2 : 2}] units; break}
bind .ol.t <Button-4> {.ol.t yview scroll -2 units; break}
bind .ol.t <Button-5> {.ol.t yview scroll 2 units; break}
ttk::frame .v
# View modes (9.3): radio variables of the View and overflow menus; in the vertical modes every
# change of the vertical view (keys, scroll bar, wheel) is reported once per idle moment as
# `viewChanged` (current page, renders).
set ::safepdf::scrollMode vertical
set ::safepdf::spreadMode none
set ::safepdf::continuous 1
set ::safepdf::vcPending 0
proc ::safepdf::yscroll {a b} {
  .ys set $a $b
  if {$::safepdf::continuous && !$::safepdf::vcPending} {
    set ::safepdf::vcPending 1
    after idle {set ::safepdf::vcPending 0; ::safepdf::emit viewChanged}
  }
}
canvas .c -background $::safepdf::col(body) -highlightthickness 0 -takefocus 1 -confine 1 \\
  -xscrollcommand {.xs set} -yscrollcommand ::safepdf::yscroll
ttk::scrollbar .ys -orient vertical -command {.c yview}
ttk::scrollbar .xs -orient horizontal -command {.c xview}
grid .c -in .v -row 0 -column 0 -sticky nsew
grid .ys -in .v -row 0 -column 1 -sticky ns
grid .xs -in .v -row 1 -column 0 -sticky ew
grid rowconfigure .v 0 -weight 1
grid columnconfigure .v 0 -weight 1
label .status -text {} -anchor w -background $::safepdf::col(bar) \\
  -foreground $::safepdf::col(dim) -font ::safepdf::fBar -padx 6 -pady 2 -borderwidth 0
frame .statusline -height 1 -background $::safepdf::col(line)
# Task 12.5: the trusted identity line (`syncIdentity`), packed above the status line while
# the document has the window in full screen or hides parts of it.
label .ident -text {} -anchor w -background $::safepdf::col(text) -foreground #ffffff \\
  -font ::safepdf::fBar -padx 6 -pady 3 -borderwidth 0
pack .bar -side top -fill x
pack .barline -side top -fill x
pack .status -side bottom -fill x
pack .statusline -side bottom -fill x
.pw add .v -weight 1
pack .pw -side top -fill both -expand 1
# Scroll along axis (x or y) by dir (1 or -1) units or pages; past the end of the page,
# move to the next/previous page.
proc ::safepdf::step {axis dir what} {
  lassign [.c ${axis}view] a b
  if {$dir > 0 && $b >= 1.0} { ::safepdf::emit next; return }
  if {$dir < 0 && $a <= 0.0} {
    if {$axis eq {y}} { ::safepdf::emit prevEnd } else { ::safepdf::emit prev }
    return
  }
  .c ${axis}view scroll $dir $what
}
# Wheel (9.2): the delta goes to Lean (`View.wheelStep`), which scrolls, accumulates small
# deltas and turns the page after a push past the edge. Kinds: notch (%D in 1/120 notches,
# Tk >= 8.7 everywhere and Windows), line (Tk 8.6 on macOS: %D in lines), pixel (Tk 9
# <TouchpadScroll>, macOS trackpads).
set ::safepdf::wheelKind notch
if {[tk windowingsystem] eq {aqua} && [package vcompare [package provide Tk] 8.7] < 0} {
  set ::safepdf::wheelKind line
}
proc ::safepdf::wheel {axis kind d} {
  if {$d != 0} { ::safepdf::emit wheel $axis $kind $d }
}
proc ::safepdf::wheelZoom {d x y} {
  if {$d > 0} { ::safepdf::emit zoom in $x $y } elseif {$d < 0} { ::safepdf::emit zoom out $x $y }
}
bind . <Key-Next> {::safepdf::step y 1 pages}
bind . <Key-space> {::safepdf::step y 1 pages}
bind . <Key-Prior> {::safepdf::step y -1 pages}
bind . <Shift-Key-space> {::safepdf::step y -1 pages}
bind . <Key-BackSpace> {::safepdf::emit backspace}
bind . <Key-Down> {::safepdf::step y 1 units}
bind . <Key-Up> {::safepdf::step y -1 units}
bind . <Key-Right> {::safepdf::step x 1 units}
bind . <Key-Left> {::safepdf::step x -1 units}
bind . <Key-Home> {::safepdf::emit first}
bind . <Key-End> {::safepdf::emit last}
foreach k {plus equal KP_Add} {
  bind . <Key-$k> {::safepdf::emit zoom in}
  bind . <Control-Key-$k> {::safepdf::emit zoom in}
}
foreach k {minus KP_Subtract} {
  bind . <Key-$k> {::safepdf::emit zoom out}
  bind . <Control-Key-$k> {::safepdf::emit zoom out}
}
bind . <Key-0> {::safepdf::emit zoom actual}
bind . <Control-Key-0> {::safepdf::emit zoom actual}
bind . <Key-f> {::safepdf::emit zoom fitpage}
bind . <Key-w> {::safepdf::emit zoom fitwidth}
bind . <Key-r> {::safepdf::emit rotate cw}
bind . <Key-R> {::safepdf::emit rotate ccw}
bind .c <MouseWheel> {::safepdf::wheel y $::safepdf::wheelKind %D; break}
bind .c <Shift-MouseWheel> {::safepdf::wheel x $::safepdf::wheelKind %D; break}
bind .c <Control-MouseWheel> {::safepdf::wheelZoom %D %x %y; break}
bind .c <Button-4> {::safepdf::wheel y notch 120; break}
bind .c <Button-5> {::safepdf::wheel y notch -120; break}
bind .c <Shift-Button-4> {::safepdf::wheel x notch 120; break}
bind .c <Shift-Button-5> {::safepdf::wheel x notch -120; break}
# Tk 9 trackpads (macOS): pixel deltas; Shift is not needed, the gesture has both axes.
catch {
  bind .c <TouchpadScroll> {
    lassign [tk::PreciseScrollDeltas %D] ::safepdf::tdx ::safepdf::tdy
    ::safepdf::wheel x pixel $::safepdf::tdx
    ::safepdf::wheel y pixel $::safepdf::tdy
    break
  }
}
bind .c <Control-Button-4> {::safepdf::wheelZoom 1 %x %y; break}
bind .c <Control-Button-5> {::safepdf::wheelZoom -1 %x %y; break}
bind . <Control-o> {::safepdf::emit openFile}
bind . <Control-w> {::safepdf::emit close}
bind . <Control-q> {::safepdf::emit quit}
# Resizes are debounced (a window drag sends many); for 300 ms after ::safepdf::resizeSoon
# (the outline sidebar opens or closes, 9.r4) a change of the canvas width is reported at
# once, from inside the <Configure> binding: Tk calls it while laying out the panes, before
# the canvas is painted at its new size, so the pages never show at the old layout in the new
# width. Height-only changes (find bar, go-to bar) stay debounced.
set ::safepdf::resizeNow 0
set ::safepdf::resizeNowId {}
set ::safepdf::confW 0
proc ::safepdf::resizeSoon {} {
  set ::safepdf::resizeNow 1
  after cancel $::safepdf::resizeNowId
  set ::safepdf::resizeNowId [after 300 {set ::safepdf::resizeNow 0}]
}
bind .c <Configure> {
  after cancel $::safepdf::resizeId
  set ::safepdf::confW0 $::safepdf::confW
  set ::safepdf::confW %w
  if {$::safepdf::resizeNow && %w != $::safepdf::confW0} {
    ::safepdf::emit resize %w %h
  } else {
    set ::safepdf::resizeId [after 100 {::safepdf::emit resize [winfo width .c] [winfo height .c]}]
  }
}
# Selection (8.2c): press/drag/release and double-click on the page, context menu.
bind .c <ButtonPress-1> {focus .c; ::safepdf::emit press %x %y}
bind .c <B1-Motion> {::safepdf::emit drag %x %y}
bind .c <ButtonRelease-1> {::safepdf::emit release %x %y}
bind .c <Double-Button-1> {focus .c; ::safepdf::emit word %x %y}
menu .pop -tearoff 0
.pop add command -label Copy -accelerator Ctrl+C -command {::safepdf::emit copy}
.pop add command -label {Select all} -accelerator Ctrl+A -command {::safepdf::emit selectall}
.pop add command -label {Find...} -accelerator Ctrl+F -command ::safepdf::showFind
bind .c <Button-3> {focus .c; ::safepdf::emit popup %x %y %X %Y}
bind . <Control-c> {::safepdf::emit copy}
bind . <Control-a> {::safepdf::emit selectall}
# Search bar (hidden until Ctrl+F). The entry does not carry the toplevel's bind tag, so
# typing in it never triggers the viewer's single-key bindings.
ttk::frame .find
ttk::label .find.l -text {Find:}
ttk::entry .find.e -textvariable ::safepdf::query -width 32
ttk::button .find.prev -text {Previous} -command {::safepdf::emit find prev $::safepdf::query}
ttk::button .find.next -text {Next} -command {::safepdf::emit find next $::safepdf::query}
ttk::button .find.close -text {Close} -command ::safepdf::hideFind
pack .find.l .find.e .find.prev .find.next .find.close -side left -padx 2 -pady 2
bindtags .find.e [list .find.e TEntry all]
proc ::safepdf::showFind {} {
  ::safepdf::emit opening find
  if {![winfo ismapped .find]} { pack .find -side top -fill x -after .barline }
  focus .find.e
  .find.e selection range 0 end
  .find.e icursor end
}
# Closing a bar gives the focus back to the page only when it was in the bar (a click-away
# on another entry keeps that entry focused; task 10.6).
proc ::safepdf::refocus {bar} {
  set f [focus]
  if {$f eq {} || $f eq $bar || [string match $bar.* $f]} { focus .c }
}
proc ::safepdf::hideFind {} { pack forget .find; ::safepdf::refocus .find; ::safepdf::emit find close }
bind .find.e <Return> {::safepdf::emit find next $::safepdf::query; break}
bind .find.e <KP_Enter> {::safepdf::emit find next $::safepdf::query; break}
bind .find.e <Shift-Return> {::safepdf::emit find prev $::safepdf::query; break}
bind .find.e <F3> {::safepdf::emit find next $::safepdf::query; break}
bind .find.e <Shift-F3> {::safepdf::emit find prev $::safepdf::query; break}
bind .find.e <Escape> {::safepdf::hideFind; break}
bind .find.e <Control-q> {::safepdf::emit quit}
bind . <Control-f> ::safepdf::showFind
bind . <F3> {::safepdf::emit find next $::safepdf::query}
bind . <Shift-F3> {::safepdf::emit find prev $::safepdf::query}
# Links (8.2d): hover shows the target, a click (press and release in place) activates it.
bind .c <Motion> {::safepdf::emit hover %x %y}
bind .c <Leave> {::safepdf::emit hover {} {}}
bind . <Alt-Key-Left> {::safepdf::emit back}
bind . <Alt-Key-Right> {::safepdf::emit forward}
bind . <F9> {::safepdf::emit outlineToggle}
.pop add separator
.pop add command -label {Sidebar} -accelerator F9 -command {::safepdf::emit outlineToggle}
.pop add command -label {Back} -accelerator Alt+Left -command {::safepdf::emit back}
.pop add command -label {Forward} -accelerator Alt+Right -command {::safepdf::emit forward}
.pop add command -label {Go to page...} -accelerator Ctrl+G -command ::safepdf::showGoto
# Go-to-page bar (Ctrl+G): a page number or a page label.
ttk::frame .goto
ttk::label .goto.l -text {Go to page (number or label):}
ttk::entry .goto.e -textvariable ::safepdf::gotoText -width 16
ttk::button .goto.go -text {Go} -command {::safepdf::emit goto $::safepdf::gotoText}
ttk::button .goto.close -text {Close} -command ::safepdf::hideGoto
pack .goto.l .goto.e .goto.go .goto.close -side left -padx 2 -pady 2
bindtags .goto.e [list .goto.e TEntry all]
proc ::safepdf::showGoto {} {
  ::safepdf::emit opening goto
  if {![winfo ismapped .goto]} { pack .goto -side top -fill x -after .barline }
  focus .goto.e
  .goto.e selection range 0 end
  .goto.e icursor end
}
proc ::safepdf::hideGoto {} { pack forget .goto; ::safepdf::refocus .goto }
bind .goto.e <Return> {::safepdf::emit goto $::safepdf::gotoText; break}
bind .goto.e <KP_Enter> {::safepdf::emit goto $::safepdf::gotoText; break}
bind .goto.e <Escape> {::safepdf::hideGoto; break}
bind .goto.e <Control-q> {::safepdf::emit quit}
bind . <Control-g> ::safepdf::showGoto
# External-link confirmation: shows the exact address (a read-only text widget filled by
# variable substitution, never parsed as script) and returns 1 only when the user chooses
# to copy it. Nothing is opened. In smoke mode (autoConfirm) the dialog confirms itself.
proc ::safepdf::askUri {uri} {
  set w .uri
  destroy $w
  toplevel $w
  wm title $w {External link}
  wm transient $w .
  ttk::label $w.msg -justify left -wraplength 460 -text {This link points outside the \\
document, to the address below. SafePDF never opens it; it can copy the address to the \\
clipboard.}
  text $w.t -wrap char -width 60 -height 4 -relief sunken -borderwidth 1
  $w.t insert end $uri
  $w.t configure -state disabled
  ttk::frame $w.b
  ttk::button $w.b.copy -text {Copy address} -command {set ::safepdf::uriAnswer 1}
  ttk::button $w.b.cancel -text {Cancel} -command {set ::safepdf::uriAnswer 0}
  pack $w.b.cancel $w.b.copy -side right -padx 4 -pady 4
  pack $w.msg -side top -fill x -padx 8 -pady 6
  pack $w.t -side top -fill both -expand 1 -padx 8
  pack $w.b -side bottom -fill x
  wm protocol $w WM_DELETE_WINDOW {set ::safepdf::uriAnswer 0}
  bind $w <Escape> {set ::safepdf::uriAnswer 0}
  ::safepdf::cancelBind $w {set ::safepdf::uriAnswer 0}
  set ::safepdf::uriAnswer {}
  if {$::safepdf::autoConfirm} {
    after 300 {
      set ::safepdf::shownUri [.uri.t get 1.0 {end - 1 chars}]
      .uri.b.copy invoke
    }
  }
  catch {grab $w}
  focus $w.b.cancel
  vwait ::safepdf::uriAnswer
  catch {grab release $w}
  destroy $w
  return $::safepdf::uriAnswer
}
set ::safepdf::autoConfirm 0
# Save (9.5c): questions (a Tk message box; its answer yes/no/cancel) and the Save As dialog.
# In smoke mode ::safepdf::autoAnswer and ::safepdf::autoPath answer them; the last question
# is kept in ::safepdf::lastAsk. Window close and Ctrl+Q go through the viewer (unsaved marks).
set ::safepdf::autoAnswer {}
set ::safepdf::autoPath {}
set ::safepdf::lastAsk {}
proc ::safepdf::ask {type title msg} {
  set ::safepdf::lastAsk $msg
  if {$::safepdf::autoAnswer ne {}} { return $::safepdf::autoAnswer }
  return [tk_messageBox -parent . -icon question -type $type -title $title -message $msg]
}
# Three-way questions (9.r2: Overwrite / Save As... / Cancel, Save / Don't Save / Cancel): a
# modal dialog with the buttons given as key label pairs in display order (Save.*Buttons; on
# aqua the macOS order), the default key (focused at first; Return presses the focused
# button) and the cancel key (Escape, the dialog's close button); the focus goes back where it
# was. Returns the chosen key. Smoke mode: ::safepdf::autoAnswer answers.
proc ::safepdf::choose {title msg default cancel args} {
  set ::safepdf::lastAsk $msg
  if {$::safepdf::autoAnswer ne {}} { return $::safepdf::autoAnswer }
  set w .choose
  destroy $w
  toplevel $w
  wm withdraw $w
  wm title $w $title
  wm transient $w .
  wm resizable $w 0 0
  ttk::frame $w.f -padding 14
  ttk::label $w.f.msg -justify left -wraplength 440 -text $msg
  ttk::frame $w.f.b
  set ::safepdf::chooseAnswer {}
  foreach {key label} $args {
    ttk::button $w.f.b.$key -text $label -command [list set ::safepdf::chooseAnswer $key]
    if {$key eq $default} { $w.f.b.$key configure -default active }
    pack $w.f.b.$key -side left -padx 4
  }
  pack $w.f.msg -side top -fill x -pady {0 12}
  pack $w.f.b -side right
  pack $w.f -fill both -expand 1
  wm protocol $w WM_DELETE_WINDOW [list set ::safepdf::chooseAnswer $cancel]
  bind $w <Escape> [list set ::safepdf::chooseAnswer $cancel]
  ::safepdf::cancelBind $w [list set ::safepdf::chooseAnswer $cancel]
  # Return (and keypad Enter) presses the focused button, as in tk_messageBox: after Tab to
  # Cancel, Return must cancel, not run the default (9.r6); the default has the focus first.
  bind $w <Return> [list ::safepdf::chooseReturn $w $default]
  bind $w <KP_Enter> [list ::safepdf::chooseReturn $w $default]
  ::tk::PlaceWindow $w widget .
  set old [focus]
  wm deiconify $w
  catch {grab $w}
  focus $w.f.b.$default
  vwait ::safepdf::chooseAnswer
  catch {grab release $w}
  destroy $w
  if {$old ne {} && [winfo exists $old]} { catch {focus $old} }
  return $::safepdf::chooseAnswer
}
proc ::safepdf::chooseReturn {w default} {
  set f [focus]
  if {$f ne {} && [string equal [winfo parent $f] $w.f.b]} { $f invoke } else { $w.f.b.$default invoke }
}
# Every way of quitting goes through this one proc (9.r2; task 9.r3's key bindings call it):
# the viewer asks about unsaved marks and quits only when the answer allows it.
proc ::safepdf::quit {} { ::safepdf::emit quit }
# Data equal to a word the capability monitor refuses (a copied word, a title) comes as
# character codes and becomes the value of a variable, nothing else (17.4b, Viewer.setVar).
proc ::safepdf::setCodes {var args} {
  set s {}
  foreach c $args { append s [format %c $c] }
  set $var $s
}
if {[tk windowingsystem] eq {aqua}} {
  # The application menu's Quit and Cmd+Q (Tk calls this; returning without exiting cancels).
  proc ::tk::mac::Quit {} { ::safepdf::quit }
}
# The save dialogs take their type options from Save.saveDialogOptions (9.r6: none of
# -filetypes on aqua, whose Format: pop-up overflows the panel); the last options are kept in
# ::safepdf::lastDialog for the smoke test.
set ::safepdf::lastDialog {}
proc ::safepdf::askSavePath {dir name args} {
  set ::safepdf::lastDialog [list $dir $name {*}$args]
  if {$::safepdf::autoPath ne {}} { return $::safepdf::autoPath }
  return [tk_getSaveFile -parent . -title {Save As} -initialdir $dir -initialfile $name {*}$args]
}
# The dialog choosing a PDF to show (17.4b: the interpreter's Tk backend asks through it); in smoke mode
# ::safepdf::autoPath answers it (the smoke steps load their files this way, through a grant).
proc ::safepdf::askOpenPath {args} {
  if {$::safepdf::autoPath ne {}} { return $::safepdf::autoPath }
  return [tk_getOpenFile {*}$args]
}
# XFDF import/export (9.11): the path dialogs; ::safepdf::autoPath answers them in smoke mode.
proc ::safepdf::askXfdfOpen {dir} {
  if {$::safepdf::autoPath ne {}} { return $::safepdf::autoPath }
  return [tk_getOpenFile -parent . -title {Import annotations} -initialdir $dir \\
    -filetypes {{XFDF {.xfdf}} {{All files} *}}]
}
proc ::safepdf::askXfdfSave {dir name args} {
  set ::safepdf::lastDialog [list $dir $name {*}$args]
  if {$::safepdf::autoPath ne {}} { return $::safepdf::autoPath }
  return [tk_getSaveFile -parent . -title {Export annotations} -initialdir $dir -initialfile $name \\
    {*}$args]
}
wm protocol . WM_DELETE_WINDOW ::safepdf::quit
bind . <Control-s> {::safepdf::emit save}
bind . <Control-S> {::safepdf::emit saveAs}
# Marks (9.4): current highlight colour, the right-clicked point, keys, the note icon and the note popup.
set ::safepdf::hlColor yellow
set ::safepdf::popX {}
set ::safepdf::popY {}
bind . <Key-h> {::safepdf::emit highlight}
bind . <Key-Delete> {::safepdf::emit markDelete}
bind . <Control-z> {::safepdf::emit undo}
bind . <Control-Z> {::safepdf::emit redo}
# A note icon (task 16.4): the rounded sticky note of Core.Write.Annots.noteGlyph, the geometry
# of the saved appearance, drawn by Lean's `drawNoteIcon` with the coordinates it computed:
# body and fold are `-smooth raw` Bézier polygons (knot, control, control, knot, …), lines a
# flat list of x0 y0 x1 y1 per text line; fill the note colour, shade the fold's colour.
proc ::safepdf::noteIcon {c body fold lines fill shade ink ow lw tags} {
  $c create polygon {*}$body -smooth raw -fill $fill -outline $ink -width $ow -joinstyle round \\
    -tags $tags
  $c create polygon {*}$fold -smooth raw -fill $shade -outline $ink -width $ow -joinstyle round \\
    -tags $tags
  foreach {x0 y0 x1 y1} $lines {
    $c create line $x0 $y0 $x1 $y1 -fill $ink -width $lw -capstyle round -tags $tags
  }
}
# Note editor (task 16.4): the popup of the mode machine `Note.step` (Lean decides, these procs
# only show). Every user action is `::safepdf::noteEv WORD` and reaches Lean as
# `emit noteEv WORD [TEXT]` (`Note.Event.ofWords`; the widget's text is one word, passed by
# variable substitution and never parsed as script). Lean answers with the effects: noteOpen
# (a new window showing TEXT), noteMode view|edit, noteReload, noteNewline, noteRaise,
# noteClose. View: the text is read-only but selectable, buttons Edit and Delete;
# double-click or Edit edits. Edit: buttons Save and Cancel; Return saves (back to view),
# Ctrl+Return (Command+Return on macOS) inserts a newline; Escape (bound on the toplevel, so
# it works in the text widget) and Cancel discard; the window's close button follows 9.r12.
set ::safepdf::noteId {}
proc ::safepdf::noteEv {what} {
  if {![winfo exists .note.t]} return
  switch -- $what {
    enter - savebtn - escape - cancelbtn - clickaway - closebtn {
      ::safepdf::emit noteEv $what [.note.t get 1.0 {end - 1 chars}]
    }
    default { ::safepdf::emit noteEv $what }
  }
}
proc ::safepdf::noteOpen {id text x y} {
  set w .note
  destroy $w
  set ::safepdf::noteId $id
  toplevel $w -background $::safepdf::col(panel)
  wm title $w Note
  wm transient $w .
  wm geometry $w +$x+$y
  wm protocol $w WM_DELETE_WINDOW {::safepdf::noteEv closebtn}
  text $w.t -wrap word -width 36 -height 6 -font ::safepdf::fOl -relief solid -borderwidth 1 \\
    -undo 1 -background #ffffe8 -foreground $::safepdf::col(text) -padx 6 -pady 4
  $w.t insert end $text
  $w.t edit reset
  ttk::frame $w.b
  ttk::button $w.b.edit -text Edit -command {::safepdf::noteEv editbtn}
  ttk::button $w.b.del -text Delete -command {::safepdf::noteEv delete}
  ttk::button $w.b.save -text Save -command {::safepdf::noteEv savebtn}
  ttk::button $w.b.cancel -text Cancel -command {::safepdf::noteEv cancelbtn}
  pack $w.b -side bottom -fill x
  pack $w.t -side top -fill both -expand 1 -padx 6 -pady {6 0}
  bind $w <Escape> {::safepdf::noteEv escape}
  ::safepdf::cancelBind $w {::safepdf::noteEv cancelbtn}
  bind $w.t <Double-Button-1> {::safepdf::noteEv dblclick}
  # break: Return never reaches the Text class binding (no newline); the window may be gone.
  bind $w.t <Return> {::safepdf::noteEv enter; break}
  bind $w.t <KP_Enter> {::safepdf::noteEv enter; break}
  ::safepdf::primaryBind $w.t Return {::safepdf::noteEv newline; break}
}
proc ::safepdf::noteMode {mode} {
  set w .note
  if {![winfo exists $w]} return
  pack forget $w.b.edit $w.b.del $w.b.save $w.b.cancel
  if {$mode eq {edit}} {
    $w.t configure -state normal -background #ffffe8
    pack $w.b.cancel $w.b.save -side right -padx 4 -pady 4
    wm title $w {Edit note}
  } else {
    $w.t configure -state disabled -background #f7f7ee
    pack $w.b.edit -side right -padx 4 -pady 4
    pack $w.b.del -side left -padx 4 -pady 4
    wm title $w Note
  }
  focus $w.t
}
proc ::safepdf::noteReload {text} {
  if {![winfo exists .note.t]} return
  set s [.note.t cget -state]
  .note.t configure -state normal
  .note.t delete 1.0 end
  .note.t insert end $text
  .note.t edit reset
  .note.t configure -state $s
}
proc ::safepdf::noteNewline {} {
  if {![winfo exists .note.t]} return
  .note.t insert insert \\n
  .note.t see insert
}
proc ::safepdf::noteRaise {} {
  if {![winfo exists .note]} return
  raise .note
  focus .note.t
}
# Closes the editor (idempotent; also when a document is opened or closed).
proc ::safepdf::noteClose {} {
  destroy .note
  set ::safepdf::noteId {}
}
# Selection bubble, colour picker and Highlight pop-over (9.8), after PDF.js's editToolbar,
# colorPicker and #editorHighlightParamsToolbar; positions come from Bubble.lean. Colours
# sampled from Firefox's PDF.js (docs/viewer-reference/pdfjs-firefox.png).
array set ::safepdf::col {
  bubInk #6a5b92 bubLine #d0cfd5 shadow #e4e4e9 accent #6b45d3 swLine #b7b7c1 track #c6c5c7
  trackOn #c1b0ec thumb #c3b5ee dot #b7b7c1 popLine #d7d7db off #8f8f9d
}
set ::safepdf::hlTool 0
set ::safepdf::showAll 1
proc ::safepdf::icon::trash {c} {
  $c create line 9.5 11 22.5 11 -width 1.5 -capstyle round -tags inkf
  $c create line 13.5 11 13.5 8.5 18.5 8.5 18.5 11 -width 1.5 -joinstyle round -tags inkf
  $c create line 11 11 12 24 20 24 21 11 -width 1.5 -joinstyle round -tags inkf
  $c create line 14.5 14.5 14.5 20.5 -width 1.3 -tags inkf
  $c create line 17.5 14.5 17.5 20.5 -width 1.3 -tags inkf
}
# A toolbar icon (32 px box) drawn on canvas c centred at cx cy in ink colour, with tags.
proc ::safepdf::bubIcon {c name cx cy tags} {
  $c dtag inkf inkf; $c dtag inko inko
  ::safepdf::icon::$name $c
  $c itemconfigure inkf -fill $::safepdf::col(bubInk)
  $c itemconfigure inko -outline $::safepdf::col(bubInk)
  foreach t $tags { $c addtag $t withtag inkf; $c addtag $t withtag inko }
  $c move inkf [expr {$cx - 16}] [expr {$cy - 16}]
  $c move inko [expr {$cx - 16}] [expr {$cy - 16}]
  $c dtag inkf inkf; $c dtag inko inko
}
# The bubble's rounded box (a pill) with a soft shadow.
proc ::safepdf::bubBox {c x0 y0 x1 y1 r tags} {
  ::safepdf::rrect $c $x0 [expr {$y0 + 2}] $x1 [expr {$y1 + 2}] $r -fill $::safepdf::col(shadow) -outline {} -tags $tags
  ::safepdf::rrect $c $x0 $y0 $x1 $y1 $r -fill white -outline $::safepdf::col(bubLine) -width 1 -tags $tags
}
proc ::safepdf::bubDivider {c x y0 y1 tags} {
  $c create line $x $y0 $x $y1 -fill $::safepdf::col(bubLine) -width 1 -tags $tags
}
# The colour button: a 16 px swatch and a chevron (pointing up while the picker is shown).
proc ::safepdf::bubColor {c bx cy hex up tags} {
  $c create oval [expr {$bx + 4}] [expr {$cy - 8}] [expr {$bx + 20}] [expr {$cy + 8}] -fill $hex -outline $::safepdf::col(swLine) -width 1 -tags $tags
  set d [expr {$up ? -1.8 : 1.8}]
  $c create line [expr {$bx + 26.5}] [expr {$cy - $d}] [expr {$bx + 30}] [expr {$cy + $d}] [expr {$bx + 33.5}] [expr {$cy - $d}] -fill $::safepdf::col(bubInk) -width 1.3 -capstyle round -joinstyle round -tags $tags
}
# A swatch at cx cy of diameter d; the selected one ringed (2 px, 2 px away).
# Tooltips of the bubble's buttons (9.r4): canvas item tag b:NAME, shown under its button.
proc ::safepdf::bubTip {tag text} {
  after cancel $::safepdf::tipId
  set ::safepdf::tipId [after 600 [list ::safepdf::bubTipShow $tag $text]]
}
proc ::safepdf::bubTipShow {tag text} {
  set b [.c bbox $tag]
  if {$b eq {}} return
  destroy .tip
  toplevel .tip -background $::safepdf::col(fieldLine) -borderwidth 0
  wm overrideredirect .tip 1
  label .tip.l -text $text -font ::safepdf::fBar -background white \
    -foreground $::safepdf::col(text) -padx 6 -pady 3
  pack .tip.l -padx 1 -pady 1
  set x [expr {[winfo rootx .c] + round([lindex $b 0] - [.c canvasx 0])}]
  set y [expr {[winfo rooty .c] + round([lindex $b 3] - [.c canvasy 0]) + 8}]
  wm geometry .tip +$x+$y
}
proc ::safepdf::bubTipHide {} {
  after cancel $::safepdf::tipId
  destroy .tip
}
proc ::safepdf::swatch {c cx cy d hex sel tags} {
  set r [expr {$d / 2.0}]
  if {$sel} {
    $c create oval [expr {$cx - $r - 3}] [expr {$cy - $r - 3}] [expr {$cx + $r + 3}] [expr {$cy + $r + 3}] -outline $::safepdf::col(accent) -width 2 -tags $tags
  }
  $c create oval [expr {$cx - $r}] [expr {$cy - $r}] [expr {$cx + $r}] [expr {$cy + $r}] -fill $hex -outline $::safepdf::col(swLine) -width 1 -tags $tags
}
# The Highlight pop-over: a canvas placed under the toolbar, drawn by Lean (drawPopover).
canvas .hlbar -width 220 -height 190 -background $::safepdf::col(body) -highlightthickness 0 -borderwidth 0 -takefocus 0 -cursor arrow
bind .hlbar <ButtonPress-1> {::safepdf::emit popClick %x %y}
bind .hlbar <B1-Motion> {::safepdf::emit popDrag %x %y}
proc ::safepdf::popShow {x} {
  set y [expr {[winfo rooty .barline] - [winfo rooty .] + 5}]
  place .hlbar -in . -x $x -y $y
  raise .hlbar
}
proc ::safepdf::popHide {} { place forget .hlbar }
# Add text and Draw (9.9): the parameter pop-over .edbar (drawn by Lean, drawEdPop), the
# free-text editor (a text widget in a canvas window, tag ftedit; typed keys stay in it) and
# the stroke being drawn (canvas line, tag inkcur).
canvas .edbar -width 220 -height 196 -background $::safepdf::col(body) -highlightthickness 0 -borderwidth 0 -takefocus 0 -cursor arrow
bind .edbar <ButtonPress-1> {::safepdf::emit edClick %x %y}
bind .edbar <B1-Motion> {::safepdf::emit edDrag %x %y}
proc ::safepdf::edShow {x h} {
  .edbar configure -height $h
  set y [expr {[winfo rooty .barline] - [winfo rooty .] + 5}]
  place .edbar -in . -x $x -y $y
  raise .edbar
}
proc ::safepdf::edHide {} { place forget .edbar }
proc ::safepdf::ftOpen {x y text px fg} {
  destroy .c.ft
  .c delete ftedit
  text .c.ft -wrap none -borderwidth 0 -highlightthickness 1 -highlightcolor #0060df \
    -highlightbackground #0060df -relief flat -font [list Helvetica -$px] -foreground $fg \
    -background white -insertbackground $fg -undo 1 -padx 1 -pady 0 -width 4 -height 1
  .c.ft insert end $text
  bindtags .c.ft [list .c.ft Text all]
  bind .c.ft <Escape> {::safepdf::emit ftCommit; break}
  bind .c.ft <KeyRelease> ::safepdf::ftFit
  ::safepdf::primaryBind .c.ft q {::safepdf::emit quit}
  .c create window $x $y -anchor nw -window .c.ft -tags ftedit
  ::safepdf::ftFit
  focus .c.ft
}
proc ::safepdf::ftFit {} {
  if {![winfo exists .c.ft]} return
  set ls [split [.c.ft get 1.0 {end - 1 chars}] \n]
  set w 4
  foreach l $ls { if {[string length $l] + 2 > $w} { set w [expr {[string length $l] + 2}] } }
  .c.ft configure -width $w -height [expr {max(1, [llength $ls])}]
}
proc ::safepdf::ftConf {px fg} {
  if {[winfo exists .c.ft]} {
    .c.ft configure -font [list Helvetica -$px] -foreground $fg -insertbackground $fg
    ::safepdf::ftFit
  }
}
proc ::safepdf::inkStart {x y w fg} {
  .c delete inkcur
  set ::safepdf::inkPts [list $x $y $x $y]
  .c create line {*}$::safepdf::inkPts -width $w -fill $fg -capstyle round -joinstyle round -tags inkcur
}
proc ::safepdf::inkAdd {x y} {
  lappend ::safepdf::inkPts $x $y
  .c coords inkcur {*}$::safepdf::inkPts
}
bind . <Key-Escape> {::safepdf::emit escape}
# Click-away (task 10.6, Toolbar.onClick): a press anywhere in the main window closes the shown
# transients it lies outside of. Bound on the tag all, so it runs after the widget's own
# bindings and the press still does its job; presses in other toplevels (the note popup,
# menus, dialogs) are not click-aways.
proc ::safepdf::clickAway {w} {
  if {[catch {winfo toplevel $w} top] || $top ne {.}} return
  ::safepdf::emit clickAway $w
}
bind all <ButtonPress-1> {+::safepdf::clickAway %W}
focus .c
"

/-! ## The document worker (task 12.2c) -/

/-- How long a worker request may run before the worker is killed (ms). Smoke mode may set
another value with `SAFEPDF_WORKER_DEADLINE_MS`. -/
def workerDeadlineMs : Nat := 20000

/-- Marks an error text that comes from the document worker (`workerErr`, `pageErr`). -/
def workerTag : String := "\x00worker:"

/-- An error the document worker reported (or the failure of a worker request), as an `Error`
whose text `pageErr` shows as it is. -/
def workerErr (msg : String) : Error := .unsupported (workerTag ++ msg)

/-- The text of a page's render error: `renderError`, or the worker's own text. -/
def pageErr (e : Error) : String :=
  match e with
  | .unsupported w =>
    if w.startsWith workerTag then String.ofList (w.toList.drop workerTag.length)
    else renderError e
  | _ => renderError e

/-- What went wrong with a worker request, as text. -/
def failText : Worker.ClientError → String
  | .notEncodable => "the request does not fit the protocol"
  | .timeout => "no answer in time"
  | .exited d => d
  | .tooLong n => s!"its answer of {n} bytes is above the cap"
  | .badFrame _ => "its answer does not decode"

/-- The status text of a render that hit the deadline. -/
def timeoutText (deadlineMs : Nat) : String :=
  let t := if deadlineMs % 1000 == 0 then s!"{deadlineMs / 1000} s" else s!"{deadlineMs} ms"
  s!"rendering stopped: the document took too long (no answer within {t}; its worker was stopped)"

/-- A render job's outcome from the worker's reply. The image is checked against its size
before Tk sees it (`Shim.photoPut` reads `4·w·h` bytes). -/
def outOfReply (deadlineMs : Nat) : Worker.Reply → RenderOut
  | .response (.image w h data _) ns =>
    if data.size == 4 * w * h then some (.ok ⟨w, h, data⟩, ns)
    else some (.error (workerErr
      s!"the document worker sent a malformed image ({w}x{h}, {data.size} bytes)"), ns)
  | .response (.error _ msg) ns => some (.error (workerErr msg), ns)
  | .response _ ns => some (.error (workerErr "the document worker answered with another message"), ns)
  | .failed .timeout => some (.error (workerErr (timeoutText deadlineMs)), 0)
  | .failed e => some (.error (workerErr s!"the document worker stopped: {failText e}"), 0)
  | .cancelled => none

/-- Task 13.4d: whether a render's reply is a **partial page** (an image the worker marked
`complete := false` whose size checks out; a malformed image is an error, not a page). -/
def incompleteOfReply : Worker.Reply → Bool
  | .response (.image w h data false) _ => data.size == 4 * w * h
  | _ => false

/-- The status text of a partial page (task 13.4d), also the page's overlay text. -/
def partialText : String := "page drawn partly: render work limit reached"

/-- Whether pages are rendered from a preview of edited saved marks (`State.view` in the
in-process fallback, `State.preview` with the worker; task 13.14b). -/
def State.previewing (s : State) : Bool := s.view.isSome || s.preview.isSome

/-- The worker session a render job was queued in (task 13.14b: the preview session for
`preview` jobs). -/
def State.sessionOf (s : State) (preview : Bool) : Option Worker.ClientApp.Session :=
  if preview then s.previewWorker else s.worker

/-- The document's worker session and id (task 12.2c), for its **text index, links,
attachments, Save and preview** (task 13.14b: never the preview's bytes — the text and links of
the opened document keep coming from its own session while a preview is shown): a session
exists and the bytes fit the protocol. Sends `doc`'s bytes to the session when the document
changed (`srcSerial`). -/
def workerForText (st : IO.Ref State) (doc : Opened) : App (Option (Worker.ClientApp.Session × Nat)) := do
  let s ← App.getRef st
  let some ses := s.worker | return none
  if doc.bytes.size > limits.maxInputBytes then return none
  if s.workerSrc != some s.srcSerial then
    ses.setDoc (some (s.srcSerial, doc.bytes, true))
    App.modifyRef st ({ · with workerSrc := some s.srcSerial })
  return some (ses, s.srcSerial)

/-- The preview session (task 13.14b): started on first use with the document session's
configuration and test settings; `none` without a document session. -/
def previewSession (st : IO.Ref State) : App (Option Worker.ClientApp.Session) := do
  let s ← App.getRef st
  if let some p := s.previewWorker then return some p
  let some ses := s.worker | return none
  let p ← Worker.ClientApp.Session.start ses.cfg
  p.setStall (← App.getRef ses.stall)
  p.setStallOn (← App.getRef ses.stallOn)
  App.modifyRef st ({ · with previewWorker := some p })
  return some p

/-- No preview any more (task 13.14b): the pending `preview` request is cancelled and the
preview session's worker stopped. -/
def previewStop (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if let some pa := s.previewAsk then
    if let some ses := s.worker then ses.cancel pa.id
  App.modifyRef st ({ · with preview := none, previewAsk := none, previewSrc := none })
  if let some p := s.previewWorker then p.setDoc none

/-- The worker session and document id to render `doc`'s pages with (task 12.2c): a session
exists and the bytes fit the protocol. Since task 12.2d the worker renders under the layers
state of the request and with the viewer's own font search (`workerStart`), so neither keeps a
render in this process. Task 13.14b: while edited saved marks are previewed (`State.preview`)
the **preview session** renders the preview's bytes (sent when they changed,
`previewSerial`); otherwise the document's session (`workerForText`). -/
def workerFor (st : IO.Ref State) (doc : Opened) : App (Option (Worker.ClientApp.Session × Nat)) := do
  let s ← App.getRef st
  let some pb := s.preview | workerForText st doc
  if pb.size > limits.maxInputBytes then return none
  let some ps ← previewSession st | return none
  let s ← App.getRef st
  if s.previewSrc != some s.previewSerial then
    ps.setDoc (some (s.previewSerial, pb, true))
    App.modifyRef st ({ · with previewSrc := some s.previewSerial })
  return some (ps, s.previewSerial)

/-- **Asks the document worker** `req` for the open document (task 13.14a: the attachments'
bytes) at priority 0 and waits for the answer (bounded by the worker deadline, like selection
and copy): the response, or the error text (a worker error's own message). -/
def askWorker (st : IO.Ref State) (req : Worker.Protocol.Request) :
    App (Except String Worker.Protocol.Response) := do
  let some doc := (← App.getRef st).doc | return .error "no document"
  let some (ses, src) ← workerForText st doc | return .error "no document worker"
  let (_, t) ← ses.submit src req 0
  match ← App.wait t with
  | .response (.error _ m) _ => return .error m
  | .response r _ => return .ok r
  | .failed .timeout => return .error "the document took too long (its worker was stopped)"
  | .failed e => return .error s!"the document worker stopped: {failText e}"
  | .cancelled => return .error "the request was cancelled"

/-- **The decoded bytes of attachment `i`** (task 13.13a's `attachment i`, task 13.14a): from
the document worker, or decoded here (`Core.Doc.Attachments.decode` under `lim`) in the
in-process fallback only. -/
def attachmentBytes (st : IO.Ref State) (i : Nat) (lim : Limits) : App (Except String ByteArray) := do
  let s ← App.getRef st
  if let (some here, some ops) := (s.parsed, s.inproc) then
    if s.worker.isNone then
      let some a := s.attList[i]? | return .error s!"no attachment {i}"
      return ← App.lazy fun _ => ops.attachment lim here a
  match ← askWorker st (.attachment i) with
  | .ok (.attachment b) => return .ok b
  | .ok _ => return .error "the document worker answered with another message"
  | .error m => return .error m

/-! ## The reservation pool (task 12.3, `Budget`) -/

/-- Releases reservation `t` (none: nothing). Releasing a ticket twice changes nothing
(`Budget.Pool.release_release`). -/
def releaseTicket (st : IO.Ref State) (t : Option Budget.Ticket) : App Unit :=
  if let some t := t then App.modifyRef st fun s => { s with pool := s.pool.release t } else pure ()

/-- Releases the reservations of the text and links requests whose reply is there (the reply
is a small value; the reservation covered the request in flight). -/
def sweepSide (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let sweep (js : Array SideJob) : App (Array SideJob × List Budget.Ticket) := do
    let mut out := #[]
    let mut freed := []
    for j in js do
      if let some t := j.ticket then
        if ← App.hasFinished j.task then
          out := out.push { j with ticket := none }
          freed := t :: freed
          continue
      out := out.push j
    return (out, freed)
  let (ts, f1) ← sweep s.textJobs
  let (ls, f2) ← sweep s.linkJobs
  App.modifyRef st fun s => { s with textJobs := ts, linkJobs := ls,
                                     pool := (f1 ++ f2).foldl Budget.Pool.release s.pool }

/-- **Asks the pool for operation `o`** (after `sweepSide`): on `reserved` the new pool is
kept and the peak updated; waits, lowered quality and refusals are counted. -/
def admit (st : IO.Ref State) (o : Budget.Op) : App Budget.Outcome := do
  sweepSide st
  let s ← App.getRef st
  let out := s.pool.admit Budget.ceilings o
  match out with
  | .reserved _ q k =>
    App.modifyRef st fun s => { s with pool := q, poolPeak := max s.poolPeak q.used,
                                       budgetDegraded := s.budgetDegraded + (if k > 0 then 1 else 0) }
  | .wait => App.modifyRef st fun s => { s with budgetWaits := s.budgetWaits + 1 }
  | .refuse => App.modifyRef st fun s => { s with budgetRefused := s.budgetRefused + 1 }
  return out

/-- `b` bytes in MiB, rounded up. -/
def mibOf (b : Nat) : Nat := (b + 1048575) / 1048576

/-- **Reserves an output of `bytes`** (task 12.3b: Save, XFDF export, `Budget.Op.output`) in
the work pool: its ticket, or why not — larger than the whole pool (refused), or the work in
flight leaves too little now. -/
def reserveOutput (st : IO.Ref State) (bytes : Nat) : App (Except String Budget.Ticket) := do
  match ← admit st (.output bytes) with
  | .reserved t _ _ => return .ok t
  | .refuse =>
    return .error s!"it needs about {mibOf bytes} MiB in memory, more than the viewer's \
      {mibOf (← App.getRef st).pool.ceiling} MiB budget for work in flight"
  | .wait =>
    let p := (← App.getRef st).pool
    return .error s!"it needs about {mibOf bytes} MiB in memory and the pages being rendered \
      hold {mibOf p.used} of the viewer's {mibOf p.ceiling} MiB budget for work in flight; \
      try again when they are done"

/-- Runs `k` with an output of `bytes` reserved (`reserveOutput`), released afterwards
whatever happens; `refused` with the reason when it cannot be reserved. -/
def withOutput {α : Type} (st : IO.Ref State) (bytes : Nat) (refused : String → App α)
    (k : App α) : App α := do
  match ← reserveOutput st bytes with
  | .error m => refused m
  | .ok t =>
    try k finally releaseTicket st (some t)

/-- The pixel size of the render `key` of `doc` (the renderer crops at `Limits.maxPageSide`). -/
def keyPixels (doc : Opened) (key : View.Key) : Nat × Nat :=
  match doc.pages[key.page]? with
  | some page =>
    let (w, h) := View.pixelSize key.zoom (rotAdd page.rotate key.rot) page.box
    (min w limits.maxPageSide, min h limits.maxPageSide)
  | none => (0, 0)

/-- The reservation of a text or links request: reserved at once, or (`optional`) `none` when
the pool says wait; otherwise the GUI waits for text requests in flight to answer (they release
their reservations) and asks again. Images leave `Budget.Ceilings.textReserve` to text, so only
text requests can make text wait; should none be in flight, the request goes without a
reservation and is counted (`budgetUnreserved`, expected 0). -/
def textTicket (st : IO.Ref State) (optional : Bool) : App (Option (Option Budget.Ticket)) := do
  for _ in [0:64] do
    match ← admit st .text with
    | .reserved t _ _ => return some (some t)
    | .refuse => break
    | .wait =>
      if optional then return none
      let s ← App.getRef st
      let busy := (s.textJobs ++ s.linkJobs).filter (·.ticket.isSome)
      let some j := busy[0]? | break
      discard <| App.wait j.task
  App.modifyRef st fun s => { s with budgetUnreserved := s.budgetUnreserved + 1 }
  return some none

/-- The worker request of page `p`'s text index (`links := false`) or links: the one queued for
the current generation, raised to `prio` when that is more urgent, else a new one with priority
`prio`, which first reserves its bytes in the pool (task 12.3, `textTicket`; `optional`: give
up, `none`, rather than wait for the pool). Requests of other generations are cancelled and
forgotten (their reservations released). -/
def sideJob (st : IO.Ref State) (ses : Worker.ClientApp.Session) (src : Nat) (links : Bool) (p prio : Nat)
    (optional : Bool := false) : App (Option SideJob) := do
  let s ← App.getRef st
  let jobs := if links then s.linkJobs else s.textJobs
  let (old, cur) := jobs.partition (·.gen != s.gen)
  for j in old do
    ses.cancel j.id
    releaseTicket st j.ticket
  let set (js : Array SideJob) (s : State) : State :=
    if links then { s with linkJobs := js } else { s with textJobs := js }
  match cur.find? (·.page == p) with
  | some j =>
    ses.raise j.id prio
    App.modifyRef st (set cur)
    return some j
  | none =>
    App.modifyRef st (set cur)
    let some ticket ← textTicket st optional | return none
    let req := if links then Worker.Protocol.Request.viewLinks p else .pageIndex p s.oc
    let (id, task) ← ses.submit src req prio
    let j : SideJob := ⟨p, s.gen, id, task, ticket⟩
    App.modifyRef st fun s => set ((if links then s.linkJobs else s.textJobs).push j) s
    return some j

/-- Takes the answered request `j` out of the queued text or links requests. -/
def dropSideJob (st : IO.Ref State) (links : Bool) (j : SideJob) : App Unit := do
  let s ← App.getRef st
  let held := ((if links then s.linkJobs else s.textJobs).find? (·.id == j.id)).bind (·.ticket)
  releaseTicket st held
  App.modifyRef st fun s => if links then { s with linkJobs := s.linkJobs.filter (·.id != j.id) }
    else { s with textJobs := s.textJobs.filter (·.id != j.id) }

/-- Shown while a page's text index is still with the worker (`pageIndex … (wait := false)`). -/
def pendingText : String := "the page text is being read"

/-- A page's text index from the worker's reply (task 12.2d): the cells, line directions and
hidden flags it sent, with the normalised search text computed here (`Select.normChars`); an
error text for a failed request; `none` when the request was cancelled (not cached). -/
def indexOfReply : Worker.Reply → Option (Except String Select.PageIndex)
  | .response (.pageIndex cs ds hs) _ =>
    if hs.length != cs.length then
      some (.error "the document worker sent a malformed text index")
    else
      let cells := (cs.map fun c =>
        ({ text := c.text, sep := c.sep, box := c.box, line := c.line } : Select.Cell)).toArray
      some (.ok (Select.PageIndex.ofCells cells ds.toArray hs.toArray))
  | .response (.error _ m) _ => some (.error m)
  | .response _ _ => some (.error "the document worker answered with another message")
  | .failed e => some (.error s!"the document worker stopped: {failText e}")
  | .cancelled => none

/-! ## Text index and highlights (task 8.2c) -/

/-- The text index of page `p`: extracted on first use (`Annot.extractDocPageAnnots` with a
fresh budget, as the text view and the renderer) and cached for the open document. Content
hidden by the layers' state (`State.oc`, task 9.r11b) is not in it, so it can be neither
selected nor found. Task 12.2d: with a document worker (`workerForText`) the worker extracts it
(`Worker.Protocol.Request.pageIndex`, the same calls under the same layers state) and this
process only waits for the reply — with `wait := false` (pointer motion) it does not wait and
gives `pendingText` until the reply is there. A request that failed (the worker stopped, the
deadline passed) is cached as an error: the page's text is then never parsed in this process.
Task 13.14a: pointer motion never extracts in this process — only a waiting call in the
in-process fallback (`State.parsed`, the development build without a worker) does. -/
def pageIndex (st : IO.Ref State) (p : Nat) (wait : Bool := true) :
    App (Except String Select.PageIndex) := do
  let s ← App.getRef st
  let some doc := s.doc | return .error "no document"
  match s.texts[p]? with
  | some (some r) => return r
  | _ =>
    if p ≥ doc.pages.size then return .error "page index out of range"
    if let some (ses, src) ← workerForText st doc then
      let some j ← sideJob st ses src false p (if wait then 0 else 1)
        | return .error "the page text request was not made"
      if !wait && !(← App.hasFinished j.task) then return .error pendingText
      let reply ← App.wait j.task
      dropSideJob st false j
      match indexOfReply reply with
      | none => return .error "the page text request was cancelled"
      | some r =>
        App.modifyRef st fun s =>
          if s.gen == j.gen then { s with texts := s.texts.modify p (fun _ => some r),
                                          workerTexts := s.workerTexts + 1 } else s
        return r
    let (some here, some ops) := (s.parsed, s.inproc)
      | return .error "no document worker for the page text"
    if !wait then return .error pendingText
    let r ← App.lazy fun _ => ops.pageText limits here p s.oc
    let gen := s.gen
    App.modifyRef st fun s =>
      if s.gen == gen then { s with texts := s.texts.modify p (fun _ => some r) } else s
    return r

/-- Box of the shown page (CropBox), when a page is shown. -/
def shownBox (s : State) : Option Box := do
  let doc ← s.doc
  let page ← doc.pages[s.page]?
  if s.shown.isNone || !(0 < s.shownZoom) then none
  some page.box

/-- Canvas rectangle `(x0, y0, x1, y1)` of a page-space box on the shown image. -/
def canvasRect (s : State) (bx : Box) (b : Box) : Rat × Rat × Rat × Rat :=
  let p0 := toScreen s.shownZoom s.shownRot bx ⟨b.llx, b.lly⟩
  let p1 := toScreen s.shownZoom s.shownRot bx ⟨b.urx, b.ury⟩
  (min p0.x p1.x + s.imgX, min p0.y p1.y + s.imgY, max p0.x p1.x + s.imgX,
   max p0.y p1.y + s.imgY)

/-- `canvasRect` as a `Bubble.Rect` (the current page). -/
def canvasR (s : State) (bx b : Box) : Bubble.Rect :=
  let (x0, y0, x1, y1) := canvasRect s bx b
  ⟨x0, y0, x1, y1⟩

/-- The two numbers of an `xview`/`yview` result. -/
def viewFracs (s : String) : Option (Rat × Rat) :=
  match (s.splitOn " ").filter (!·.isEmpty) with
  | [a, b] => do return (← View.parseDecimal a, ← View.parseDecimal b)
  | _ => none

/-- Canvas coordinates of window position `(wx, wy)`. -/
def canvasPos (wx wy : Int) : App (Option (Rat × Rat)) := do
  let cx ← run [".c", "canvasx", toString wx]
  let cy ← run [".c", "canvasy", toString wy]
  return match View.parseDecimal cx, View.parseDecimal cy with
    | some x, some y => some (x, y)
    | _, _ => none

/-- The page under window position `(wx, wy)` (the one whose image contains it, else the
nearest, `View.pageAt`; task 9.3) and the page point there (`Geom.toPage`, C2). -/
def pagePointAt (st : IO.Ref State) (wx wy : Int) : App (Option (Nat × Pt)) := do
  let s ← App.getRef st
  if s.shown.isNone then return none
  let some (cx, cy) ← canvasPos wx wy | return none
  let some p := View.pageAt s.places cx.floor.toNat cy.floor.toNat | return none
  let some sl := slotOf s p | return none
  return some (p, sl.toPage cx cy)

/-- The point of page `p` at window position `(wx, wy)`, also outside its image (a drag that
started on `p`). -/
def pagePointOn (st : IO.Ref State) (p : Nat) (wx wy : Int) : App (Option Pt) := do
  let s ← App.getRef st
  if s.shown.isNone then return none
  let some sl := slotOf s p | return none
  let some (cx, cy) ← canvasPos wx wy | return none
  return some (sl.toPage cx cy)

/-- The marks of page `p` that are drawn: all of them, or only the notes while "Show all" is
off (task 9.8). -/
def visibleMarks (s : State) (p : Nat) : List Marks.Mark :=
  let ms := s.marks.onPage p
  if s.ui.showAll then ms else ms.filter (!·.isHighlight)

/-- The visible marks of page `p` the viewer draws itself: not the saved ones, which are in the
file and drawn by the renderer from their appearance streams (task 9.5c; after an edit, from
the preview `State.view`, task 9.5g). A comment's icon is a canvas item (`drawMarks`): the
popup form written for it has no appearance of its own. -/
def drawnMarks (s : State) (p : Nat) : List Marks.Mark :=
  -- Task 13.55: the saved ids as an ordered set once, not a scan of `saved` per mark.
  let sv := s.marks.savedSet
  (visibleMarks s p).filter (!sv.contains ·.id)

/-- The `MarkFacts` of the marks (saved ids, comment notes; task 13.55) that `drawMarks` asks
of every mark it draws, computed once per overlay draw (`drawOverlay`) with the one-pass
comment index (`Xfdf.CommentIndex`, which agrees with `Store.commentOf`). -/
def markFacts (s : State) : Marks.MarkFacts :=
  s.marks.markFacts (Xfdf.CommentIndex.ofStore s.marks).commentOf

/-- Tasks 13.42, 13.59: the annotations of page `p` of the open file that the store does not
write (other programs' annotations), for the add-time cap check: the worker's open-time facts
(`docFacts`) give the page's `/Annots` count as the writer counts it (rule A16), minus the
scanned entries of ours on that page and their popups (`Protocol.DocFacts.othersOn`); this
process does not parse the document (reach guard, task 13.16). 0 without an open document. -/
def othersOn (s : State) (p : Nat) : Nat :=
  match s.doc with
  | some d => d.facts.othersOn p
  | none => 0

/-- **The add-time cap check** (task 13.42, fuzz finding F5): `none` when the store `marks`
(the store after adding `what` on page `p`) stays within the readers' cap `Annot.maxAnnots` on
that page (`Marks.Store.capCheck`: `overCap` with `othersOn`), else the status-line refusal. -/
def capCheck (s : State) (marks : Marks.Store) (what : String) (p : Nat) : Option String :=
  marks.capCheck (Xfdf.CommentIndex.ofStore marks).commentOf (othersOn s) what p

/-- Whether the renderer can paint a saved free text (task 9.r5): its appearance stream uses
the non-embedded standard-14 Helvetica (rule A13), which the renderer paints only with a
substitute program (`Shell.Fonts.findFiles`, task 7.7). Without one — e.g. macOS without
Ghostscript's or TeX Gyre's fonts — the appearance draws nothing, so `drawMarks` draws saved
free text on the canvas like unsaved free text (else it stayed invisible until a double click
opened its text box). -/
def State.paintsHelvetica (s : State) : Bool :=
  (s.subst.get? SafePdf.Core.Font.Std14.helvetica).isSome

/-- `Slot.rect` as a `Bubble.Rect`. -/
def Slot.rectR (sl : Slot) (b : Box) : Bubble.Rect :=
  let (x0, y0, x1, y1) := sl.rect b
  ⟨x0, y0, x1, y1⟩

/-- The Tk font of free text at font size `size` on a page drawn at `zoom` (Helvetica, the size
in pixels). -/
def ftFont (size : Nat) (zoom : Rat) : String :=
  s!"Helvetica -{max 1 (((size : Rat) * zoom + 1 / 2).floor.toNat)}"

/-- The stipple that approximates an opacity in percent on the canvas (Tk has no alpha). -/
def stippleOf (o : Nat) : List String :=
  if o ≥ 88 then [] else if o ≥ 63 then ["-stipple", "gray75"]
  else if o ≥ 38 then ["-stipple", "gray50"] else ["-stipple", "gray25"]

/-- Draws an unsaved free text (one canvas text item per line, first baseline `ftPad` + size
below the top as the appearance stream Save writes) or drawing (a line per stroke, a dot for a
one-point stroke) on the page of slot `sl` (task 9.9). -/
def drawEditorMark (s : State) (sl : Slot) (m : Marks.Mark) (tags : String) : App Unit := do
  let at' (q : Pt) : Rat × Rat := let (x, y, _, _) := sl.rect ⟨q.x, q.y, q.x, q.y⟩; (x, y)
  match m.kind with
  | .freeText t p sz c =>
    let font := ftFont sz sl.vp.zoom
    let asc : Nat := ((← run ["font", "metrics", font, "-ascent"]).toNat?).getD 0
    let lines := t.splitOn "\n"
    let lf := SafePdf.Core.Write.Annots.lineFactor
    let pad := SafePdf.Core.Write.Annots.ftPad
    -- Task 9.r5: the line's top-left corner (baseline + ascent, in page space) through the
    -- page transform, and the text turned with the page (Tk's `-angle` is counter-clockwise
    -- and turns about the anchor), so it also sits right on a rotated page.
    let ascPage : Rat := (asc : Rat) / (if sl.vp.zoom > 0 then sl.vp.zoom else 1)
    let angle : String := match sl.vp.rot with
      | .r0 => "0" | .r90 => "270" | .r180 => "180" | .r270 => "90"
    for (l, i) in lines.zip (List.range lines.length) do
      let (x, y) := at' ⟨p.x + pad, p.y - pad - (sz : Rat) - (i : Rat) * lf * (sz : Rat) + ascPage⟩
      discard <| run [".c", "create", "text", num x, num y, "-anchor", "nw", "-angle", angle,
        "-text", l, "-font", font, "-fill", Marks.rgbHex c, "-tags", s!"{tags} ft"]
  | .ink ss w o c =>
    let wpx := max 1 ((w : Rat) * sl.vp.zoom)
    let stip := if s.stipple then stippleOf o else []
    for st in ss do
      match st with
      | [q] =>
        let (x, y) := at' q
        discard <| run ([".c", "create", "oval", num (x - wpx / 2), num (y - wpx / 2),
          num (x + wpx / 2), num (y + wpx / 2), "-fill", Marks.rgbHex c, "-outline", ""] ++ stip ++
          ["-tags", s!"{tags} ink"])
      | _ =>
        let coords := st.flatMap fun q => let (x, y) := at' q; [num x, num y]
        discard <| run ([".c", "create", "line"] ++ coords ++ ["-width", num wpx, "-fill",
          Marks.rgbHex c, "-capstyle", "round", "-joinstyle", "round"] ++ stip ++
          ["-tags", s!"{tags} ink"])
  | _ => pure ()

/-! ### The note icon and its leader line (task 16.4) -/

/-- The points of a glyph path (`Core.Write.Annots.GlyphSeg`, one subpath) for a Tk polygon
with `-smooth raw` (task 16.4): the first knot, then per segment two control points and the
next knot; a straight segment gets control points equal to its endpoints, and `close` adds
such a segment back to the start unless the path is there already. The list is closed (its
last point is its first), so Tk adds no segment of its own. -/
def glyphKnots (segs : List SafePdf.Core.Write.Annots.GlyphSeg) : List (Rat × Rat) :=
  let step (acc : Option (Rat × Rat) × (Rat × Rat) × Array (Rat × Rat))
      (g : SafePdf.Core.Write.Annots.GlyphSeg) :=
    let (start, cur, out) := acc
    match g with
    | .move x y => (some (x, y), (x, y), out.push (x, y))
    | .line x y => (start, (x, y), ((out.push cur).push (x, y)).push (x, y))
    | .curve x1 y1 x2 y2 x y => (start, (x, y), ((out.push (x1, y1)).push (x2, y2)).push (x, y))
    | .close =>
      match start with
      | some p => if p == cur then acc else (start, p, ((out.push cur).push p).push p)
      | none => acc
  (segs.foldl step (none, (0, 0), #[])).2.2.toList

-- The body: a start knot and eight segments, closed by its last curve; the fold: a start
-- knot, two lines and the closing line.
#guard (glyphKnots SafePdf.Core.Write.Annots.noteGlyph.body).length == 25 &&
  (glyphKnots SafePdf.Core.Write.Annots.noteGlyph.body).head? ==
    (glyphKnots SafePdf.Core.Write.Annots.noteGlyph.body).getLast?
#guard glyphKnots SafePdf.Core.Write.Annots.noteGlyph.fold ==
  [(19 / 2, 27 / 2), (19 / 2, 27 / 2), (19 / 2, 19 / 2), (19 / 2, 19 / 2),
   (19 / 2, 19 / 2), (27 / 2, 19 / 2), (27 / 2, 19 / 2), (27 / 2, 19 / 2), (19 / 2, 27 / 2),
   (19 / 2, 27 / 2)]
#guard glyphKnots [.move 0 0, .curve 1 2 3 4 5 6, .close] ==
  [(0, 0), (1, 2), (3, 4), (5, 6), (5, 6), (0, 0), (0, 0)]

/-- A colour component in `[0, 1]` as a byte (rounded). -/
def unitByte (v : Rat) : Nat := (v * 255 + 1 / 2).floor.toNat

/-- The note glyph's outline and line colour (`noteGlyph.ink`) as `#rrggbb`. -/
def noteInkHex : String :=
  let (r, g, b) := SafePdf.Core.Write.Annots.noteGlyph.ink
  Marks.rgbHex (unitByte r, unitByte g, unitByte b)

/-- The fill of a note's folded corner: its colour times `noteGlyph.foldShade` (as the saved
appearance's `noteIcon`). -/
def foldHex (c : Marks.Color) : String :=
  let k := SafePdf.Core.Write.Annots.noteGlyph.foldShade
  let sh (n : Nat) : Nat := ((n : Rat) * k).floor.toNat
  let (r, g, b) := c.rgb
  Marks.rgbHex (sh r, sh g, sh b)

#guard noteInkHex.toLower == "#3b3b44"
#guard foldHex .yellow == Marks.rgbHex (Marks.Color.yellow.rgb.1 * 3 / 4,
  Marks.Color.yellow.rgb.2.1 * 3 / 4, Marks.Color.yellow.rgb.2.2 * 3 / 4)

/-- `v` moved into `[lo, hi]`. -/
def clampTo (lo hi v : Rat) : Rat := max lo (min hi v)

/-- The ends of the dashed leader line of a moved note icon (task 16.2/16.4, `Mark.iconMoved`):
the point of the first quad `q` nearest to the icon box `ib`'s centre, and the point of `ib`
nearest to that one (so the line runs between the facing edges, and has length zero when
they touch). -/
def leaderEnds (q ib : Box) : Pt × Pt :=
  let c : Pt := ⟨(ib.llx + ib.urx) / 2, (ib.lly + ib.ury) / 2⟩
  let a : Pt := ⟨clampTo q.llx q.urx c.x, clampTo q.lly q.ury c.y⟩
  (a, ⟨clampTo ib.llx ib.urx a.x, clampTo ib.lly ib.ury a.y⟩)

-- An icon above and right of the quad: from the quad's upper-right corner to the icon's
-- lower-left one; an icon straight below: vertical, between the facing edges.
#guard leaderEnds ⟨100, 700, 160, 710⟩ ⟨200, 750, 214, 764⟩ == (⟨160, 710⟩, ⟨200, 750⟩)
#guard leaderEnds ⟨100, 700, 160, 710⟩ ⟨120, 600, 134, 614⟩ == (⟨127, 700⟩, ⟨127, 614⟩)

/-- The canvas point of page point `p` on the page of slot `sl`. -/
def Slot.pt (sl : Slot) (p : Pt) : Rat × Rat :=
  let (x, y, _, _) := sl.rect ⟨p.x, p.y, p.x, p.y⟩
  (x, y)

/-- Draws the note icon (task 16.4) in the page-space icon box `ib` on the page of slot `sl`
in colour `c`: `Core.Write.Annots.noteGlyph`, the geometry of the saved appearance, scaled
to the box (`noteSide` page units) and mapped point by point through the page transform, so
on a rotated page it turns with the page as the renderer turns the saved icon; drawn by
`::safepdf::noteIcon` with `-smooth raw` polygons (tags `tags note`). -/
def drawNoteIcon (sl : Slot) (ib : Box) (c : Marks.Color) (tags : String) : App Unit := do
  let g := SafePdf.Core.Write.Annots.noteGlyph
  let k := (ib.urx - ib.llx) / SafePdf.Core.Write.Annots.noteSide
  let at' (x y : Rat) : Rat × Rat := sl.pt ⟨ib.llx + x * k, ib.lly + y * k⟩
  let flat (ps : List (Rat × Rat)) : String :=
    " ".intercalate (ps.flatMap fun (x, y) => let (a, b) := at' x y; [num a, num b])
  let lines := g.lines.flatMap fun (a, b) => [a, b]
  let z := sl.vp.zoom * k
  discard <| run ["::safepdf::noteIcon", ".c", flat (glyphKnots g.body), flat (glyphKnots g.fold),
    flat lines, c.hex, foldHex c, noteInkHex, num (max 1 (g.outline * z)),
    num (max 1 (g.lineWidth * z)), s!"{tags} note"]

/-- Draws the canvas items of note `m` on the page of slot `sl` (tags `tags`): the dashed
quads it is anchored to, the dashed leader line from a moved icon to its first quad
(`Mark.iconMoved`, task 16.4), and, when `icon` is set, its icon (`drawNoteIcon`). -/
def drawNote (sl : Slot) (m : Marks.Mark) (tags : String) (icon : Bool) : App Unit := do
  let bx := sl.vp.box
  for q in m.quads do
    let (x0, y0, x1, y1) := sl.rect q
    discard <| run [".c", "create", "rectangle", toString x0.floor, toString y0.floor,
      toString x1.ceil, toString y1.ceil, "-outline", "#c99a00", "-dash", "4 2",
      "-width", "1", "-tags", tags]
  let ib? := m.iconBox bx
  if m.iconMoved then
    if let (some q, some ib) := (m.quads.head?, ib?) then
      let (a, b) := leaderEnds q ib
      let (ax, ay) := sl.pt a
      let (bx', by') := sl.pt b
      discard <| run [".c", "create", "line", num ax, num ay, num bx', num by', "-fill",
        "#c99a00", "-dash", "4 2", "-width", "1", "-tags", s!"{tags} leader"]
  if icon then
    if let some ib := ib? then drawNoteIcon sl ib m.color tags

/-- Draws the canvas items of the marks of the page of slot `sl` (tag `mark`, task 9.4): note
icons (`drawNote`, tag `note` and `mID`; a saved note's icon is drawn by the renderer, a
comment's by the viewer), the dashed quads a note is anchored to and its leader line, and the
outline of the selected mark (tag `marksel`). Highlight fills are pixels (`showPhoto`). `f` is
`markFacts s` (task 13.55: whether a mark is saved or a comment is a lookup, not a scan of the
store per mark). -/
def drawMarks (s : State) (f : Marks.MarkFacts) (sl : Slot) : App Unit := do
  let bx := sl.vp.box
  for m in visibleMarks s sl.place.page do
    let tags := s!"mark m{m.id}"
    if m.isNote then
      drawNote sl m tags (!f.isSaved m.id || f.isComment m)
    if (!f.isSaved m.id || (m.isFreeText && !s.paintsHelvetica)) &&
        (s.ftEdit.bind (·.id)) != some m.id then
      drawEditorMark s sl m tags
    if s.markSel == some m.id then
      let boxes := if m.isNote then (m.iconBox bx).toList
        else if m.isEditor then m.box.toList else m.quads
      for q in boxes do
        let (x0, y0, x1, y1) := sl.rect q
        discard <| run [".c", "create", "rectangle", toString (x0.floor - 2),
          toString (y0.floor - 2), toString (x1.ceil + 2), toString (y1.ceil + 2),
          "-outline", "#0060df", "-width", "2", "-tags", s!"{tags} marksel"]

/-- Draws the bubble (canvas items tagged `bub`, task 9.8; `Bubble`): after a text selection
(not while dragging) the float bubble with the Highlight and Add comment buttons (task 9.r4;
each button with a hover tooltip, `Bubble.Btn.tip`), on a selected highlight the
edit bubble (colour swatch and chevron, Comment, Delete) and, when open, its colour picker.
Placed by `Bubble.place` in canvas coordinates inside the scroll region, on the page of the
selection or the mark (task 9.3: any laid-out page), so it scrolls with the page; every redraw
(zoom, rotation, page change) places it again. Records what is drawn in `State.bubble` /
`State.pickerAt` for the clicks. -/
def drawBubble (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let selRects ← match s.sel with
    | some (p, a, b) =>
      match slotOf s p with
      | some sl =>
        if s.pressPt.isNone then
          match ← pageIndex st p with
          | .ok ix => pure ((Select.rangeBoxes ix.cells a b).map sl.rectR)
          | .error _ => pure []
        else pure []
      | none => pure []
    | none => pure []
  let mark := (s.markSel.bind s.marks.find?).filter (·.isHighlight)
  let markRects := (mark.bind fun m => (slotOf s m.page).map fun sl => m.quads.map sl.rectR).getD []
  let area : Bubble.Rect := ⟨0, 0, (s.regionW : Rat), (s.regionH : Rat)⟩
  -- A selected free text or drawing gets the editor bubble with Delete (task 9.9).
  let edRects := ((s.markSel.bind s.marks.find?).filter (·.isEditor)).bind (fun m =>
    (slotOf s m.page).bind fun sl => m.box.map fun b => [sl.rectR b]) |>.getD []
  let placed := if selRects.isEmpty && !edRects.isEmpty && s.ftEdit.isNone &&
      s.inkStroke.isNone then
      (Bubble.place edRects Bubble.Kind.editor.width Bubble.height area).map (.editor, ·)
    else (Bubble.kindFor (!selRects.isEmpty) (!markRects.isEmpty) s.ui).bind fun k =>
      (Bubble.place (if k == .float then selRects else markRects) k.width Bubble.height area).map
        (k, ·)
  let picker := match placed with
    | some (.edit, r) => if s.ui.picker then some (Bubble.pickerRect r area) else none
    | _ => none
  App.modifyRef st ({ · with bubble := placed, pickerAt := picker })
  let some (k, r) := placed | return
  let cy := (r.y0 + r.y1) / 2
  discard <| run ["::safepdf::bubBox", ".c", num r.x0, num r.y0, num r.x1, num r.y1,
    num (Bubble.height / 2), "bub"]
  for d in k.dividers do
    discard <| run ["::safepdf::bubDivider", ".c", num (r.x0 + d), num (r.y0 + 1),
      num (r.y1 - 1), "bub"]
  for (b, x0, x1) in k.layout do
    let tags := s!"bub b:{b.name}"
    let cx := r.x0 + (x0 + x1) / 2
    -- The button's area (white, under its icon) carries the hover tooltip (task 9.r4).
    discard <| run [".c", "create", "rectangle", num (r.x0 + x0), num (r.y0 + Bubble.pad),
      num (r.x0 + x1), num (r.y1 - Bubble.pad), "-fill", "white", "-outline", "", "-tags", tags]
    discard <| run [".c", "bind", s!"b:{b.name}", "<Enter>",
      s!"::safepdf::bubTip b:{b.name} \{{b.tip}}"]
    discard <| run [".c", "bind", s!"b:{b.name}", "<Leave>", "::safepdf::bubTipHide"]
    match b with
    | .color =>
      let hex := (mark.map (·.color.hex)).getD s.hlColor.hex
      discard <| run ["::safepdf::bubColor", ".c", num (r.x0 + x0), num cy, hex,
        if s.ui.picker then "1" else "0", tags]
    | .highlight => discard <| run ["::safepdf::bubIcon", ".c", "highlight", num cx, num cy, tags]
    | .comment => discard <| run ["::safepdf::bubIcon", ".c", "comment", num cx, num cy, tags]
    | .delete => discard <| run ["::safepdf::bubIcon", ".c", "trash", num cx, num cy, tags]
  if let some pr := picker then
    discard <| run ["::safepdf::bubBox", ".c", num pr.x0, num pr.y0, num pr.x1, num pr.y1, "6",
      "bub picker"]
    for (c, x, y) in Bubble.pickerSwatches pr do
      let cur := mark.any (·.color == c)
      discard <| run ["::safepdf::swatch", ".c", num x, num y, num Bubble.swatch, c.hex,
        if cur then "1" else "0", s!"bub picker c:{c.name}"]

/-- How the overlays of one kind are filled (task 10.10): the colour as six hex digits, the
alpha (0–255) of the translucent fill on Aqua and the X11 stipple fill's colour. -/
structure Tint where
  /-- Colour, six hex digits (no `#`). -/
  rgb : String
  /-- Opacity of the Aqua fill, 0–255. -/
  alpha : Nat
  deriving Repr, BEq

/-- The selection: macOS's accent blue at 35 % (over white ≈ `#b9cefa`). -/
def Tint.sel : Tint := ⟨"3874f2", 90⟩
/-- A search hit: yellow at 50 %. -/
def Tint.hit : Tint := ⟨"ffff00", 128⟩
/-- The current search hit: orange at 50 %. -/
def Tint.cur : Tint := ⟨"ffa500", 128⟩

/-- Two lower-case hex digits of `n mod 256`. -/
def hex2 (n : Nat) : String :=
  let d (k : Nat) : Char := "0123456789abcdef".toList.getD k '0'
  String.ofList [d (n % 256 / 16), d (n % 16)]

/-- The alpha suffix `::safepdf::tint` takes (two hex digits; Tk's `#RRGGBBAA`). -/
def Tint.alphaHex (t : Tint) : String := hex2 (min 255 t.alpha)

/-- The `-fill` colour of the X11 stipple fill. -/
def Tint.fill (t : Tint) : String := "#" ++ t.rgb

/-- Composite of a fill channel `f` at alpha `a` over a page channel `p` (what the canvas
shows; the smoke test's expectation). -/
def Tint.over (a f p : Nat) : Nat := (f * a + p * (255 - a) + 127) / 255

#guard Tint.sel.alphaHex == "5a" && Tint.hit.alphaHex == "80" && hex2 0 == "00" && hex2 255 == "ff"
#guard Tint.sel.fill == "#3874f2"
-- Over white the selection is a light blue; over black ink the ink stays dark.
#guard (Tint.over 90 0x38 255, Tint.over 90 0x74 255, Tint.over 90 0xf2 255) == (185, 206, 250)
#guard Tint.over 90 0xf2 0 < 90

/-- The slots that get overlays: the pages with a photo or tiles (task 16.12) and the current
page (task 9.3). -/
def overlaySlots (s : State) : List Slot :=
  s.slots.toList.filter fun sl =>
    sl.place.page == s.page || s.hasPhoto sl.place.page || s.hasTiles sl.place.page

/-- Redraws the overlays of the pages on screen (`overlaySlots`): the marks' canvas items
(`drawMarks`), all search hits (tag `hit`, the current one in orange), the selection (tag
`sel`) and the bubble (tag `bub`, `drawBubble`), in that stacking order. Hits are `Tint`
fills: stippled rectangles on X11, translucent photos on Aqua (task 10.10; photos no item shows
any more are deleted, `::safepdf::tintGc`). The selection is a translucent photo band per line
on both platforms (`Select.PageIndex.bands`, task 10.18). -/
def drawOverlay (st : IO.Ref State) : App Unit := do
  discard <| run [".c", "delete", "sel", "hit", "mark", "bub"]
  App.modifyRef st ({ · with bubble := none, pickerAt := none })
  let s ← App.getRef st
  if s.shown.isNone then return
  let slots := overlaySlots s
  let facts := markFacts s
  for sl in slots do drawMarks s facts sl
  -- X11: a stippled rectangle; Aqua (no stipples): a translucent photo (task 10.10).
  let rect (sl : Slot) (b : Box) (t : Tint) (tag : String) : App Unit := do
    let (x0, y0, x1, y1) := sl.rect b
    let c := [toString x0.floor, toString y0.floor, toString x1.ceil, toString y1.ceil]
    if s.stipple then
      discard <| run ([".c", "create", "rectangle"] ++ c ++
        ["-fill", t.fill, "-stipple", "gray50", "-outline", "", "-tags", tag])
    else discard <| run (["::safepdf::tint", ".c"] ++ c ++ [t.rgb, t.alphaHex, tag])
  if !s.query.isEmpty then
    for sl in slots do
      let pg := sl.place.page
      if let .ok ix ← pageIndex st pg then
        let hits := ix.hits s.query
        for i in [0:hits.size] do
          if let some (a, b) := hits[i]? then
            let t := if s.hit == some (pg, i) then Tint.cur else Tint.hit
            for b in Select.rangeBoxes ix.cells a b do rect sl b t "hit"
  -- The selection: one translucent band per line on both platforms (task 10.18,
  -- `Select.selBands`), edges rounded to the nearest pixel so that joined bands share a pixel
  -- edge (no gap, no doubly tinted overlap).
  if let some (p, a, b) := s.sel then
    if let some sl := slotOf s p then
      if let .ok ix ← pageIndex st p then
        for b in ix.bands a b do
          let (x0, y0, x1, y1) := sl.rect b
          let r (v : Rat) : String := toString (v + 1 / 2).floor
          discard <| run (["::safepdf::tint", ".c", r x0, r y0, r x1, r y1] ++
            [Tint.sel.rgb, Tint.sel.alphaHex, "sel"])
  discard <| run ["::safepdf::tintGc"]
  -- The free-text editor follows zoom, rotation and scrolling (task 9.9).
  if let some fe := s.ftEdit then
    if let some sl := slotOf s fe.page then
      let pad := SafePdf.Core.Write.Annots.ftPad
      let (x, y, _, _) := sl.rect ⟨fe.pos.x + pad, fe.pos.y - pad, fe.pos.x + pad, fe.pos.y - pad⟩
      discard <| run [".c", "coords", "ftedit", num x, num y]
      discard <| run ["::safepdf::ftConf",
        toString ((max 1 (((fe.size : Rat) * sl.vp.zoom + 1 / 2).floor.toNat))),
        Marks.rgbHex fe.rgb]
  drawBubble st

/-! ## Rendering -/

/- Task 13.16: the in-process page render (`renderPageP` before) is `Fallback.InProcess.render`,
reached only through `State.inproc` (the development build) and the smoke comparisons. -/

/-- The cache key of the page in slot `sl`. -/
def keyOf (s : State) (sl : Slot) : View.Key :=
  ⟨s.gen, sl.place.page, sl.vp.zoom, s.rot⟩

/-- The cached render result for the render key `key` (a page or a tile; marks it used). -/
def cachedR (st : IO.Ref State) (key : View.RenderKey) :
    App (Option (Except Error Clip.Image)) := do
  let (hit, cache) := (← App.getRef st).cache.find? key
  App.modifyRef st ({ · with cache })
  return hit

/-- The cached render result for page `key` (and marks it used). -/
def cached (st : IO.Ref State) (key : View.Key) : App (Option (Except Error Clip.Image)) :=
  cachedR st (.page key)


/-- Starts rendering `key`: queued for the document worker with priority `prio` when it can
render it (`workerFor`), else — only in the in-process fallback (`State.parsed`, task 13.14a:
the development build without a worker) — on a dedicated thread in this process (task 8.8: the
task only runs the pure renderer on the document (`State.view`, else the local parse) and the
substitute fonts; it never touches Tk or the state). Without either the page shows an error.
Returns the task and the worker request id. -/
def renderTask (st : IO.Ref State) (doc : Opened) (key : View.Key) (prio : Nat) :
    App (Task RenderOut × Task Bool × Option Nat) := do
  if let some (ses, src) ← workerFor st doc then
    let (id, t) ← ses.submit src
      (.render key.page key.zoom (Worker.rotationToNat key.rot) (← App.getRef st).oc) prio
    return (t.map (sync := true) (outOfReply ses.cfg.deadlineMs),
      t.map (sync := true) incompleteOfReply, some id)
  let s ← App.getRef st
  let (some here, some ops) := (s.parsed, s.inproc)
    | return (.pure (some (.error (workerErr "no document worker"), 0)), .pure false, none)
  let d := s.view.getD here
  let subst := s.subst
  let oc := s.oc
  let task ← App.asTask (dedicated := true) do
    let t0 ← App.monoNanosNow
    let r ← App.lazy fun _ => ops.render limits d key.page key.zoom key.rot subst oc
    let t1 ← App.monoNanosNow
    return (r, t1 - t0)
  let out : Except IO.Error (Except Error SafePdf.Core.Raster.Glyph.PageRender × Nat) → RenderOut
    | .ok (r, ns) => some (r.map (·.image), ns)
    | .error e => some (.error (.malformed 0 s!"render failed: {e}"), 0)
  let inc : Except IO.Error (Except Error SafePdf.Core.Raster.Glyph.PageRender × Nat) → Bool
    | .ok (.ok r, _) => r.exceeded
    | _ => false
  return (task.map (sync := true) out, task.map (sync := true) inc, none)

/-- Starts rendering `key` (`renderTask`, priority `prio`: 0 for the page that must be shown
now), unless a render of it is already running. -/
def submit (st : IO.Ref State) (doc : Opened) (key : View.Key) (prio : Nat := 1) : App Unit := do
  let s ← App.getRef st
  if s.jobs.any (·.key == key) then return
  -- Task 12.3: the image's bytes are reserved before dispatch; without room the page waits
  -- (`poll` asks again after a release); an image larger than the pool is refused.
  let (w, h) := keyPixels doc key
  let ticket ← match ← admit st (.page w h) with
    | .reserved t _ _ => pure t
    | .wait =>
      App.modifyRef st ({ · with budgetWait := true })
      return
    | .refuse =>
      App.modifyRef st fun s => { s with cache := s.cache.insert (.page key) (.error (.limitExceeded .imagePixels)) }
      return
  let start ← App.monoNanosNow
  let preview := (← App.getRef st).preview.isSome
  let (task, incomplete, id) ← renderTask st doc key prio
  App.modifyRef st fun s => { s with jobs := s.jobs.push { key, start, task, id, ticket := some ticket,
                                                           incomplete, preview } }
  -- Task 12.2d: with the worker, a page in view also gets its links asked for (after the
  -- renders of its priority), so that pointer motion finds them without waiting; the current
  -- page (priority 0) its text index too.
  if id.isSome && prio ≤ 1 then
    if let some (ses, src) ← workerForText st doc then
      let s ← App.getRef st
      if !(s.links[key.page]?.any (·.isSome)) then
        discard <| sideJob st ses src true key.page 1 (optional := true)
      if prio == 0 && !(s.texts[key.page]?.any (·.isSome)) then
        discard <| sideJob st ses src false key.page 1 (optional := true)

/-- Whether a render of `key` is running. -/
def State.running (s : State) (key : View.Key) : Bool :=
  s.jobs.any (·.key == key)

/-- Raises the worker render of `key`, if one is queued, to priority `prio` (task 12.2c: a
neighbour that became the current page). -/
def raiseJob (st : IO.Ref State) (key : View.Key) (prio : Nat) : App Unit := do
  let s ← App.getRef st
  for j in s.jobs do
    if j.key == key then
      if let (some id, some ses) := (j.id, s.sessionOf j.preview) then ses.raise id prio

/-- Takes the finished job `j` out of `jobs` and returns its result and render time; the
result goes into the cache when it is for the open document. A cancelled worker render
(task 12.2c) gives `none` and counts as a dropped stale result. -/
def finish (st : IO.Ref State) (j : Job) : App RenderOut := do
  releaseTicket st j.ticket
  App.modifyRef st fun s => { s with jobs := s.jobs.filter (·.key != j.key) }
  match j.task.get with
  | none =>
    App.modifyRef st fun s => { s with staleDropped := s.staleDropped + 1,
                                       cancelledRenders := s.cancelledRenders + 1 }
    return none
  | some (r, ns) =>
    if j.key.gen == (← App.getRef st).gen then
      let w := if j.id.isSome then 1 else 0
      -- Task 13.4d: a partial page is a successful page with the flag set (no retry).
      if let .ok _ := r then
        if j.incomplete.get then
          App.modifyRef st fun s =>
            let ks := (s.partialKeys.filter (· != j.key)).push j.key
            { s with partialKeys :=
                if ks.size > partialKeysMax then ks.extract (ks.size - partialKeysMax) ks.size
                else ks }
      App.modifyRef st fun s => { s with cache := s.cache.insert (.page j.key) r, renderNs := s.renderNs + ns,
                                         renders := s.renders + 1, workerRenders := s.workerRenders + w,
                                         workerNs := s.workerNs + w * ns }
    return some (r, ns)

/-- Cancels the worker renders whose result would be dropped (task 12.2c): pages of another
document generation or now laid out at another zoom or rotation (or tiled, task 16.12), tiles
of another layout, thumbnails of another generation or rotation. Queued ones are dropped; a
running one is killed after `Worker.ClientApp.SessionConfig.preemptMs`. Tiles the view no
longer keeps are cancelled by `tileView`. -/
def cancelStale (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let staleKey (k : View.Key) : Bool := k.gen != s.gen || (match slotOf s k.page with
    | some sl => keyOf s sl != k
    | none => false)
  for j in s.jobs do
    if let (some id, some ses) := (j.id, s.sessionOf j.preview) then
      if staleKey j.key || s.isTiled j.key.page then ses.cancel id
  for j in s.tileJobs do
    if let (some id, some ses) := (j.id, s.sessionOf j.preview) then
      if staleKey j.key.key || !s.isTiled j.key.key.page then ses.cancel id
  for j in s.thJobs do
    if let (some id, some ses) := (j.id, s.sessionOf j.preview) then
      if j.key.gen != s.gen || j.key.rot != s.rot then ses.cancel id

/-! ## Live photos (task 12.3b, `Budget.Pool.admitPhoto`) -/

/-- Releases the photo reservation of Tk image `name`; whether it held one. -/
def photoUnreserve (st : IO.Ref State) (name : String) : App Bool := do
  match (← App.getRef st).photoTix.find? (·.1 == name) with
  | some (_, t) =>
    App.modifyRef st fun s => { s with photoPool := s.photoPool.release t,
                                       photoTix := s.photoTix.filter (·.1 != name) }
    return true
  | none => return false

/-- Reserves `bytes` for Tk image `name` in the photo pool (`Budget.Pool.admitPhoto`, after
releasing `name`'s own reservation), evicting from `cands` (photo names, in eviction order)
as needed: the names whose reservations were released for it (the caller deletes those
photos), or `none` when it does not fit (nothing else is released). -/
def photoAdmit (st : IO.Ref State) (name : String) (bytes : Nat) (thumb : Bool)
    (cands : List String) : App (Option (List String)) := do
  discard <| photoUnreserve st name
  let s ← App.getRef st
  let tix := cands.filterMap fun n => (s.photoTix.find? (·.1 == n)).map (·.2)
  match s.photoPool.admitPhoto Budget.ceilings bytes thumb tix with
  | some (es, t, q) =>
    let names := es.filterMap fun e => (s.photoTix.find? (·.2 == e)).map (·.1)
    let tix := (s.photoTix.filter (fun x => !names.contains x.1)).push (name, t)
    App.modifyRef st fun s => { s with photoPool := q, photoTix := tix,
                                       photoPeak := max s.photoPeak q.used,
                                       photoEvicted := s.photoEvicted + names.length }
    return some names
  | none => return none

-- The kept thumbnails are those `Budget.thumbs_fit_reserve` counts (98 px wide).
#guard Sidebar.thumbBudget ≤ Budget.ceilings.thumbsKept && Sidebar.thumbW == 98

/-- The prefix of the message a page in view shows when its photo was refused. -/
def photoRefusal : String := "not shown"

/-- The pages in view now (`View.visiblePages` of the canvas's view band). -/
def inView (s : State) : App (List Nat) := do
  let some (a, b) := viewFracs (← run [".c", "yview"]) | return [s.page]
  let px (f : Rat) : Nat := (f * (s.regionH : Rat) + 1 / 2).floor.toNat
  return View.visiblePages s.places (px a) (px b)

/-- Removes page `p`'s photo and its canvas items without asking for the deferred pages
again (`dropPhoto`). -/
def dropPhotoOnly (st : IO.Ref State) (p : Nat) : App Unit := do
  discard <| run [".c", "delete", s!"w{p}"]
  if (← App.getRef st).hasPhoto p then
    try discard <| run ["image", "delete", photoOf p] catch _ => pure ()
    discard <| run [".c", "delete", s!"p{p}", s!"e{p}"]
    App.modifyRef st fun s => { s with photos := s.photos.filter (·.1 != p) }

/-- Removes page `p`'s photo and its canvas items (task 9.3: pages that left the view) and
releases its reservation (task 12.3b). A release may make room: the deferred neighbours and
the pages in view whose photo was refused are asked for again (their refusal messages go). -/
def dropPhoto (st : IO.Ref State) (p : Nat) : App Unit := do
  dropPhotoOnly st p
  if ← photoUnreserve st (photoOf p) then
    let ds := (← App.getRef st).photoDeferred
    App.modifyRef st ({ · with photoDeferred := [] })
    for q in ds do
      if (← App.getRef st).photos.any fun (r, x) => r == q && (match x with
          | .error m => m.startsWith photoRefusal
          | .ok _ => false) then
        dropPhotoOnly st q

/-! ### Tiles on the canvas (task 16.12) -/

/-- Name of the Tk photo of tile `k` (`::safepdf::tP_C_R`; one layout has one zoom per page,
and a new layout deletes every tile, `clearTiles`). -/
def tilePhoto (k : TileKey) : String := s!"::safepdf::t{k.key.page}_{k.col}_{k.row}"

/-- The canvas tag of tile `k`'s item (`tP_C_R`); its items also carry `tile` and `pP`. -/
def tileTag (k : TileKey) : String := s!"t{k.key.page}_{k.col}_{k.row}"

/-- Removes tile `k` from the canvas — its items, its photo and its entry — without releasing
its reservation (already released when it was evicted, `photoAdmit`). -/
def dropTileOnly (st : IO.Ref State) (k : TileKey) : App Unit := do
  let s ← App.getRef st
  if let some ts := s.tiles.find? (·.key == k) then
    discard <| run [".c", "delete", tileTag k]
    if let .ok _ := ts.res then
      try discard <| run ["image", "delete", tilePhoto k] catch _ => pure ()
    App.modifyRef st fun s => { s with tiles := s.tiles.filter (·.key != k) }

/-- Removes tile `k` from the canvas and releases its photo reservation (a tile the view no
longer keeps). -/
def dropTile (st : IO.Ref State) (k : TileKey) : App Unit := do
  dropTileOnly st k
  discard <| photoUnreserve st (tilePhoto k)

/-- Cancels the tile render `j` while it is still queued for the document worker. A tile the
worker already runs is left to finish (its result goes to the cache): a tile takes
milliseconds once its page is prepared, and cancelling a running request kills the worker
after `preemptMs` — with the prepared page the next tiles of the view need. Renders of another
zoom, rotation or document are cancelled outright by `cancelStale`. -/
def cancelQueuedTile (ses : Worker.ClientApp.Session) (j : TileJob) : App Unit := do
  let some id := j.id | return
  if (← App.getRef ses.state).queue.any (·.id == id) then ses.cancel id

/-- Removes every tile from the canvas and releases their reservations; the queued renders are
cancelled (`cancelQueuedTile`; a new layout, Close). Results still go to the cache when they
are for the open document (`finishTile`). -/
def clearTiles (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  for ts in s.tiles do dropTile st ts.key
  discard <| run [".c", "delete", "tile"]
  for j in s.tileJobs do
    if let some ses := s.sessionOf j.preview then cancelQueuedTile ses j
  App.modifyRef st ({ · with tiles := #[], tileWant := [], tileT0 := none })

/-- Removes every page photo, tile and page item from the canvas (task 9.3) and releases their
reservations. -/
def clearPages (st : IO.Ref State) : App Unit := do
  for (p, _) in (← App.getRef st).photos do
    try discard <| run ["image", "delete", photoOf p] catch _ => pure ()
    discard <| photoUnreserve st (photoOf p)
  clearTiles st
  discard <| run [".c", "delete", "pageframe", "pimg", "perr", "pwait", "ppart"]
  App.modifyRef st ({ · with photos := #[], photoDeferred := [] })

/-- Draws the layout on the canvas (task 9.3): a white page frame with a 1 px grey border per
slot (tags `pageframe fN`; the placeholder until the page's photo arrives) and the scroll
region. -/
def buildCanvas (st : IO.Ref State) : App Unit := do
  clearPages st
  let s ← App.getRef st
  for sl in s.slots do
    let pl := sl.place
    discard <| run [".c", "create", "rectangle", toString (pl.x - 1), toString (pl.y - 1),
      toString (pl.x + pl.w), toString (pl.y + pl.h), "-outline", "#c8c8d0", "-fill", "white",
      "-width", "1", "-tags", s!"pageframe f{pl.page}"]
  discard <| run [".c", "configure", "-scrollregion", s!"0 0 {s.regionW} {s.regionH}"]

/-- Shows a render result in slot `sl`: the image (with the page's marks multiplied in,
`Marks.composite`) in the page's photo `::safepdf::pgN` on canvas item `pimg pN`, created
below the overlays; or the error, as text in the page frame (tag `perr eN`). -/
def showPhoto (st : IO.Ref State) (sl : Slot) (res : Except Error Clip.Image) : App Unit := do
  let p := sl.place.page
  discard <| run [".c", "delete", s!"w{p}"]
  let s ← App.getRef st
  match res with
  | .ok img =>
    -- Task 12.3b: the photo's bytes are reserved in the photo pool first. A page in view may
    -- evict the photos of pages not in view (farthest from the current page first); a
    -- neighbour may not, and waits (deferred) instead; a page in view that still does not fit
    -- shows a message.
    let vis ← inView s
    let visible := p == s.page || vis.contains p
    let dist (q : Nat) : Nat := if q ≥ s.page then q - s.page else s.page - q
    let cands : List Nat := if !visible then [] else
      ((s.photos.toList.map (·.1)).filter fun q => q != p && q != s.page && !vis.contains q)
        |>.mergeSort fun a b => dist a ≥ dist b
    let bytes := Budget.photoBytes img.w img.h
    -- Task 16.12: a page in view may also evict ring tiles (tiles outside the visible band).
    let ring : List TileKey := if !visible then [] else
      (s.tiles.toList.filter fun t => !t.visible && t.res.toBool).map (·.key)
    match ← photoAdmit st (photoOf p) bytes false (cands.map photoOf ++ ring.map tilePhoto) with
    | none =>
      App.modifyRef st fun s => { s with photoRefused := s.photoRefused + 1,
                                         photoDeferred := p :: s.photoDeferred.filter (· != p) }
      dropPhotoOnly st p
      if visible then
        let pl := sl.place
        let s ← App.getRef st
        let msg := s!"{photoRefusal}: its image ({img.w}x{img.h} px) needs {bytes / 1048576} MiB \
          and the page images in view already hold {s.photoPool.used / 1048576} of the \
          {s.photoPool.ceiling / 1048576} MiB for page images; zoom out or scroll"
        discard <| run [".c", "create", "text", toString (pl.x + pl.w / 2),
          toString (pl.y + pl.h / 2), "-text", s!"page {p + 1}: {msg}", "-width",
          toString (max 40 (pl.w - 20)), "-fill", "#5b5b66", "-justify", "center",
          "-tags", s!"perr e{p}"]
        discard <| run [".c", "lower", s!"e{p}"]
        discard <| run [".c", "lower", "pageframe"]
        App.modifyRef st fun s => { s with photos := s.photos.push (p, .error msg) }
      return
    | some evicted =>
      for q in cands do
        if evicted.contains (photoOf q) then dropPhotoOnly st q
      for k in ring do
        if evicted.contains (tilePhoto k) then dropTileOnly st k
    let s ← App.getRef st
    if !s.hasPhoto p then
      discard <| run ["image", "create", "photo", photoOf p]
      discard <| run [".c", "create", "image", toString sl.place.x, toString sl.place.y,
        "-anchor", "nw", "-image", photoOf p, "-tags", s!"pimg p{p}"]
      discard <| run [".c", "lower", s!"p{p}"]
      discard <| run [".c", "lower", "pageframe"]
    photoPut (photoOf p) img.w.toUInt32 img.h.toUInt32
      (Marks.composite sl.vp.zoom sl.vp.rot sl.vp.box img.w img.h img.data (drawnMarks s p))
    -- Task 13.4d: a partial page carries a small note in its top-left corner (tags `ppart eN`,
    -- removed with the photo); the status line says the same (`showStatus`).
    discard <| run [".c", "delete", s!"e{p}"]
    if s.partialKeys.contains (keyOf s sl) then
      discard <| run [".c", "create", "text", toString (sl.place.x + 6), toString (sl.place.y + 4),
        "-anchor", "nw", "-text", partialText, "-fill", "#9a3412", "-font", "::safepdf::fBar",
        "-tags", s!"ppart e{p}"]
    App.modifyRef st fun s => { s with photos := (s.photos.filter (·.1 != p)).push (p, .ok img) }
  | .error e =>
    dropPhoto st p
    let pl := sl.place
    discard <| run [".c", "create", "text", toString (pl.x + pl.w / 2), toString (pl.y + pl.h / 2),
      "-text", s!"page {p + 1}: cannot render: {pageErr e}", "-width",
      toString (max 40 (pl.w - 20)), "-fill", "#5b5b66", "-justify", "center",
      "-tags", s!"perr e{p}"]
    discard <| run [".c", "lower", s!"e{p}"]
    discard <| run [".c", "lower", "pageframe"]
    App.modifyRef st fun s => { s with photos := (s.photos.filter (·.1 != p)).push (p, .error (pageErr e)) }

/-- The placeholder of a page whose render is pending (task 8.8, after PDF.js's loading
state): its white frame (`buildCanvas`) with a small grey "Rendering…" in the middle (tag
`pwait wN`, removed by `showPhoto`). -/
def showWaiting (sl : Slot) : App Unit := do
  let pl := sl.place
  if (← run [".c", "find", "withtag", s!"w{pl.page}"]).isEmpty then
    discard <| run [".c", "create", "text", toString (pl.x + pl.w / 2), toString (pl.y + pl.h / 2),
      "-text", "Rendering…", "-fill", "#5b5b66", "-font", "::safepdf::fBar",
      "-tags", s!"pwait w{pl.page}"]
    discard <| run [".c", "lower", s!"w{pl.page}"]
    discard <| run [".c", "lower", "pageframe"]

/-- Makes `sl` the current page's slot: `shown` and the mirrored position, zoom and rotation
(`imgX`, `imgY`, `shownZoom`, `shownRot`). -/
def setMirror (st : IO.Ref State) (sl : Slot) : App Unit :=
  App.modifyRef st fun s =>
    let k : View.Key := ⟨s.gen, sl.place.page, sl.vp.zoom, s.rot⟩
    { s with shown := some k, imgX := sl.place.x, imgY := sl.place.y, shownZoom := sl.vp.zoom,
             shownRot := sl.vp.rot }

/-- The status line `full` of the page with render key `key` under the last search's note
(task 13.68, `State.findNote`, already dropped by `showStatus` when it belongs to another page
or generation or the search is closed). A redraw that changes nothing the status reports
beyond how the image was obtained (the same key, `quiet`: no notes, no error) keeps the search
text alone, as the search left it; otherwise the full status with the search text appended.
So a render finishing late, or the page coming back from the cache, never hides the search
result. -/
def findStatusText (note : Option (View.Key × String)) (key : View.Key) (quiet : Bool)
    (full : String) : String :=
  match note with
  | some (k, t) => if quiet && k == key then t else s!"{full}; {t}"
  | none => full

-- The same page redrawn: the search text alone; zoomed (another key) or with a note: appended.
#guard findStatusText (some (default, "\"q\": hit 1/2 on page 1")) default true "F, from cache" ==
  "\"q\": hit 1/2 on page 1"
#guard findStatusText (some ({ (default : View.Key) with zoom := 2 }, "\"q\": not found")) default
  true "F, 200%" == "F, 200%; \"q\": not found"
#guard findStatusText (some (default, "\"q\": not found")) default false "F; cropped" ==
  "F; cropped; \"q\": not found"
#guard findStatusText none default true "F" == "F"

/-- The status line for the current page: file, page, zoom, rotation, image size, `how` it
was obtained (render time, "from cache", "rendering…"; for a tiled page what its tiles are
doing, task 16.12), notes (partial page, cropped), the view mode (task 9.3); or the page's
render error. Task 16.12 (Decisions 16.8 (g)): the zoom shown is the real one — the "zoom
limited" note is gone. An open search's result is kept (`findStatusText`, task 13.68). -/
def showStatus (st : IO.Ref State) (how : String) : App Unit := do
  let s ← App.getRef st
  let some path := s.path | return
  let some sl := slotOf s s.page | return
  let vp := sl.vp
  let page := Links.pageText s.labels s.page s.pageCount
  let r : Option (Except String Clip.Image) := (s.photos.find? (·.1 == s.page)).map (·.2)
  let key := keyOf s sl
  -- Task 13.68: a search note of another page or generation is dropped.
  if let some (k, _) := s.findNote then
    if s.query.isEmpty || k.gen != s.gen || k.page != s.page then
      App.modifyRef st ({ · with findNote := none })
  let s ← App.getRef st
  match r with
  | some (.error e) =>
    setStatus (findStatusText s.findNote key false s!"{path}: {page}: cannot render: {e}")
  | r =>
    let (w, h) := match r with
      | some (.ok img) => (img.w, img.h)
      | _ => (sl.place.w, sl.place.h)
    let how := if r.isSome || vp.tiled then how else "rendering..."
    let pct := match s.zoomSel.mode with
      | some (.scale p) => p
      | _ => View.zoomPct vp.zoom s.scaling
    let notes := (if s.partialKeys.contains (keyOf s sl) then s!"; {partialText}" else "") ++
      (if vp.cropped then s!"; cropped to {limits.maxPageSide} px per side" else "")
    setStatus <| findStatusText s.findNote key notes.isEmpty s!"{path}: {page}, {pct}% \
      ({modeName s.zoomSel}), rotation {View.rotDeg s.rot}, {w}x{h} px, {how}{notes}{modeNote s}{s.openNote}"

/-- Shows the current page in the toolbar's page field (`Toolbar.entryText`: the number, or
the label when the document has labels) and the "of N" label next to it (task 9.7). -/
def showPageField (s : State) : App Unit := do
  discard <| run ["::safepdf::setPage", Toolbar.entryText s.labels s.page,
    Toolbar.ofText s.labels s.page s.pageCount, "1"]

/-- Makes `p` the current page without moving the view (task 9.3: the page under the window
centre while scrolling in the vertical modes): title, page field, status line. -/
def setCurrent (st : IO.Ref State) (p : Nat) : App Unit := do
  let s ← App.getRef st
  let some sl := slotOf s p | return
  App.modifyRef st ({ · with page := p, hover := none })
  setMirror st sl
  let s ← App.getRef st
  setTitle s.title
  App.modifyRef st ({ · with titleShown := s.title })
  showPageField s
  showStatus st "shown"

/-- The visible band of the view: top, bottom, left and right in scroll-region pixels. -/
def viewBand (s : State) : App (Option (Nat × Nat × Nat × Nat)) := do
  let some (a, b) := viewFracs (← run [".c", "yview"]) | return none
  let some (xa, xb) := viewFracs (← run [".c", "xview"]) | return none
  let px (f : Rat) (r : Nat) : Nat := (f * (r : Rat) + 1 / 2).floor.toNat
  return some (px a s.regionH, px b s.regionH, px xa s.regionW, px xb s.regionW)

/-! ## Deep zoom: the tiles of the view (task 16.12, issue #38; Decisions 16.8)

A tiled page (`ViewParams.tiled`: its whole image would exceed `Budget.Ceilings.pagePixels`)
is laid out at the real zoom and never rendered whole. Its white frame (`buildCanvas`) shows
while its tiles arrive (Decisions 16.8 (c): a Tk photo cannot be scaled without a full-size
copy, so there is no backdrop). `tileView` decides, after every view change, which tiles the
view keeps (`View.viewTiles`: the visible band of every tiled page in view, the current page
first, then the one-tile rings, within the photo budget of the **whole view**), drops the
others and starts their renders through the document worker's region requests; `pollTiles`
shows the results. Tiles live in the render cache (`View.RenderKey.tile`) and in the photo
pool (`photoAdmit`); their highlights are multiplied in per tile (`Marks.compositeAt`), and
everything drawn from page coordinates (selection, hits, notes, links) follows the real zoom
unchanged. -/

/-- Schedules a `poll` event while renders (pages, thumbnails, tiles) are running (task 8.8). -/
def ensurePoll (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if (!s.jobs.isEmpty || !s.thJobs.isEmpty || !s.tileJobs.isEmpty || s.budgetWait) &&
      !s.pollQueued then
    App.modifyRef st ({ · with pollQueued := true })
    discard <| run ["after", toString pollMs, "::safepdf::emit poll"]

/-- Most tile renders in flight at once (task 16.12): the document worker answers one request
at a time, so a few queued keep it busy while the view can still move away from them; without
a worker each runs on its own thread here, so fewer. -/
def maxTileJobs (worker : Bool) : Nat := if worker then 8 else 2

/-- The tiled pages in the view band `(top, bottom, left, right)` (scroll-region pixels, as
`viewBand`), the current page first: each with its image size and its band
(`View.pageBand`), when the band meets it. -/
def tiledInView (s : State) (band : Nat × Nat × Nat × Nat) : List View.TiledPage :=
  let (top, bot, left, right) := band
  let tps := s.slots.toList.filterMap fun sl =>
    if !sl.vp.tiled then none
    else
      let pl := sl.place
      let tp : View.TiledPage :=
        ⟨pl.page, pl.w, pl.h, View.pageBand pl left top (right - left) (bot - top)⟩
      if tp.visibleCount > 0 then some tp else none
  tps.filter (·.page == s.page) ++ tps.filter (·.page != s.page)

/-- **The photo budget of the view's tiles** (`View.viewTiles`' budget): the page photos' room
of the photo pool (`photoPoolBytes` less `thumbReserve`) less the reservations that stay — the
thumbnails' and the photos of the pages in view `vis` (and the current page). Tiles and photos
of pages out of view may be evicted for tiles, so they do not count. -/
def tileBudget (s : State) (vis : List Nat) : Nat :=
  let limit := s.photoPool.ceiling - Budget.ceilings.thumbReserve
  let evictable (n : String) : Bool :=
    s.tiles.any (tilePhoto ·.key == n) ||
      s.photos.any fun (p, _) => photoOf p == n && !vis.contains p && p != s.page
  limit - s.photoTix.foldl (fun a (n, t) => if evictable n then a else a + t.bytes) 0

/-- The key of tile `t` of the page in slot `sl`. -/
def tileKeyOf (s : State) (sl : Slot) (t : View.Tile) : TileKey := ⟨keyOf s sl, t.col, t.row⟩

/-- The tiles the view keeps (`State.tileWant`) that are not on the canvas yet: only those in
the visible band when `visibleOnly`, only page `page`'s when given. -/
def State.tilesMissing (s : State) (visibleOnly : Bool) (page : Option Nat := none) :
    List TileKey :=
  (s.tileWant.filter fun (k, _, v) => (v || !visibleOnly) && page.all (· == k.key.page) &&
    !s.tiles.any (·.key == k)).map (·.1)

/-- Starts rendering tile `k` (its rectangle `t`, priority `prio`): a region request to the
document worker (`Worker.ClientApp.Session.submitRegion`; a window the protocol refuses gives
an error at once), else (the development build without a worker, `State.inproc`) the
fallback's `renderRegion` on a dedicated thread here, with the substitute fonts and the layers
state of the pages (`renderTask`). -/
def tileTask (st : IO.Ref State) (doc : Opened) (k : TileKey) (t : View.Tile) (prio : Nat) :
    App (Task RenderOut × Option Nat) := do
  let s ← App.getRef st
  if let some (ses, src) ← workerFor st doc then
    match ← ses.submitRegion src k.key.page k.key.zoom (Worker.rotationToNat k.key.rot) s.oc
        t.x t.y t.w t.h prio with
    | some (id, task) => return (task.map (sync := true) (outOfReply ses.cfg.deadlineMs), some id)
    | none =>
      return (Task.pure (some (.error (workerErr "the tile's window was refused"), 0)), none)
  let (some here, some ops) := (s.parsed, s.inproc)
    | return (Task.pure (some (.error (workerErr "no document worker"), 0)), none)
  let d := s.view.getD here
  let subst := s.subst
  let oc := s.oc
  let task ← App.asTask (dedicated := true) do
    let t0 ← App.monoNanosNow
    let r ← App.lazy fun _ =>
      ops.renderRegion limits d k.key.page k.key.zoom k.key.rot subst oc (t.x, t.y, t.w, t.h)
    let t1 ← App.monoNanosNow
    return (r, t1 - t0)
  let out : Except IO.Error (Except Error Clip.Image × Nat) → RenderOut
    | .ok v => some v
    | .error e => some (.error (.malformed 0 s!"render failed: {e}"), 0)
  return (task.map (sync := true) out, none)

/-- Starts rendering tile `k` unless it is running (`tileTask`), after reserving its work in
the pool (`Worker.ClientApp.regionOp`: never refused, `region_fits_pool`); without room it
waits (`budgetWait`: `poll` asks again after a release). Whether it started. -/
def submitTile (st : IO.Ref State) (doc : Opened) (k : TileKey) (t : View.Tile) (prio : Nat) :
    App Bool := do
  let s ← App.getRef st
  if s.tileJobs.any (·.key == k) then return false
  let ticket ← match ← admit st (Worker.ClientApp.regionOp t.w t.h) with
    | .reserved tk _ _ => pure tk
    | .wait =>
      App.modifyRef st ({ · with budgetWait := true })
      return false
    | .refuse =>
      App.modifyRef st fun s =>
        { s with cache := s.cache.insert k.render (.error (.limitExceeded .imagePixels)) }
      return false
  let start ← App.monoNanosNow
  let preview := (← App.getRef st).preview.isSome
  let (task, id) ← tileTask st doc k t prio
  App.modifyRef st fun s =>
    { s with tileJobs := s.tileJobs.push ⟨k, t, start, task, id, some ticket, preview⟩ }
  return true

/-- Takes the finished tile job `j` out of `tileJobs` (releasing its work reservation) and
returns its result; the result goes into the render cache when it is for the open document. A
cancelled worker request gives `none`. -/
def finishTile (st : IO.Ref State) (j : TileJob) : App RenderOut := do
  releaseTicket st j.ticket
  App.modifyRef st fun s => { s with tileJobs := s.tileJobs.filter (·.key != j.key) }
  match j.task.get with
  | none =>
    App.modifyRef st fun s => { s with tilesCancelled := s.tilesCancelled + 1 }
    return none
  | some (r, ns) =>
    if j.key.key.gen == (← App.getRef st).gen then
      App.modifyRef st fun s => { s with cache := s.cache.insert j.key.render r,
                                         tileRenders := s.tileRenders + 1, tileNs := s.tileNs + ns }
    return some (r, ns)

/-- **Shows tile `k`** (rectangle `t`, in the visible band when `visible`) of the page in slot
`sl`: the image, with the page's highlights multiplied in at the tile's offset
(`Marks.compositeAt`: the same pixels as on the whole page), in photo `tilePhoto k` on canvas
item `tile pP tP_C_R` at the tile's place, just above the page frame and below the overlays.
The photo is reserved first (`photoAdmit`), evicting tiles the view no longer keeps and the
photos of pages out of view (`vis`: the pages in view); a tile that still does not fit is
recorded without a photo (counted in `photoRefused`). An error is written into the tile's
rectangle. -/
def showTile (st : IO.Ref State) (sl : Slot) (k : TileKey) (t : View.Tile) (visible : Bool)
    (res : Except Error Clip.Image) (vis : List Nat) : App Unit := do
  let p := sl.place.page
  let s ← App.getRef st
  if s.tiles.any (·.key == k) then return
  let x := sl.place.x + t.x
  let y := sl.place.y + t.y
  match res with
  | .ok img =>
    let cands := (s.photos.toList.map (·.1)).filter fun q => q != s.page && !vis.contains q
    let stale := (s.tiles.toList.filter fun u => !s.tileWant.any (·.1 == u.key)).map (·.key)
    match ← photoAdmit st (tilePhoto k) (Budget.photoBytes img.w img.h) false
        (stale.map tilePhoto ++ cands.map photoOf) with
    | none =>
      App.modifyRef st fun s => { s with photoRefused := s.photoRefused + 1,
                                         tiles := s.tiles.push ⟨k, t, .error photoRefusal, visible⟩ }
    | some evicted =>
      for u in stale do
        if evicted.contains (tilePhoto u) then dropTileOnly st u
      for q in cands do
        if evicted.contains (photoOf q) then dropPhotoOnly st q
      discard <| run ["image", "create", "photo", tilePhoto k]
      discard <| run [".c", "create", "image", toString x, toString y, "-anchor", "nw",
        "-image", tilePhoto k, "-tags", s!"tile p{p} {tileTag k}"]
      discard <| run [".c", "lower", tileTag k]
      discard <| run [".c", "lower", "pageframe"]
      let s ← App.getRef st
      photoPut (tilePhoto k) img.w.toUInt32 img.h.toUInt32
        (Marks.compositeAt sl.vp.zoom sl.vp.rot sl.vp.box t.x t.y img.w img.h img.data
          (drawnMarks s p))
      App.modifyRef st fun s => { s with tiles := s.tiles.push ⟨k, t, .ok img, visible⟩,
                                         tilesPut := s.tilesPut + 1 }
  | .error e =>
    discard <| run [".c", "create", "text", toString (x + t.w / 2), toString (y + t.h / 2),
      "-text", s!"page {p + 1}: cannot render: {pageErr e}", "-width",
      toString (max 40 (t.w - 20)), "-fill", "#5b5b66", "-justify", "center",
      "-tags", s!"perr tile p{p} {tileTag k}"]
    discard <| run [".c", "lower", tileTag k]
    discard <| run [".c", "lower", "pageframe"]
    App.modifyRef st fun s => { s with tiles := s.tiles.push ⟨k, t, .error (pageErr e), visible⟩ }

/-- The pages with tiles on the canvas. -/
def tilePages (s : State) : List Nat :=
  (s.tiles.toList.map (·.key.key.page)).eraseDups

/-- **The tiles of the view** (task 16.12; Decisions 16.8 (b), (f)). For the tiled pages in
the view band (`tiledInView`, the current page first) the tiles `View.viewTiles` keeps within
the photo budget of the whole view (`tileBudget`): the visible tiles first, then the one-tile
rings, as far as they fit — the ring is budgeted per view, not per page, so a large canvas or a
view across two tiled pages loses ring tiles first. Tiles the view no longer keeps are removed
(their photos released, their images kept in the render cache) and their queued worker
requests cancelled (`cancelQueuedTile`); kept tiles without a photo come from the render cache
at once, else are rendered (`submitTile`, in the order of `View.viewTiles`: the current page's
visible tiles first; visible tiles with priority 1, the rings 2 — never 0, because the worker
preempts a running priority-0 request for a newer one, which would kill the worker with the
prepared page every tile of the view shares; at most `maxTileJobs` in flight). `pollTiles`
shows the renders as they finish. -/
def tileView (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some doc := s.doc | return
  if s.shown.isNone then return
  let some band ← viewBand s | return
  let tps := tiledInView s band
  if tps.isEmpty && s.tiles.isEmpty && s.tileJobs.isEmpty && s.tileWant.isEmpty then return
  let vis ← inView s
  let sel := View.viewTiles tps (tileBudget s vis)
  let visKeys := (View.viewVisible tps).map fun (p, t) => (p, t.col, t.row)
  let want : List (TileKey × View.Tile × Bool) := sel.filterMap fun (p, t) =>
    (slotOf s p).map fun sl => (tileKeyOf s sl t, t, visKeys.contains (p, t.col, t.row))
  let before := tilePages s
  App.modifyRef st ({ · with tileWant := want })
  for ts in s.tiles do
    if !want.any (·.1 == ts.key) then dropTile st ts.key
  let mark (ts : TileShown) : TileShown :=
    { ts with visible := (want.find? (·.1 == ts.key)).elim ts.visible (·.2.2) }
  App.modifyRef st fun s => { s with tiles := s.tiles.map mark }
  for j in s.tileJobs do
    if let some ses := s.sessionOf j.preview then
      if !want.any (·.1 == j.key) then cancelQueuedTile ses j
  for (k, t, v) in want do
    let s ← App.getRef st
    if s.tiles.any (·.key == k) then continue
    let some sl := slotOf s k.key.page | continue
    match ← cachedR st k.render with
    | some r => showTile st sl k t v r vis
    | none =>
      let prio := if v then 1 else 2
      match s.tileJobs.find? (·.key == k) with
      | some j => if let (some id, some ses) := (j.id, s.sessionOf j.preview) then ses.raise id prio
      | none =>
        if s.tileJobs.size < maxTileJobs s.worker.isSome then
          if k.key.page == s.page && v && s.tileT0.isNone then
            let now ← App.monoNanosNow
            App.modifyRef st ({ · with tileT0 := some now })
          discard <| submitTile st doc k t prio
  let s ← App.getRef st
  if (tilePages s).any (!before.contains ·) then drawOverlay st
  ensurePoll st

/-- When the current page's visible tiles have all arrived after some were rendered
(`tileT0`), the status line says how long that took. -/
def tileStatus (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some t0 := s.tileT0 | return
  if !s.isTiled s.page || !(s.tilesMissing true (some s.page)).isEmpty then return
  let now ← App.monoNanosNow
  App.modifyRef st ({ · with tileT0 := none })
  let n := (s.tiles.filter fun t => t.key.key.page == s.page && t.visible).size
  showStatus st s!"{n} tiles rendered in {formatMs (now - t0)} ms"

/-- Takes the finished tile renders (`finishTile`, into the render cache) and shows those the
view still keeps (`showTile`); the status line follows (`tileStatus`). Whether a tile was
shown. -/
def pollTiles (st : IO.Ref State) : App Bool := do
  let done ← App.filterM (← App.getRef st).tileJobs (App.hasFinished ·.task)
  if done.isEmpty then return false
  let s0 ← App.getRef st
  let vis ← inView s0
  let before := tilePages s0
  let mut shown := false
  for j in done do
    if let some (r, _) ← finishTile st j then
      let s ← App.getRef st
      if let some (_, t, v) := s.tileWant.find? (·.1 == j.key) then
        if let some sl := slotOf s j.key.key.page then
          if tileKeyOf s sl t == j.key && !s.tiles.any (·.key == j.key) then
            showTile st sl j.key t v r vis
            shown := true
  if shown then
    let s ← App.getRef st
    if (tilePages s).any (!before.contains ·) then drawOverlay st
    tileStatus st
  return shown

/-- Waits for the tiles the view keeps (task 16.12; `refresh`, `settle`): shows finished
renders (`pollTiles`) and starts more (`tileView`) until none is missing — only the visible
ones unless `all` — or `wait` ms have passed (`none`: until done; also when nothing is left to
wait for, e.g. the work pool is held by page renders). -/
def waitTiles (st : IO.Ref State) (wait : Option Nat) (all : Bool) : App Unit := do
  let t0 ← App.monoNanosNow
  for _ in [0:100000] do
    discard <| pollTiles st
    if ((← App.getRef st).tilesMissing (!all)).isEmpty then break
    tileView st
    let s ← App.getRef st
    if (s.tilesMissing (!all)).isEmpty then break
    let some j := s.tileJobs[0]? | break
    match wait with
    | none => discard <| App.wait j.task
    | some ms =>
      if (← App.monoNanosNow) - t0 ≥ ms * 1000000 then break
      App.sleep 1

/-- The status text of a tiled current page: how many of its visible tiles are shown. -/
def tileHow (s : State) : String :=
  let n := (s.tiles.filter fun t => t.key.key.page == s.page && t.visible).size
  let m := (s.tilesMissing true (some s.page)).length
  if m == 0 then s!"{n} tiles" else s!"rendering tiles ({n} of {n + m})"

/-- The pages to show for the view (`View.wantedPages`: visible, and one more each side) that
have no photo yet, nearest to the current page first; neighbours deferred for lack of photo
room (task 12.3b) are left out until a photo is released. -/
def missingPages (st : IO.Ref State) : App (List Nat) := do
  let s ← App.getRef st
  if s.doc.isNone || s.shown.isNone then return []
  let some (top, bot, _, _) ← viewBand s | return []
  -- Task 12.3b: neighbours whose photo did not fit wait for a release (`photoDeferred`).
  let vis := View.visiblePages s.places top bot
  let miss := (View.wantedPages s.places top bot).filter fun p =>
    !s.hasPhoto p && !s.isTiled p &&
      (!s.photoDeferred.contains p || vis.contains p || p == s.page)
  let d (p : Nat) : Nat := if p ≥ s.page then p - s.page else s.page - p
  return miss.mergeSort fun a b => d a ≤ d b

/-- The pages that may be shown now: every laid-out page in the page scroll mode, else the
pages in view and their neighbours (`View.wantedPages`) and the current page. -/
def wantedNow (st : IO.Ref State) : App (List Nat) := do
  let s ← App.getRef st
  if s.scroll == .page then return s.slots.toList.map (·.place.page)
  let some (top, bot, _, _) ← viewBand s | return [s.page]
  return s.page :: View.wantedPages s.places top bot

/-- Shows the result of the finished job `j` (task 8.8) when it is still wanted: the open
document, its page laid out with the same zoom and rotation (`keyOf`), in `want`, without a
photo. Also records the time from the request to the display in the Tcl array
`::safepdf::ttd` (ms; read by `scripts/viewer-corpus.sh`) and, for the current page, puts
the render time into the status line. Results for another document, zoom or rotation count
in `staleDropped`. Returns whether the page was shown. -/
def place (st : IO.Ref State) (want : List Nat) (j : Job) (r : Except Error Clip.Image)
    (ns : Nat) : App Bool := do
  let s ← App.getRef st
  let p := j.key.page
  let stale := j.key.gen != s.gen || s.isTiled p || (match slotOf s p with
    | some sl => keyOf s sl != j.key
    | none => false)
  if stale then
    App.modifyRef st fun s => { s with staleDropped := s.staleDropped + 1 }
    return false
  let some sl := slotOf s p | return false
  if s.doc.isNone || s.hasPhoto p || !want.contains p then return false
  showPhoto st sl r
  let t ← App.monoNanosNow
  discard <| run ["set", s!"::safepdf::ttd({p})", formatMs (t - j.start)]
  if p == s.page then showStatus st s!"rendered in {formatMs ns} ms"
  return true

/-- Shows pages that must be on screen now (task 8.8: the current page, in the page scroll
mode its spread; the smoke tests' `settle`): from the cache at once, else rendered by
workers (`submit`, within `maxJobs`). The event waits for those renders at most `wait` ms
(`none`: until they are done, then also for any render that holds a slot they need); pages
still missing get the placeholder (`showWaiting`) and arrive through `poll`. -/
def showNow (st : IO.Ref State) (pages : List Nat) (wait : Option Nat) : App Unit := do
  let some doc := (← App.getRef st).doc | return
  cancelStale st
  let t0 ← App.monoNanosNow
  for _ in [0:64] do
    let mut keys : List View.Key := []
    let mut blocked := false
    for p in pages do
      let s ← App.getRef st
      let some sl := slotOf s p | continue
      if s.hasPhoto p || s.isTiled p then continue
      let key := keyOf s sl
      match ← cached st key with
      | some r =>
        showPhoto st sl r
        if p == s.page then showStatus st "from cache"
      | none =>
        if !s.running key && s.jobs.size < maxJobs then submit st doc key 0
        else raiseJob st key 0
        if (← App.getRef st).running key then keys := key :: keys else blocked := true
    -- Wait for the renders of these pages (or, without a time limit and with a page still
    -- waiting for a slot, for every running render).
    let wanted (j : Job) : Bool := keys.contains j.key || (wait.isNone && blocked)
    for _ in [0:1000000] do
      let js := (← App.getRef st).jobs.filter wanted
      if js.isEmpty then break
      let fin ← App.filterM js (App.hasFinished ·.task)
      for j in fin do
        if let some (r, ns) ← finish st j then discard <| place st pages j r ns
      if fin.size == js.size then break
      match wait with
      | none =>
        if fin.isEmpty then
          if let some j := js[0]? then discard <| App.wait j.task
      | some ms =>
        if (← App.monoNanosNow) - t0 ≥ ms * 1000000 then break
        App.sleep 1
    if wait.isSome || !blocked then break
  let s ← App.getRef st
  for p in pages do
    if let some sl := slotOf s p then
      if !s.hasPhoto p && !sl.vp.tiled then showWaiting sl
  ensurePoll st

/-- After the view moved (task 9.3): in the vertical modes the current page becomes the page
under the window centre (`View.pageAt`), unless the view is still where the viewer put it
(`ownTop`); photos of pages no longer wanted (`View.wantedPages`) are deleted, which bounds the
memory Tk holds; missing pages are rendered one per event-loop turn (`renderMore`), so the
window stays responsive and shows the white page frames meanwhile. Task 16.12: the tiles of the
view follow (`tileView`: new ones asked for, those that left band and ring dropped). -/
def viewChanged (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || s.shown.isNone || s.slots.isEmpty then return
  let some (top, bot, left, right) ← viewBand s | return
  if s.scroll == .vertical && s.ownTop != some top then
    App.modifyRef st ({ · with ownTop := none })
    if let some p := View.pageAt s.places ((left + right) / 2) ((top + bot) / 2) then
      if p != s.page then setCurrent st p
  let s ← App.getRef st
  let want := View.wantedPages s.places top bot
  let mut dropped := false
  for (p, _) in s.photos do
    if !want.contains p && p != s.page then
      dropPhoto st p
      dropped := true
  if dropped then drawOverlay st
  let s ← App.getRef st
  if !s.renderQueued && want.any (fun p => !s.hasPhoto p && !s.isTiled p) then
    App.modifyRef st ({ · with renderQueued := true })
    discard <| run ["after", "1", "::safepdf::emit renderMore"]
  tileView st

/-- Shows the missing pages in view and their neighbours (`missingPages`, nearest to the
current page first; task 9.3): cached ones at once, the others get a placeholder and a
worker render while slots are free (task 8.8: the current page may use every slot of
`maxJobs`, the others leave one free); `poll` shows them as they finish. -/
def renderMore (st : IO.Ref State) : App Unit := do
  App.modifyRef st ({ · with renderQueued := false })
  let some doc := (← App.getRef st).doc | return
  cancelStale st
  let mut shown := false
  for p in ← missingPages st do
    let s ← App.getRef st
    let some sl := slotOf s p | continue
    let key := keyOf s sl
    match ← cached st key with
    | some r =>
      showPhoto st sl r
      shown := true
      if p == s.page then showStatus st "from cache"
    | none =>
      let slots := if p == s.page then maxJobs else maxJobs - 1
      if !s.running key && s.jobs.size < slots then submit st doc key (if p == s.page then 0 else 1)
      else if p == s.page then raiseJob st key 0
      showWaiting sl
  if shown then drawOverlay st
  ensurePoll st

/-! ## Thumbnails (task 9.r9) -/

/-- Most thumbnail renders running at once (task 9.r9), on top of the page renders' `maxJobs`.
They start only while the page renders leave a slot free, so the main view goes first. -/
def thumbJobs : Nat := 2

/-- Tk photo of the thumbnail of page `p`. -/
def thumbPhoto (p : Nat) : String := s!"::safepdf::th{p}"

/-- Rotated size of page `p` of `doc` in page units (`/Rotate` plus the user rotation). -/
def pageSizeRot (s : State) (doc : Opened) (p : Nat) : Rat × Rat :=
  match doc.pages[p]? with
  | some page => View.boxSize (rotAdd page.rotate s.rot) page.box
  | none => (0, 0)

/-- The zoom of page `p`'s thumbnail: `Sidebar.thumbW` pixels across its rotated width. -/
def thumbZoom (s : State) (doc : Opened) (p : Nat) : Rat :=
  let (pw, _) := pageSizeRot s doc p
  if pw ≤ 0 then 1 else (Sidebar.thumbW : Rat) / pw

/-- Removes the thumbnail image of page `p` (eviction, task 9.r9). -/
def dropThumb (st : IO.Ref State) (p : Nat) : App Unit := do
  try discard <| run ["image", "delete", thumbPhoto p] catch _ => pure ()
  discard <| photoUnreserve st (thumbPhoto p)
  discard <| run [".ol.th", "delete", s!"thi{p}"]
  App.modifyRef st fun s => { s with thHave := s.thHave.filter (· != p) }

/-- Deletes every thumbnail image and canvas item (a new document, a rotation, Close). Running
thumbnail renders finish on their own; `thumbPoll` drops their results. -/
def clearThumbs (st : IO.Ref State) : App Unit := do
  for p in (← App.getRef st).thHave do
    try discard <| run ["image", "delete", thumbPhoto p] catch _ => pure ()
    discard <| photoUnreserve st (thumbPhoto p)
  discard <| run [".ol.th", "delete", "all"]
  App.modifyRef st ({ · with thHave := [], thSlots := #[], thHeight := 0, thKey := none,
                             thMarked := none, thSel := none })

/-- Lays the thumbnails of the open document out (`Sidebar.thumbLayout`, sizes from each
page's rotated crop box, `Sidebar.thumbSize`): a white frame (the placeholder until the image
arrives, tags `thf thfN`) and the page label (the page label when the document has labels,
else the number; tags `thl thlN`) per page, the scroll region, the view at the top. Nothing is
rendered here (`thumbView`). -/
def buildThumbs (st : IO.Ref State) : App Unit := do
  clearThumbs st
  let s ← App.getRef st
  let some doc := s.doc | return
  let sizes := (List.range doc.pages.size).map fun p =>
    let (pw, ph) := pageSizeRot s doc p
    Sidebar.thumbSize pw ph
  let (ts, h) := Sidebar.thumbLayout sizes
  for t in ts do
    let x0 : Int := -((t.w / 2 : Nat) : Int)
    discard <| run [".ol.th", "create", "rectangle", toString (x0 - 1), toString ((t.y : Int) - 1),
      toString (x0 + t.w), toString (t.y + t.h), "-outline", "#c8c8d0", "-fill", "white",
      "-tags", s!"thf thf{t.page}"]
    discard <| run [".ol.th", "create", "text", "0", toString (t.y + t.h + 11), "-text",
      Toolbar.entryText s.labels t.page, "-font", "::safepdf::fBar", "-fill", "#5b5b66",
      "-tags", s!"thl thl{t.page}"]
  discard <| run ["set", "::safepdf::thH", toString h]
  discard <| run ["::safepdf::thRegion"]
  discard <| run [".ol.th", "yview", "moveto", "0"]
  App.modifyRef st ({ · with thSlots := ts, thHeight := h, thKey := some (s.gen, s.rot) })

/-- The visible band of the thumbnails panel (canvas pixels: top, bottom); `none` while the
panel is not laid out on screen (so that nothing is rendered for an unmapped panel). -/
def thumbBand (s : State) : App (Option (Nat × Nat)) := do
  let some (a, _) := viewFracs (← run [".ol.th", "yview"]) | return none
  let some hgt := (← run ["winfo", "height", ".ol.th"]).toNat? | return none
  if hgt < 2 || (← run ["winfo", "ismapped", ".ol.th"]) != "1" then return none
  let top := (a * (s.thHeight : Rat) + 1 / 2).floor.toNat
  return some (top, top + hgt)

/-- Scrolls the thumbnails panel so that slot `t` is fully visible (with a small margin). -/
def thumbSee (st : IO.Ref State) (t : Sidebar.ThumbSlot) : App Unit := do
  let s ← App.getRef st
  let some (top, bot) ← thumbBand s | return
  let hgt : Rat := (max s.thHeight 1 : Nat)
  let y0 := t.y - min t.y 8
  let y1 := t.bottom + 8
  if y0 < top then
    discard <| run [".ol.th", "yview", "moveto", fmtFracFine ((y0 : Rat) / hgt)]
  else if y1 > bot then
    discard <| run [".ol.th", "yview", "moveto", fmtFracFine (((y1 - (bot - top) : Nat) : Rat) / hgt)]

/-- Highlights the current page's thumbnail (a rounded background, tag `thsel`, as PDF.js's
selected thumbnail) and scrolls it into view (PDF.js `scrollThumbnailIntoView`). -/
def markThumb (st : IO.Ref State) : App Unit := do
  discard <| run [".ol.th", "delete", "thsel"]
  let s ← App.getRef st
  App.modifyRef st ({ · with thMarked := some s.page })
  let some t := s.thSlots[s.page]? | return
  -- Until the panel is on screen it cannot be scrolled: try again after the next event.
  if (← thumbBand s).isNone then App.modifyRef st ({ · with thMarked := none })
  let x0 : Int := -((t.w / 2 : Nat) : Int) - 6
  discard <| run ["::safepdf::rrect", ".ol.th", toString x0, toString ((t.y : Int) - 6),
    toString (x0 + t.w + 12), toString (t.bottom + 2), "5", "-fill", "#d2d2d9", "-outline", "",
    "-tags", "thsel"]
  discard <| run [".ol.th", "lower", "thsel"]
  thumbSee st t

/-- Draws the keyboard selection's focus ring (tag `thfocus`) around thumbnail `p`. -/
def thumbFocus (st : IO.Ref State) (p : Nat) : App Unit := do
  discard <| run [".ol.th", "delete", "thfocus"]
  let some t := (← App.getRef st).thSlots[p]? | return
  let x0 : Int := -((t.w / 2 : Nat) : Int) - 4
  discard <| run ["::safepdf::rrect", ".ol.th", toString x0, toString ((t.y : Int) - 4),
    toString (x0 + t.w + 8), toString t.bottom, "4", "-fill", "", "-outline", "#0a84ff",
    "-width", "2", "-tags", "thfocus"]
  thumbSee st t

/-- Starts rendering the thumbnail `key` (as `submit`; priority 2 for the document worker,
after every page render). -/
def thumbSubmit (st : IO.Ref State) (doc : Opened) (key : View.Key)
    (ticket : Option Budget.Ticket := none) : App Unit := do
  let start ← App.monoNanosNow
  let preview := (← App.getRef st).preview.isSome
  let (task, incomplete, id) ← renderTask st doc key 2
  App.modifyRef st fun s => { s with thJobs := s.thJobs.push { key, start, task, id, ticket, incomplete,
                                                               preview } }

/-- **Lazy thumbnail rendering** (task 9.r9): for the visible band of the panel
(`thumbBand`), the visible thumbnails and `Sidebar.thumbMargin` more on each side
(`Sidebar.thumbsWanted`) are rendered on worker threads — at most `thumbJobs` at once and only
while the page renders leave a slot free (`maxJobs`) — and thumbnails beyond
`Sidebar.thumbBudget` are dropped, farthest first (`Sidebar.thumbEvict`). Nothing while the
panel is hidden. -/
def thumbView (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if !s.outlineShown || s.panel != .thumbnails || s.thKey != some (s.gen, s.rot) then return
  let some doc := s.doc | return
  let some (top, bot) ← thumbBand s | return
  let want := Sidebar.thumbsWanted s.thSlots top bot Sidebar.thumbMargin
  let center := (want.head?).getD s.page
  for p in Sidebar.thumbEvict s.thHave want Sidebar.thumbBudget center do dropThumb st p
  for p in want do
    let s ← App.getRef st
    if s.thHave.contains p then continue
    let key : View.Key := ⟨s.gen, p, thumbZoom s doc p, s.rot⟩
    if s.thJobs.any (fun j => j.key.page == p && j.key.gen == s.gen && j.key.rot == s.rot) then
      continue
    if s.thJobs.size ≥ thumbJobs || s.jobs.size ≥ maxJobs then break
    -- Task 12.3: reserved before dispatch; without room at full size the thumbnail is
    -- rendered at ½, ¼ or ⅛ of its zoom (`Budget.Pool.admit`), else it waits.
    let (w, h) := keyPixels doc key
    match ← admit st (.thumb w h) with
    | .reserved t _ k => thumbSubmit st doc { key with zoom := key.zoom / ((2 ^ k : Nat) : Rat) } t
    | _ => break
  ensurePoll st

/-- Takes the finished thumbnail renders (task 9.r9) and shows those still laid out for the
open document and rotation: the image in photo `::safepdf::thN` on its frame (tags
`thi thiN`); a page that cannot be rendered keeps its empty frame. Others are dropped. -/
def thumbPoll (st : IO.Ref State) : App Unit := do
  let done ← App.filterM (← App.getRef st).thJobs (App.hasFinished ·.task)
  for j in done do
    releaseTicket st j.ticket
    App.modifyRef st fun s => { s with thJobs := s.thJobs.filter (·.key != j.key) }
    let s ← App.getRef st
    let p := j.key.page
    if s.thKey != some (j.key.gen, j.key.rot) || j.key.gen != s.gen || s.thHave.contains p then
      continue
    let some t := s.thSlots[p]? | continue
    -- A cancelled worker render (task 12.2c) leaves the thumbnail to be asked for again.
    let some out := j.task.get | continue
    match out with
    | (.ok img, _) =>
      -- Task 12.3b: a thumbnail reserves its photo in the photo pool (in the thumbnails'
      -- reserve, which the kept thumbnails always fit: `Budget.thumbs_fit_reserve`).
      if (← photoAdmit st (thumbPhoto p) (Budget.photoBytes img.w img.h) true []).isNone then
        App.modifyRef st fun s => { s with photoRefused := s.photoRefused + 1 }
        continue
      discard <| run ["image", "create", "photo", thumbPhoto p]
      photoPut (thumbPhoto p) img.w.toUInt32 img.h.toUInt32 img.data
      let x0 : Int := -((img.w / 2 : Nat) : Int)
      discard <| run [".ol.th", "create", "image", toString x0, toString t.y, "-anchor", "nw",
        "-image", thumbPhoto p, "-tags", s!"thi thi{p}"]
      discard <| run [".ol.th", "raise", s!"thi{p}", s!"thf{p}"]
    | _ => pure ()
    let now ← App.monoNanosNow
    App.modifyRef st fun s => { s with thHave := p :: s.thHave, thRendered := s.thRendered + 1,
                                       thFirstNs := s.thFirstNs <|> some (now - s.thOpenNs) }

/-- Brings the thumbnails panel up to date (task 9.r9; after every event, `syncMenus`): while
it is shown, lays the thumbnails out again for a new document or rotation and moves the
current-page highlight with the main view. -/
def syncThumbs (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || !s.outlineShown || s.panel != .thumbnails then return
  if s.thKey != some (s.gen, s.rot) then
    buildThumbs st
    markThumb st
    -- Rendered once Tk has laid the panel out (`thumbBand`), after the event that showed it.
    discard <| run ["after", "idle", "::safepdf::emit thView"]
  else if s.thMarked != some s.page then markThumb st

/-- Handles `poll` (task 8.8, every `pollMs` while renders run): takes the finished renders
(`finish`, into the cache), shows those still wanted (`place`), starts more (`renderMore`);
task 16.12: likewise the tiles (`pollTiles`, then `tileView` for the next ones). -/
def poll (st : IO.Ref State) : App Unit := do
  App.modifyRef st ({ · with pollQueued := false })
  cancelStale st
  sweepSide st
  -- Task 12.3: a page (or tile) that waited for the pool is asked for again.
  let waited := (← App.getRef st).budgetWait
  if waited then
    App.modifyRef st ({ · with budgetWait := false })
    if (← App.getRef st).doc.isSome then renderMore st
  let done ← App.filterM (← App.getRef st).jobs (App.hasFinished ·.task)
  if !done.isEmpty then
    let want ← wantedNow st
    let mut shown := false
    for j in done do
      if let some (r, ns) ← finish st j then
        if ← place st want j r ns then shown := true
    if shown then drawOverlay st
    if (← App.getRef st).doc.isSome then renderMore st
  -- Task 16.12: finished tiles shown, the next ones started.
  let tilesDone := (← App.filterM (← App.getRef st).tileJobs (App.hasFinished ·.task)).size
  discard <| pollTiles st
  if tilesDone > 0 || waited then tileView st
  -- Thumbnails (task 9.r9): finished ones shown, more started while page renders leave room.
  thumbPoll st
  thumbView st
  ensurePoll st

/-- Renders every missing page now and waits for every running render (smoke tests and
benchmarks); task 16.12: also every tile the view keeps (`waitTiles`). -/
def settle (st : IO.Ref State) : App Unit := do
  cancelStale st
  viewChanged st
  for _ in [0:256] do
    let want ← wantedNow st
    for j in (← App.getRef st).jobs do
      discard <| App.wait j.task
      if let some (r, ns) ← finish st j then discard <| place st want j r ns
    match ← missingPages st with
    | [] => break
    | miss => showNow st miss none
  tileView st
  waitTiles st none true
  drawOverlay st

/-- Applies the pending scroll (`State.pending`) to the current layout. In the page scroll mode
top and bottom are the region's ends; in the vertical modes the current page's place
(`View.topFor`, `View.bottomFor`). Anchors and destinations map page points with
`Geom.toScreen` on their page's slot (C2). In the vertical modes the resulting view top is
remembered (`ownTop`). -/
def applyScroll (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some pend := s.pending | return
  App.modifyRef st ({ · with pending := none })
  let rw : Rat := (max s.regionW 1 : Nat)
  let rh : Rat := (max s.regionH 1 : Nat)
  let moveX (x : Rat) : App Unit := discard <| run [".c", "xview", "moveto", fmtFrac (x / rw)]
  let moveY (y : Rat) : App Unit := discard <| run [".c", "yview", "moveto", fmtFrac (y / rh)]
  let cur := slotOf s s.page
  match pend with
  | .top =>
    match s.scroll, cur with
    | .vertical, some sl => moveY (View.topFor sl.place : Nat)
    | _, _ => discard <| run [".c", "yview", "moveto", "0"]
  | .bottom =>
    match s.scroll, cur with
    | .vertical, some sl => moveY (View.bottomFor sl.place s.canvasH : Nat)
    | _, _ => discard <| run [".c", "yview", "moveto", "1"]
  | .anchor pg wx wy p =>
    if let some sl := slotOf s pg then
      if 0 < sl.vp.zoom then
        let q := toScreen sl.vp.zoom sl.vp.rot sl.vp.box p
        moveX (q.x + (sl.place.x : Rat) - (wx : Rat))
        moveY (q.y + (sl.place.y : Rat) - (wy : Rat))
  | .dest left top =>
    if let some sl := cur then
      if 0 < sl.vp.zoom then
        let q := toScreen sl.vp.zoom sl.vp.rot sl.vp.box
          ⟨left.getD sl.vp.box.llx, top.getD sl.vp.box.ury⟩
        moveX (q.x + (sl.place.x : Rat))
        moveY (q.y + (sl.place.y : Rat))
  | .frac x y =>
    discard <| run [".c", "xview", "moveto", fmtFrac x]
    discard <| run [".c", "yview", "moveto", fmtFrac y]
  | .within pg f =>
    if let some sl := slotOf s pg then
      moveY ((sl.place.y : Rat) + f * (sl.place.h : Rat))
  if s.scroll == .vertical then
    if let some (top, _, _, _) ← viewBand s then App.modifyRef st ({ · with ownTop := some top })

/-- Shows the current view mode on the view-mode drop-down (task 9.r4,
`Toolbar.ViewChoice.ofModes`): its icon, tooltip and checked entry, enabled with a document. -/
def showViewChoice (s : State) (on : Bool) : App Unit := do
  let c := Toolbar.ViewChoice.ofModes s.scroll s.spread
  discard <| run ["::safepdf::viewShow", c.key, s!"View mode: {c.label}", if on then "1" else "0"]

/-- Updates title, page field, zoom field and (when the layout or the current page changed, or
a scroll is pending) the page images. A new layout (`layoutKeyOf` changed: document, view
mode, zoom, rotation, window size, or the spread shown in the page scroll mode) is computed by
`computeLayout` and drawn by `buildCanvas`. The current page (in the page scroll mode its
whole spread) is rendered at once; the other pages in view follow one per event-loop turn
(`viewChanged`, `renderMore`). -/
def refresh (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  setTitle s.title
  App.modifyRef st ({ · with titleShown := s.title })
  match s.path, s.doc with
  | some _, some doc =>
    showPageField s
    discard <| run ["::safepdf::zoomShow", s.zoomSel.label, s.zoomSel.selected, "1"]
    showViewChoice s true
    if doc.pages.size == 0 then return
    let key := layoutKeyOf s
    let relaid := s.layoutKey != some key
    if relaid then
      -- A new layout of the vertical modes keeps the view's place in the current page.
      if s.scroll == .vertical && s.pending.isNone && s.layoutKey.isSome then
        if let (some sl, some (top, _, _, _)) := (slotOf s s.page, ← viewBand s) then
          if sl.place.h > 0 then
            App.modifyRef st ({ · with pending := some (.within s.page
                                       (((top : Int) - (sl.place.y : Int) : Rat) / (sl.place.h : Rat))) })
      let s ← App.getRef st
      let (slots, rw, rh) := computeLayout s doc
      App.modifyRef st ({ · with slots, regionW := rw, regionH := rh, layoutKey := some key,
                                 ownTop := none, shown := none })
      buildCanvas st
    let s ← App.getRef st
    let some sl := slotOf s s.page | return
    let curKey : View.Key := ⟨s.gen, s.page, sl.vp.zoom, s.rot⟩
    if !relaid && s.shown == some curKey && s.pending.isNone then return
    setMirror st sl
    -- The current page (its spread in the page scroll mode) now, waiting for its render at
    -- most `syncWaitMs` (task 8.8); the status line says how it came.
    let had := s.hasPhoto s.page
    let renders0 := s.renders
    let now := if s.scroll == .page then s.slots.toList.map (·.place.page) else [s.page]
    showNow st now s.syncWaitMs
    applyScroll st
    viewChanged st
    -- Task 16.12: a tiled current page waits for its visible tiles at most `syncWaitMs` (smoke
    -- mode: for every tile the view keeps, after the scroll), as a page waits for its render.
    let tileRenders0 := (← App.getRef st).tileRenders
    if sl.vp.tiled then waitTiles st s.syncWaitMs s.syncWaitMs.isNone
    drawOverlay st
    let s ← App.getRef st
    if s.isTiled s.page then
      -- `tileStatus` already said how long rendered tiles took.
      if s.tileT0.isSome || s.tileRenders == tileRenders0 then
        showStatus st (if s.tileRenders == tileRenders0 && (s.tilesMissing true (some s.page)).isEmpty
          then s!"{tileHow s} from cache" else tileHow s)
    else if had || (s.hasPhoto s.page && s.renders == renders0) then showStatus st "from cache"
    else if !s.hasPhoto s.page then showStatus st "rendering..."
    let s ← App.getRef st
    if s.scroll == .page && View.nextPage s.spread s.pageCount s.page != s.page then
      discard <| run ["after", "100", "::safepdf::emit prefetch"]
  | _, _ =>
    discard <| run ["::safepdf::setPage", "", "", "0"]
    discard <| run ["::safepdf::zoomShow", s.zoomSel.label, s.zoomSel.selected, "0"]
    showViewChoice s false
    discard <| run [".c", "delete", "sel", "hit", "mark", "bub"]
    discard <| run ["::safepdf::tintGc"]
    App.modifyRef st ({ · with bubble := none, pickerAt := none, slots := #[], layoutKey := none,
                               shown := none })
    clearPages st

/-- Shows the page images again with the marks of each page multiplied in, and redraws the
overlays (after a mark was added, removed or recoloured; task 9.4); task 16.12: the tiles too,
each with the marks at its offset (`Marks.compositeAt`). -/
def repaint (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  for (p, r) in s.photos do
    if let (.ok img, some sl) := (r, slotOf s p) then
      photoPut (photoOf p) img.w.toUInt32 img.h.toUInt32
        (Marks.composite sl.vp.zoom sl.vp.rot sl.vp.box img.w img.h img.data (drawnMarks s p))
  for ts in s.tiles do
    if let (.ok img, some sl) := (ts.res, slotOf s ts.key.key.page) then
      photoPut (tilePhoto ts.key) img.w.toUInt32 img.h.toUInt32
        (Marks.compositeAt sl.vp.zoom sl.vp.rot sl.vp.box ts.tile.x ts.tile.y img.w img.h img.data
          (drawnMarks s ts.key.key.page))
  drawOverlay st

/-- Renders the pages of the next spread (page scroll mode; the next page in the single-page
view) into the cache when they are small enough (`prefetchPixels`) and not cached yet. The
vertical modes render their neighbours through `viewChanged` instead. -/
def prefetch (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some doc := s.doc | return
  if s.scroll != .page then return
  let q := View.nextPage s.spread s.pageCount s.page
  if q == s.page then return
  let (slots, _, _) := computeLayout { s with page := q } doc
  for sl in slots do
    let key : View.Key := ⟨s.gen, sl.place.page, sl.vp.zoom, s.rot⟩
    let s ← App.getRef st
    if !s.cache.contains (.page key) && !s.running key && sl.place.w * sl.place.h ≤ prefetchPixels &&
        s.jobs.size + 1 < maxJobs then
      submit st doc key
  ensurePoll st

/-! ## Outline panel (task 8.2d) -/

/-- Shows or hides the outline sidebar (the left pane of `.pw`); the sidebar toggle button
looks pressed while it is shown (PDF.js's `toggled`). The canvas's next width changes are
reported at once instead of after the 100 ms resize debounce (`::safepdf::resizeSoon`), so
the pages are laid out for the new width before the canvas is painted at it: at Page Fit the
page goes straight to its new place (task 9.r4). -/
def showOutline (st : IO.Ref State) (on : Bool) : App Unit := do
  let s ← App.getRef st
  -- The View → Outline check entry toggles its variable before it runs the command; set it
  -- back to the panel's real state whatever happens below.
  discard <| run ["set", Menu.outlineVar, if s.outlineShown then "1" else "0"]
  if on == s.outlineShown then return
  -- The canvas changes width: lay the pages out again as soon as it has its new size, before
  -- Tk paints it (task 9.r4, `::safepdf::resizeSoon`).
  discard <| run ["::safepdf::resizeSoon"]
  if on then discard <| run [".pw", "insert", "0", ".ol", "-weight", "0"]
  else discard <| run [".pw", "forget", ".ol"]
  discard <| run ["set", Menu.outlineVar, if on then "1" else "0"]
  discard <| run ["::safepdf::btnToggled", ".bar.sidebar", if on then "1" else "0"]
  App.modifyRef st ({ · with outlineShown := on })

/-- Fills the outline tree `.ol.t` from `State.outline` (task 9.7, model `Sidebar.rows`): one
line per entry — the disclosure triangle (tag `tK`, only for entries with children) and the
title (tag `oK`, one quoted word) — indented by depth (margin tags `dN` for rows with a
triangle, `lN` for leaves, aligned with their siblings' titles) and tagged `uA` for each
ancestor `A`, so that closing `A` elides the whole subtree. -/
def fillOutline (st : IO.Ref State) : App Unit := do
  let es := (← App.getRef st).outline.toList
  let rs := Sidebar.rows es
  let isOpen := Sidebar.initialOpen es
  App.modifyRef st ({ · with olRows := rs, olOpen := isOpen })
  discard <| run ["::safepdf::olClear"]
  let triW := ((← run ["font", "measure", "::safepdf::fTri", Sidebar.triangle true false]).toNat?).getD 14
  let mut depths : List Nat := []
  for (r, e) in rs.zip es do
    if !depths.contains r.depth then depths := r.depth :: depths
    let base := [if r.hasKids then s!"d{r.depth}" else s!"l{r.depth}"] ++ r.ancestors.map (s!"u{·}")
    let tri := Sidebar.triangle r.hasKids (isOpen.getD r.index false)
    discard <| run [".ol.t", "insert", "end",
      tri, " ".intercalate (base ++ ["tri", s!"t{r.index}"]),
      e.title ++ "\n", " ".intercalate (base ++ [s!"o{r.index}"])]
  for d in depths do
    let ind := Sidebar.indentPx d
    discard <| run [".ol.t", "tag", "configure", s!"d{d}", "-lmargin1", toString ind,
      "-lmargin2", toString (ind + triW)]
    discard <| run [".ol.t", "tag", "configure", s!"l{d}", "-lmargin1", toString (ind + triW),
      "-lmargin2", toString (ind + triW)]
  for r in rs do
    if r.hasKids && !isOpen.getD r.index false then
      discard <| run [".ol.t", "tag", "configure", s!"u{r.index}", "-elide", "1"]
  discard <| run [".ol.t", "configure", "-state", "disabled"]
  discard <| run [".ol.t", "yview", "moveto", "0"]

/-- Handles `olToggle K`: opens or closes outline row `K` (its disclosure triangle). -/
def olToggle (st : IO.Ref State) (k : String) : App Unit := do
  let some i := k.toNat? | return
  let s ← App.getRef st
  let o := Sidebar.toggle s.olRows s.olOpen i
  if o == s.olOpen then return
  App.modifyRef st ({ · with olOpen := o })
  let on := o.getD i false
  discard <| run [".ol.t", "tag", "configure", s!"u{i}", "-elide", if on then "" else "1"]
  discard <| run ["::safepdf::olSetTri", toString i, Sidebar.triangle true on]

/-! ## Sidebar panels (task 9.r9) -/

/-- What the open document offers the sidebar (task 9.r9: which panel buttons show). -/
def contentOf (s : State) : Sidebar.Content :=
  { hasOutline := !s.outline.isEmpty, hasAttachments := !s.attList.isEmpty,
    hasLayers := !s.lyRows.isEmpty }

/-- Shows the switcher buttons of the panels the document has (`Sidebar.buttons`, in order)
and presses the shown panel's button (PDF.js's toggled view button). -/
def syncPanelButtons (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let bs := Sidebar.buttons (contentOf s)
  let keys := bs.map (·.key)
  if s.panelButtons != some keys then
    for i in Sidebar.panels do discard <| run ["pack", "forget", i.button]
    for i in bs do discard <| run ["pack", i.button, "-in", ".ol.sw", "-side", "left", "-padx", "1"]
    App.modifyRef st ({ · with panelButtons := some keys })
  for i in Sidebar.panels do
    discard <| run ["::safepdf::btnToggled", i.button, if i.panel == s.panel then "1" else "0"]

/-- Shows panel `p` in the sidebar (task 9.r9, `::safepdf::showPanel`): its widgets, heading
and pressed button; the thumbnails are laid out and rendered when they become visible
(`syncThumbs`). -/
def showPanel (st : IO.Ref State) (p : Sidebar.Panel) : App Unit := do
  App.modifyRef st ({ · with panel := p })
  discard <| run ["::safepdf::showPanel", p.info.key, p.info.title]
  syncPanelButtons st
  syncThumbs st

/-- Opens the sidebar on panel `p`, or closes it (`none`) (task 9.r9; `showOutline` moves the
pane). -/
def showSidebar (st : IO.Ref State) (p : Option Sidebar.Panel) : App Unit := do
  if let some q := p then showPanel st q
  showOutline st p.isSome
  syncThumbs st

/-- Handles `panel KEY` (a switcher button): shows that panel when the document has it. -/
def panelClick (st : IO.Ref State) (k : String) : App Unit := do
  let s ← App.getRef st
  let some p := Sidebar.Panel.ofKey k | return
  if s.doc.isSome && p.available (contentOf s) then showPanel st p

/-! ## Attachments panel (task 9.r10) -/

/-- Writes row `i` of the attachments list (`.ol.at` item `aN`): its size column and tooltip
from what is known (`Attach.sizeColumn`, `Attach.tooltip`). -/
def attRow (s : State) (i : Nat) : App Unit := do
  let some a := s.attList[i]? | return
  let pr := (s.attStatus[i]?).getD none
  discard <| run [".ol.at", "set", s!"a{i}", "size", Attach.sizeColumn a pr]
  discard <| run ["set", s!"::safepdf::attTip(a{i})", Attach.tooltip a pr]

/-- Fills the attachments list `.ol.at` from `State.attList` (model `Attach`): one item `aN`
per attachment with its name, size column and tooltip. Nothing is decoded here: sizes come
from `/Params /Size`, `/DL` or an unfiltered stream's length (`Attachments.listedSize`). -/
def fillAttachments (st : IO.Ref State) : App Unit := do
  discard <| run ["::safepdf::attClear"]
  let s ← App.getRef st
  for i in [0:s.attList.size] do
    let some a := s.attList[i]? | continue
    discard <| run [".ol.at", "insert", "", "end", "-id", s!"a{i}", "-text", a.name]
    attRow s i

/-- Keeps what decoding attachment `i` gave and updates its row. -/
def attRecord (st : IO.Ref State) (i : Nat) (pr : Attach.Probe) : App Unit := do
  App.modifyRef st fun s => { s with attStatus := s.attStatus.modify i (fun _ => some pr) }
  attRow (← App.getRef st) i

/-- Handles `attProbe N` (its tooltip is about to show): decodes attachment `N` once, under the
viewer's limits with the per-stream cap lowered to `Attach.probeLimit`, so that hovering never
decodes more than 16 MB (a larger file is decoded only when saved). -/
def attProbe (st : IO.Ref State) (i : Nat) : App Unit := do
  let s ← App.getRef st
  let (some _, some a) := (s.doc, s.attList[i]?) | return
  if ((s.attStatus[i]?).getD none).isSome || a.stream.isNone then return
  let lim := { limits with maxDecodedStreamBytes := min limits.maxDecodedStreamBytes Attach.probeLimit }
  -- Task 13.14a: the worker decodes under the viewer's limits; above the probe limit is large.
  let r ← attachmentBytes st i lim
  attRecord st i <| match r with
    | .ok b => if b.size > Attach.probeLimit then .large else .decoded b.size
    | .error m =>
      if m == renderError (.limitExceeded .decodedStreamBytes) then .large else .failed m

/-- The status line text of attachment `i`. -/
def attText (s : State) (i : Nat) : Option String :=
  (s.attList[i]?).map fun a => Attach.selectedText a ((s.attStatus[i]?).getD none)

/-- Selects attachment `i` (a click on its annotation's icon on the page): opens the sidebar
on the attachments panel, selects and shows its row, describes it in the status line. -/
def attSelect (st : IO.Ref State) (i : Nat) : App Unit := do
  if i ≥ (← App.getRef st).attList.size then return
  showSidebar st (some .attachments)
  discard <| run [".ol.at", "selection", "set", s!"a{i}"]
  discard <| run [".ol.at", "focus", s!"a{i}"]
  discard <| run [".ol.at", "see", s!"a{i}"]
  if let some t := attText (← App.getRef st) i then setStatus t

/-! ## Layers panel (task 9.r11b) -/

/-- Sets every checkbox variable of the layers panel (`::safepdf::ly(K)`) from the state
(`Sidebar.layerChecked`). -/
def syncLayerVars (s : State) : App Unit := do
  let some oc := s.oc | return
  let mut i := 0
  for r in s.lyRows do
    if let some on := Sidebar.layerChecked oc r then
      discard <| run ["set", s!"::safepdf::ly({i})", if on then "1" else "0"]
    i := i + 1

/-- Fills the layers panel `.ol.ly` from `State.lyRows` (model `Sidebar.layerRows`, tree
`Sidebar.rows`): one line per row — the disclosure triangle (rows with children), then a
checkbox (a group; disabled when locked) or the bold label (a heading) — indented by depth,
tagged with its ancestors as the outline is (`fillOutline`). Every heading starts open except
Additional Layers (`Sidebar.layerEntries`). -/
def fillLayers (st : IO.Ref State) : App Unit := do
  discard <| run ["::safepdf::lyClear"]
  let s ← App.getRef st
  let rs := s.lyRows
  let es := Sidebar.layerEntries rs
  let tree := Sidebar.rows es
  let isOpen := Sidebar.initialOpen es
  App.modifyRef st ({ · with lyTree := tree, lyOpen := isOpen })
  let some cfg := s.ocCfg | return
  let triW := ((← run ["font", "measure", "::safepdf::fTri", Sidebar.triangle true false]).toNat?).getD 14
  let mut depths : List Nat := []
  for (t, r) in tree.zip rs do
    if !depths.contains t.depth then depths := t.depth :: depths
    let tags := [if t.hasKids then s!"d{t.depth}" else s!"l{t.depth}"] ++ t.ancestors.map (s!"u{·}")
    discard <| run ["::safepdf::lyRow", toString t.index,
      Sidebar.triangle t.hasKids (isOpen.getD t.index false), " ".intercalate tags, r.label,
      if r.group.isSome then "group" else if r.italic then "italic" else "heading",
      if Sidebar.layerLocked cfg r then "1" else "0"]
  for d in depths do
    let ind := Sidebar.indentPx d
    discard <| run [".ol.ly", "tag", "configure", s!"d{d}", "-lmargin1", toString ind,
      "-lmargin2", toString (ind + triW)]
    discard <| run [".ol.ly", "tag", "configure", s!"l{d}", "-lmargin1", toString (ind + triW),
      "-lmargin2", toString (ind + triW)]
  -- Headings that start closed (Additional Layers, as PDF.js) elide their rows.
  for t in tree do
    if t.hasKids && !isOpen.getD t.index false then
      discard <| run [".ol.ly", "tag", "configure", s!"u{t.index}", "-elide", "1"]
  discard <| run [".ol.ly", "yview", "moveto", "0"]
  syncLayerVars (← App.getRef st)

/-- Handles `lyToggle K`: opens or closes layers row `K` (its disclosure triangle). -/
def lyToggle (st : IO.Ref State) (k : String) : App Unit := do
  let some i := k.toNat? | return
  let s ← App.getRef st
  let o := Sidebar.toggle s.lyTree s.lyOpen i
  if o == s.lyOpen then return
  App.modifyRef st ({ · with lyOpen := o })
  let on := o.getD i false
  discard <| run [".ol.ly", "tag", "configure", s!"u{i}", "-elide", if on then "" else "1"]
  discard <| run ["::safepdf::lySetTri", toString i, Sidebar.triangle true on]

/-- Shows the pages again under the layers' new state (task 9.r11b): a new generation (the
render cache, running renders and the thumbnails are stale: `syncThumbs` lays them out again
when the panel shows), the text indexes dropped (hidden text is neither selectable nor
found), the selection and the search hit cleared. -/
def applyLayers (st : IO.Ref State) : App Unit := do
  App.modifyRef st fun s => { s with gen := s.gen + 1, cache := ({ budget := Budget.ceilings.cacheBytes } : View.RenderCache), shown := none,
                                     texts := Array.replicate s.texts.size none, sel := none,
                                     hit := none, pressPt := none }
  for (p, _) in (← App.getRef st).photos do dropPhoto st p
  refresh st
  syncThumbs st

/-- Handles `layer K` (a click on row `K`'s checkbox): `Sidebar.layerToggle` (radio buttons
turn the others off; a locked group stays), every checkbox set from the result, the pages
rendered again (`applyLayers`). -/
def layerClick (st : IO.Ref State) (k : String) : App Unit := do
  let some i := k.toNat? | return
  let s ← App.getRef st
  let (some cfg, some oc) := (s.ocCfg, s.oc) | return
  let oc' := Sidebar.layerToggle cfg oc s.lyRows i
  App.modifyRef st ({ · with oc := some oc' })
  syncLayerVars (← App.getRef st)
  if oc' == oc then
    if let some r := s.lyRows[i]? then
      if Sidebar.layerLocked cfg r then setStatus s!"layer {r.label} is locked"
    return
  applyLayers st

/-- Takes the optional content of the newly opened document (task 9.r11b; since task 13.14a
the worker's `docFacts`, `LayersFacts.toConfig`) and fills the layers panel: the state is the
document's default (`Config.initial`), except on the reopen after a save where the previous
state `keep` stays (when the groups are the same). -/
def loadLayers (st : IO.Ref State) (doc : Opened) (keep : Option Core.Doc.OptionalContent.State) :
    App Unit := do
  let cfg := doc.facts.layers.map (·.toConfig)
  let oc := cfg.map fun c =>
    let d := c.initial
    match keep with
    | some k => if k.known == d.known then k else d
    | none => d
  App.modifyRef st ({ · with ocCfg := cfg, oc, lyRows := (cfg.map Sidebar.layerRows).getD [] })
  fillLayers st

/-! ## Document open settings (task 9.r8) -/

/-- Sets the View menu's and the `»` menu's radio variables, `::safepdf::continuous` and the
view-mode drop-down to the state's view mode (as `setViewMode` does). -/
def syncViewVars (s : State) : App Unit := do
  discard <| run ["set", Menu.scrollVar, s.scroll.key]
  discard <| run ["set", Menu.spreadVar, s.spread.key]
  discard <| run ["set", "::safepdf::continuous", if s.scroll == .vertical then "1" else "0"]
  showViewChoice s s.doc.isSome

/-- A file name or path as shown in the identity line: controls and bidi overrides
(`Links.unsafeChar`, which could reorder or hide the surrounding text) become spaces. -/
def identityClean (t : String) : String :=
  t.map fun c => if Links.unsafeChar c then ' ' else c

/-- **The trusted identity line** (task 12.5, Plan.md §6 Phase 12 "Honest UI for
degraded/hidden content"): which application shows which file — the file name and its path,
never anything the document says about itself (no `/Title`). -/
def identityLine (path : Option String) : String :=
  match path with
  | none => s!"{Menu.appName}: no document"
  | some p =>
    s!"{Menu.appName} is showing {identityClean (baseName p)} ({identityClean p}) - this line \
      is drawn by {Menu.appName}, never by the document"

#guard identityLine none == "SafePDF: no document"
#guard identityLine (some "/a/b.pdf") == "SafePDF is showing b.pdf (/a/b.pdf) - this line \
  is drawn by SafePDF, never by the document"
#guard identityLine (some "/d/x\u202Eftp.pdf") == "SafePDF is showing x ftp.pdf (/d/x ftp.pdf) - \
  this line is drawn by SafePDF, never by the document"

/-- Whether the identity line is shown: a document is open and has the window in full screen
or hides parts of it (toolbar, menubar or scroll bars), where it could imitate another
application or a system dialog over the whole window. -/
def State.showsIdentity (s : State) : Bool :=
  s.doc.isSome && (s.fullScreen || s.hidden != (false, false, false))

#guard !({} : State).showsIdentity && !({ fullScreen := true } : State).showsIdentity

/-- Task 12.5: shows (with the current file) or hides the identity line `.ident`, a strip of
the viewer's own window above the status line, outside the page canvas, so nothing the
document draws can cover or imitate it in place (`identityLine`, `State.showsIdentity`).
`setFullScreen` calls it before the window enters full screen, `applyChrome` after hiding. -/
def syncIdentity (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let packed := (← run ["winfo", "manager", ".ident"]) == "pack"
  if s.showsIdentity then
    discard <| run [".ident", "configure", "-text", identityLine s.path]
    if !packed then
      discard <| run ["pack", ".ident", "-side", "bottom", "-fill", "x", "-after", ".statusline"]
  else if packed then
    discard <| run ["pack", "forget", ".ident"]

/-- Shows or hides the toolbar, the menubar and the scroll bars (task 9.r8,
`/ViewerPreferences /HideToolbar`, `/HideMenubar`, `/HideWindowUI`; `(false, false, false)`
shows them all). On aqua the menubar cannot be removed (Tk keeps a default one there). Task
12.5: the identity line follows (`syncIdentity`). -/
def applyChrome (st : IO.Ref State) (hidden : Bool × Bool × Bool) : App Unit := do
  let (tb, mb, ui) := hidden
  let old := (← App.getRef st).hidden
  if old == hidden then return
  if tb != old.1 then
    if tb then discard <| run ["pack", "forget", ".bar"]
    else discard <| run ["pack", ".bar", "-side", "top", "-fill", "x", "-before", ".barline"]
  if mb != old.2.1 then
    discard <| run [".", "configure", "-menu", if mb then "" else Menu.barPath]
  if ui != old.2.2 then
    if ui then discard <| run ["grid", "remove", ".ys", ".xs"]
    else discard <| run ["grid", ".ys", ".xs"]
  discard <| run ["::safepdf::resizeSoon"]
  App.modifyRef st ({ · with hidden })
  syncIdentity st

/-- Enters or leaves full screen (task 9.r8, `/PageMode /FullScreen`): `wm attributes .
-fullscreen`. Leaving applies the document's `/NonFullScreenPageMode` to the sidebar (task
9.r9: UseThumbs opens the thumbnails). Task 12.5: the identity line is shown before the window
enters full screen and hidden after it leaves (`syncIdentity`). -/
def setFullScreen (st : IO.Ref State) (on : Bool) : App Unit := do
  let s ← App.getRef st
  if on == s.fullScreen then return
  discard <| run ["::safepdf::resizeSoon"]
  App.modifyRef st ({ · with fullScreen := on })
  if on then syncIdentity st
  discard <| run ["wm", "attributes", ".", "-fullscreen", if on then "1" else "0"]
  if !on then syncIdentity st
  if !on && s.doc.isSome then
    showSidebar st (Sidebar.onLoad (some s.afterFullScreen) (contentOf s))

/-- The view a document without open settings gets (task 9.r8): the default view mode, left
to right, Automatic Zoom, full window UI, no document title, no notes. -/
def resetOpenView (st : IO.Ref State) : App Unit := do
  setFullScreen st false
  applyChrome st (false, false, false)
  App.modifyRef st fun s => { s with scroll := s.defaultView.1, spread := s.defaultView.2, rtl := false,
                                     zoomSel := .auto, docTitle := none, openNote := "",
                                     afterFullScreen := .useNone }
  syncViewVars (← App.getRef st)

/-- `/FitWindow` (task 9.r8): sizes the window so that the canvas shows page `p` at the zoom
choice's percentage (100 % for the fit choices), both pages of a spread side by side, at most
90 % of the screen. -/
def fitWindow (st : IO.Ref State) (doc : Opened) (p : Nat) : App Unit := do
  let s ← App.getRef st
  let some page := doc.pages[p]? | return
  let (pw, ph) := View.boxSize (rotAdd page.rotate s.rot) page.box
  let (fw, fh) := View.fitBox s.spread pw ph
  let pct := match s.zoomSel with | .pct q => q | _ => 100
  let z := View.pctZoom pct s.scaling
  let cw := (fw * z).ceil.toNat + 2 * View.margin + (if s.spread == .none then 0 else View.pageGap)
  let ch := (fh * z).ceil.toNat + 2 * View.margin
  let num (w : String) : App (Option Nat) := return (← run ["winfo", w, "."]).toNat?
  let (some ww, some wh, some sw, some sh) :=
    (← num "width", ← num "height", ← num "screenwidth", ← num "screenheight") | return
  let w := min (sw * 9 / 10) (cw + (ww - s.canvasW))
  let h := min (sh * 9 / 10) (ch + (wh - s.canvasH))
  discard <| run ["wm", "geometry", ".", s!"{max w 480}x{max h 240}"]

/-- `/CenterWindow` (task 9.r8): puts the window in the middle of the screen. -/
def centerWindow : App Unit := do
  discard <| run ["update", "idletasks"]
  let get (w : String) : App Nat := return ((← run ["winfo", w, "."]).toNat?).getD 0
  let (ww, wh, sw, sh) := (← get "width", ← get "height", ← get "screenwidth", ← get "screenheight")
  discard <| run ["wm", "geometry", ".", s!"+{(sw - ww) / 2}+{(sh - wh) / 2}"]

/-- The status note while the document's preferences hide parts of the window. -/
def hiddenNote : String := "the document hides parts of the window (Escape shows them)"

/-- The status note while the document is shown in full screen. -/
def fullScreenNote : String := "full screen (Escape leaves)"

/-- **Applies the document's open settings** (task 9.r8, `Core.Doc.OpenSettings.read`; since
task 13.14a read by the worker: `docFacts`, `OpenFacts.toSettings`) to the
state `resetOpenView` left: `/PageLayout` → view mode, `/Direction /R2L` → right-to-left
spreads, `/OpenAction` (a destination or a GoTo action only, never anything else) → page, zoom
and position, `/DisplayDocTitle` → the window title from `/Title`, the hiding preferences,
`/FullScreen`. Returns the page mode (for the outline), the viewer preferences (FitWindow and
CenterWindow are applied by `openWith` once the outline is laid out) and the notes for the
status line (what was not honoured). -/
def applyOpenSettings (st : IO.Ref State) (doc : Opened) :
    App (Option Core.Doc.OpenSettings.PageMode × Core.Doc.OpenSettings.Prefs × List String) := do
  let o := doc.facts.openSettings.toSettings doc.pages.size
  let pr := o.prefs
  if let some l := o.layout then
    let (sc, sp) := View.modesOf l
    App.modifyRef st ({ · with scroll := sc, spread := sp })
  let docTitle := if pr.displayDocTitle then
      (o.title.map Links.textString).filter (·.any (· != ' ')) else none
  App.modifyRef st fun s => { s with rtl := pr.direction == .r2l, docTitle,
                                     afterFullScreen := pr.nonFullScreen }
  if let some d := o.dest then
    if let some j := Links.jumpOf d then
      let z := Core.Doc.OpenSettings.zoomOf d.fit
      App.modifyRef st fun s => { s with page := j.page, pending := some (.dest j.left j.top),
                                         zoomSel := Toolbar.zoomChoiceOf z s.zoomSel }
  syncViewVars (← App.getRef st)
  applyChrome st (pr.hideToolbar, pr.hideMenubar, pr.hideWindowUI)
  let mut notes := o.issues.map (·.message)
  if pr.hideToolbar || pr.hideMenubar || pr.hideWindowUI then
    notes := notes ++ [hiddenNote]
  if o.mode == some .fullScreen then
    notes := notes ++ [fullScreenNote]
    -- Task 10.13: the note is stored before the window enters full screen: on Aqua that
    -- renders (and rebuilds the status line from `openNote`) at once, so storing it later
    -- left the old text until the next update. `openWith` stores the same value again.
    App.modifyRef st ({ · with openNote := String.join (notes.map ("; " ++ ·)) })
    setFullScreen st true
  return (o.mode, pr, notes)

/-- Escape's window part (task 9.r8): leaves full screen, else shows what the document's
viewer preferences hid. Returns whether it did anything. -/
def escapeWindow (st : IO.Ref State) : App Bool := do
  let s ← App.getRef st
  -- The status notes that told how to get here are done.
  App.modifyRef st fun s => { s with openNote := ((s.openNote.replace s!"; {fullScreenNote}" "").replace
                                     s!"; {hiddenNote}" "") }
  if s.fullScreen then
    setFullScreen st false
    return true
  if s.hidden != (false, false, false) then
    applyChrome st (false, false, false)
    setStatus "toolbar, menu bar and scroll bars shown"
    return true
  return false

/-! ## The document worker at open and close (task 12.2c) -/

/-- Display text from the worker (outline titles, names): unsafe characters
(`Links.unsafeChar`: controls, bidi overrides) as spaces, at most `Links.maxTitle` characters,
as `Links.textString` does for the titles read in this process. -/
def safeText (s : String) : String :=
  String.ofList ((s.toList.take Links.maxTitle).map fun c => if Links.unsafeChar c then ' ' else c)

/-- What activating an outline item of the worker does (as `Links.actionOf`; a URI is shown
percent-encoded by `Links.uriText`). -/
def actionOfTarget : Worker.Protocol.Target → Links.Action
  | .none => .none
  | .page i f => let (l, t) := Links.fitPos f; .goto ⟨i, l, t⟩
  | .danglingDest _ => .badPage
  | .unresolved n => .unresolved (safeText n)
  | .uri u => .uri (Links.uriText u.toUTF8.toList)
  | .action k => if k == "URI" then .other "URI (no address)" else .other (Links.uriText k.toUTF8.toList)

/-- An outline item of the worker as an outline entry (as `Links.outlineEntries`). -/
def entryOfItem (it : Worker.Protocol.OutlineItem) : Links.Entry :=
  { title := safeText it.title, depth := it.depth,
    isOpen := match it.count with | some c => decide (0 < c) | none => false,
    action := actionOfTarget it.target }

/-- No document any more (a failed open, Close): the worker is stopped, and an open or outline
still awaited is dropped. -/
def workerStop (st : IO.Ref State) : App Unit := do
  previewStop st
  App.modifyRef st fun s => { s with srcSerial := s.srcSerial + 1, workerSrc := none, opening := none,
                                     outlineTask := none }
  if let some ses := (← App.getRef st).worker then ses.setDoc none

/-- The deadline as text (`20 s`, or milliseconds when not whole seconds). -/
def deadlineText (deadlineMs : Nat) : String :=
  if deadlineMs % 1000 == 0 then s!"{deadlineMs / 1000} s" else s!"{deadlineMs} ms"

/-- **The outline of the worker's reply** (task 13.14a): the entries, or the note `outline
unavailable: …` — no outline is read in this process after a worker failure (ledger Decision
13.12); `none` when the request was cancelled (another document). -/
def outlineOfReply : Worker.Reply → Option (Except String (Array Links.Entry))
  | .response (.outline items) _ => some (.ok (Links.clampDepths 0 (items.map entryOfItem)).toArray)
  | .response (.error _ m) _ => some (.error s!"outline unavailable: {m}")
  | .response _ _ => some (.error "outline unavailable: the document worker answered with another message")
  | .failed .timeout => some (.error "outline unavailable: the document took too long")
  | .failed e => some (.error s!"outline unavailable: the document worker stopped: {failText e}")
  | .cancelled => none

/-- **Why an open through the worker failed** (task 13.14a): `cannot open: the document took
too long (…)` after the deadline (the worker was killed; the next open starts a fresh one), the
worker's own message for a document it could not open, and a hint when the worker ended before
answering (a worker that cannot confine itself exits before it reads a request). -/
def openFailText (deadlineMs : Nat) : Worker.Reply → String
  | .failed .timeout =>
    s!"cannot open: the document took too long (no answer within {deadlineText deadlineMs}; \
      its worker was stopped)"
  | .failed (.exited d) =>
    if d.startsWith "end of output" then
      s!"cannot open: the document worker stopped before it answered ({d}; a worker that \
        cannot confine itself on this system stops at once)"
    else s!"cannot open: {d}"
  | .failed e => s!"cannot open: the document worker stopped: {failText e}"
  | .response (.error _ m) _ => s!"cannot open: {m}"
  | .response _ _ => "cannot open: the document worker answered with another message"
  | .cancelled => "cannot open: cancelled"

/-- Waits for `t` at most `ms` milliseconds (`none`: until it is done). -/
def waitTask {α : Type} (t : Task α) (ms : Option Nat) : App Unit := do
  match ms with
  | none => discard <| App.wait t
  | some ms =>
    let deadline := (← App.monoMsNow) + ms
    while !(← App.hasFinished t) && (← App.monoMsNow) < deadline do App.sleep 1

/-- Schedules an `openPoll` event (`checkOpen`) while an open, an outline or a preview (task
13.14b) is awaited. -/
def ensureOpenPoll (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if (s.opening.isSome || s.outlineTask.isSome || s.previewAsk.isSome) && !s.openPollQueued then
    App.modifyRef st ({ · with openPollQueued := true })
    discard <| run ["after", toString pollMs, "::safepdf::emit openPoll"]

/-- **Shows the outline that arrived after the open** (task 13.14a, `checkOpen`): fills the
panel and its button; on a first open (`mode`: the document's page mode) whose sidebar is still
closed, opens the sidebar as the page mode says now that the outline is known
(`Sidebar.onLoad`). A failure only adds its note (`outline unavailable: …`) to the status line. -/
def applyOutline (st : IO.Ref State) (r : Except String (Array Links.Entry))
    (mode : Option (Option Core.Doc.OpenSettings.PageMode)) : App Unit := do
  match r with
  | .error note =>
    App.modifyRef st fun s => { s with openNote := s.openNote ++ "; " ++ note }
    setStatus s!"{← run [".status", "cget", "-text"]}; {note}"
  | .ok es =>
    App.modifyRef st ({ · with outline := es })
    fillOutline st
    syncPanelButtons st
    let s ← App.getRef st
    if let some m := mode then
      if !s.outlineShown && !es.isEmpty then
        if let some p := Sidebar.onLoad m (contentOf s) then
          showSidebar st (some p)
          refresh st

/-- Moves to page `p` (clamped to the document), scrolled to `where`, and refreshes. -/
def goTo (st : IO.Ref State) (p : Nat) (whereTo : ScrollTo := .top) : App Unit := do
  let s ← App.getRef st
  if s.pageCount == 0 then return
  let p := min p (s.pageCount - 1)
  if p != s.page then
    let keep := s.scroll == .vertical
    App.modifyRef st ({ · with page := p, pending := some whereTo, sel := if keep then s.sel else none,
                               pressPt := none, hover := none, wheel := {},
                               markSel := if keep then s.markSel else none })
    discard <| run [".c", "configure", "-cursor", ""]
    refresh st

/-- **Fills the window from an opened document** (task 13.14a; before it the `.ok` branch of
`openWith`): the saved marks (`Marks.Store.load` of the facts' marks: restored with their ids,
saved), page labels, the attachments list, the layers, the outline when it is there
(`outline`; else `outlineT` is awaited by `checkOpen`), the open settings (not on the reopen
after a save, `keepView`), the sidebar, `/FitWindow` and `/CenterWindow`, then the first
layout; `after` runs last. Nothing here parses: everything comes from `doc.facts`. -/
def finishOpen (st : IO.Ref State) (path : String) (g : Grant) (doc : Opened) (keepView : Bool)
    (prevOC : Option Core.Doc.OptionalContent.State) (wasShown : Bool)
    (outline : Option (Except String (Array Links.Entry))) (outlineT : Option (Task Worker.Reply))
    (after : Option AfterOpen) : App Unit := do
  let n := doc.pages.size
  -- Our marks already in the file (task 9.5c): restored with their ids, saved.
  let marks := Marks.Store.load doc.facts.marks
  App.modifyRef st ({ · with doc := some doc, grant := some g, texts := Array.replicate n none,
                             marks, markHist := Marks.History.start marks.marks })
  App.modifyRef st ({ · with labels := (doc.facts.pages.map (·.label)).toArray,
                             links := Array.replicate n none })
  -- Task 9.r10: the attachments, listed without decoding any.
  let att := doc.facts.attachments
  App.modifyRef st ({ · with attList := att.entries.toArray, attIcons := att.icons,
                             attStatus := Array.replicate att.entries.length none })
  fillAttachments st
  -- Task 9.r11b: the layers, in the document's default state (kept on the reopen after a
  -- save).
  loadLayers st doc prevOC
  -- Task 13.14a: the outline when it is already there; else it arrives through `checkOpen`.
  let olNote : List String ← match outline with
    | some (.ok es) => App.modifyRef st ({ · with outline := es }); pure []
    | some (.error m) => pure [m]
    | none => pure []
  fillOutline st
  -- Task 9.r8: the document's open settings, on every open except the reopen after a save
  -- (`keepView`: the user's view stays, outline included).
  let (mode, prefs, notes) ← if keepView then pure (none, {}, [])
    else applyOpenSettings st doc
  if outline.isNone then
    if let some t := outlineT then
      App.modifyRef st fun s => { s with outlineTask := some (s.gen, t, if keepView then none else some mode) }
  -- Before anything lays the window out: a `<Configure>` refresh shows the status line.
  let wNote := (← App.getRef st).workerNote
  let notes := notes ++ olNote ++ (if wNote.isEmpty then [] else [wNote])
  App.modifyRef st ({ · with openNote := String.join (notes.map ("; " ++ ·)) })
  -- Task 9.r9: the panel buttons for this document, the sidebar as the page mode says.
  let s1 ← App.getRef st
  let content := contentOf s1
  syncPanelButtons st
  showSidebar st (if keepView then (if wasShown then some (Sidebar.pick s1.panel content)
      else none)
    else Sidebar.onLoad mode content)
  let readCanvas : App Unit := do
    discard <| run ["update", "idletasks"]
    if let (some w, some h) := ((← run ["winfo", "width", ".c"]).toNat?,
        (← run ["winfo", "height", ".c"]).toNat?) then
      if w ≥ 2 && h ≥ 2 then App.modifyRef st ({ · with canvasW := w, canvasH := h })
  -- Lay the window out again so that the first render uses the canvas size beside the
  -- outline panel.
  readCanvas
  if !(← App.getRef st).fullScreen then
    if prefs.fitWindow then
      fitWindow st doc (← App.getRef st).page
      readCanvas
    if prefs.centerWindow then centerWindow
  if n == 0 then
    refresh st
    setStatus s!"{path}: the document has no pages"
  else
    refresh st
    if marks.marks.size > 0 then
      setStatus s!"{← run [".status", "cget", "-text"]}; {marks.marks.size} saved marks \
        restored from the file"
  if let some a := after then
    goTo st a.page
    setStatus a.status
  ensureOpenPoll st

/-- **Shows the pages from a new preview** (task 13.14b; task 9.5g before): `pb` the preview's
bytes (`none`: the document itself again) — a new generation, the render cache and the photos
dropped, the preview session given the new bytes (`previewSerial`) or its worker stopped. -/
def applyPreview (st : IO.Ref State) (pb : Option ByteArray) : App Unit := do
  App.modifyRef st fun s => { s with preview := pb, view := none, gen := s.gen + 1,
                                     cache := ({ budget := Budget.ceilings.cacheBytes } : View.RenderCache),
                                     shown := none, previewSerial := s.previewSerial + 1 }
  if pb.isNone then
    App.modifyRef st ({ · with previewSrc := none })
    if let some p := (← App.getRef st).previewWorker then p.setDoc none
  for (p, _) in (← App.getRef st).photos do dropPhoto st p
  refresh st

/-- **Takes the document worker's preview** when it arrived (task 13.14b; `updatePreview` and the
`openPoll` event): `bytes ++ update` becomes the preview (`applyPreview`; no update: the
document itself), an error goes to the status line (the pages stay as they are; Save would
report the same error); a reply for another document is dropped. Returns whether the pages
changed. -/
def checkPreview (st : IO.Ref State) : App Bool := do
  let s ← App.getRef st
  let some pa := s.previewAsk | return false
  if !(← App.hasFinished pa.task) then
    ensureOpenPoll st
    return false
  App.modifyRef st ({ · with previewAsk := none })
  let reply ← App.wait pa.task
  let s ← App.getRef st
  let some o := s.doc | return false
  if s.srcSerial != pa.src then return false
  let deadline := (s.worker.map (·.cfg.deadlineMs)).getD workerDeadlineMs
  match reply with
  | .response (.preview none) _ =>
    applyPreview st none
    return true
  | .response (.preview (some u)) _ =>
    let pb := o.bytes ++ u
    if pb.size > limits.maxInputBytes then
      setStatus s!"cannot show the change of a saved mark: {renderError (.limitExceeded .inputBytes)}"
      return false
    applyPreview st (some pb)
    return true
  | .cancelled => return false
  | r =>
    setStatus s!"cannot show the change of a saved mark: {r.text deadline}"
    return false

/-- **Takes the answers of an open and of the outline** (task 13.14a; the `openPoll` event and
`openWith`): a `docFacts` answer fills the window (`finishOpen`) and asks for the outline
(only now: a request queued behind a failed open would start another worker for the dead
document), waited for at most `outlineWait` (`none`: until it is there; the `openPoll` event
waits not at all); any other end of the open — the deadline (`cannot open: the document took
too long …`), a document the worker could not open, a worker that stopped — leaves no document
and says why (`openFailText`); the next open starts a fresh worker. An answer for an open that
was superseded (another file, Close) is dropped. An outline that arrived is shown
(`applyOutline`). -/
def checkOpen (st : IO.Ref State) (outlineWait : Option Nat := some 0) : App Unit := do
  App.modifyRef st ({ · with openPollQueued := false })
  let s ← App.getRef st
  if let some po := s.opening then
    if ← App.hasFinished po.facts then
      App.modifyRef st ({ · with opening := none })
      let reply ← App.wait po.facts
      if (← App.getRef st).srcSerial == po.serial then
        match reply with
        | .response (.docFacts f) _ =>
          let outlineT ← match s.worker with
            | some ses => some <$> (Prod.snd <$> ses.submit po.serial .outline 0)
            | none => pure none
          let outline ← match outlineT with
            | some t =>
              waitTask t outlineWait
              if ← App.hasFinished t then pure (outlineOfReply (← App.wait t)) else pure none
            | none => pure none
          finishOpen st po.path po.grant (Opened.ofFacts po.bytes f) po.keepView po.prevOC
            po.wasShown outline outlineT po.after
        | r =>
          let deadline := (s.worker.map (·.cfg.deadlineMs)).getD workerDeadlineMs
          workerStop st
          refresh st
          setStatus s!"{po.path}: {openFailText deadline r}"
  let s ← App.getRef st
  if let some (g, t, mode) := s.outlineTask then
    if ← App.hasFinished t then
      App.modifyRef st ({ · with outlineTask := none })
      if g == s.gen then
        if let some r := outlineOfReply (← App.wait t) then applyOutline st r mode
  -- Task 13.14b: a preview of edited saved marks that arrived.
  discard <| checkPreview st
  ensureOpenPoll st

/-- Opens the document whose bytes `load` reads, under the name `path` (task 13.14a: **no parse
in this process**). A failure (`load`'s message, e.g. `cannot read: …`) ends up in the status
line with an empty page. Used by `openFile`.

The bytes go to the document worker (a new `srcSerial`, a fresh worker process), which is asked
for the document facts (`docFacts`, priority 0; then the outline, `checkOpen`). The event waits for
the facts at most `State.openWaitMs` (100 ms, as `showNow` waits for a render; smoke mode: until
they are there), then the window keeps running: `checkOpen` (the `openPoll` event) fills it from
the facts when they arrive (`finishOpen`), or says why the open failed — after the worker
deadline `cannot open: the document took too long`, and the next file opens in a fresh worker.
The outline is shown when it arrives (asynchronous; no event waits for it beyond the same
budget). Without a worker session a release build refuses the open with the reason
(`State.workerNote`: no worker executable); only the in-process fallback (`State.inProcess`,
the development build `viewer-dev`) parses here (`Fallback.Ops.openDoc`, task 13.16: through
`State.inproc`).

Task 9.r8: every open starts from the default view (`resetOpenView`: the start-up view mode,
Automatic Zoom, page 1, full window UI) and applies the document's open settings
(`applyOpenSettings`), so nothing carries over from the previous file. With `keepView` (the
reopen after Save) the user's view mode, zoom, outline and window stay as
they were and the document's settings are not applied again. `after` runs once the document is
shown (the reopen after a save goes to its page and reports there). On success `State.grant`
becomes `g` (task 17.4b: Save reads and writes the opened file through it). -/
def openWith (st : IO.Ref State) (g : Grant) (load : App (Except String ByteArray))
    (keepView : Bool := false) (after : Option AfterOpen := none) : App Unit := do
  let path := g.path
  let wasShown := (← App.getRef st).outlineShown
  -- Task 9.r11b: the reopen after a save keeps the layers' state.
  let curOC := (← App.getRef st).oc
  let prevOC := if keepView then curOC else none
  if !keepView then resetOpenView st
  clearThumbs st
  let t0 ← App.monoNanosNow
  App.modifyRef st ({ · with thRendered := 0, thFirstNs := none, thOpenNs := t0 })
  previewStop st
  App.modifyRef st fun s => { s with path := some path, grant := none, doc := none, parsed := none,
                                     view := none, page := 0, shown := none, opening := none,
                                     outlineTask := none }
  App.modifyRef st fun s => { s with gen := s.gen + 1, cache := ({ budget := Budget.ceilings.cacheBytes } : View.RenderCache), pending := some .top,
                                     texts := #[], sel := none, pressPt := none, hit := none,
                                     labels := #[], outline := #[], links := #[], hover := none,
                                     history := {}, marks := {}, markSel := none, markHist := {},
                                     slots := #[], layoutKey := none, ownTop := none, ftEdit := none,
                                     inkSession := none, inkStroke := none, moveFrom := none,
                                     attList := #[], attIcons := [], attStatus := #[],
                                     ocCfg := none, oc := none, lyRows := [] }
  clearPages st
  discard <| run ["::safepdf::attClear"]
  fillLayers st
  discard <| run ["::safepdf::noteClose"]
  App.modifyRef st ({ · with noteMode := .closed })
  discard <| run ["destroy", ".c.ft"]
  discard <| run [".c", "delete", "ftedit", "inkcur"]
  fillOutline st
  showOutline st false
  App.modifyRef st ({ · with toggleShown := none })
  let fail (msg : String) : App Unit := do
    workerStop st
    refresh st
    setStatus s!"{path}: {msg}"
  match ← load with
  | .error msg => fail msg
  | .ok bytes =>
    if bytes.size > limits.maxInputBytes then
      fail s!"cannot open: {renderError (.limitExceeded .inputBytes)}"
      return
    let s ← App.getRef st
    if let some ops := s.inproc then
      -- The in-process fallback (the development build without a worker): parsed here.
      workerStop st
      match ← App.lazy fun _ => ops.openDoc limits bytes with
      | .error m => fail s!"cannot open: {m}"
      | .ok (d, facts) =>
        App.modifyRef st ({ · with parsed := some d })
        let outline ← App.lazy fun _ => ops.outline limits d
        finishOpen st path g (Opened.ofFacts bytes facts) keepView prevOC wasShown
          (some (.ok outline)) none after
      return
    let some ses := s.worker
      | fail s!"cannot open: {s.workerNote}"
    App.modifyRef st fun s => { s with srcSerial := s.srcSerial + 1 }
    let serial := (← App.getRef st).srcSerial
    ses.setDoc (some (serial, bytes, true))
    App.modifyRef st ({ · with workerSrc := some serial })
    let (_, facts) ← ses.submit serial .docFacts 0
    let started ← App.monoMsNow
    App.modifyRef st ({ · with opening := some { serial, path, grant := g, bytes, facts, keepView,
                                                 prevOC, wasShown, started, after } })
    setStatus s!"opening {baseName path}…"
    let budget := s.openWaitMs
    waitTask facts budget
    let used := (← App.monoMsNow) - started
    checkOpen st (budget.map fun ms => ms - min ms used)

/-- Opens the file of the grant `g` (an open dialog's answer, the command line, or the file a
save wrote; task 17.4b): its bytes read through the grant with the cap (`Op.readFile`: at most
`Limits.maxInputBytes`, task 12.1), then `openWith` (task 13.14a: the document worker parses
them, not this process). `after` runs once the document is shown. -/
def openFile (st : IO.Ref State) (g : Grant) (keepView : Bool := false)
    (after : Option AfterOpen := none) : App Unit := do
  openWith st g (keepView := keepView) (after := after) <|
    App.tryCatch (do
        let dir : Bool ← App.perform (.query .isDir g.path)
        if dir then return .error "cannot read: is a directory"
        match ← App.perform (.readFile g limits.maxInputBytes .inputBytes) with
        | .ok bytes => return .ok bytes
        | .error e => return .error s!"cannot open: {renderError e}")
      fun e => return .error s!"cannot read: {e}"

/-- Remembers the page point at window position `(wx, wy)` of the canvas (on the page under
it, task 9.3), so that the next refresh keeps it there (C2 anchoring). Nothing when no page is
shown. -/
def anchorAt (st : IO.Ref State) (wx wy : Nat) : App Unit := do
  let some (pg, p) ← pagePointAt st wx wy | return
  App.modifyRef st ({ · with pending := some (.anchor pg wx wy p) })

/-- The window position to anchor at: the given one, else the canvas centre. -/
def anchorPos (s : State) (pos : Option (Nat × Nat)) : Nat × Nat :=
  pos.getD (s.canvasW / 2, s.canvasH / 2)

/-- Changes the zoom mode, keeping the page point at `pos` (default: the window centre)
in place. -/
def setMode (st : IO.Ref State) (zoomSel : Toolbar.ZoomChoice) (pos : Option (Nat × Nat)) :
    App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  let (wx, wy) := anchorPos s pos
  anchorAt st wx wy
  App.modifyRef st ({ · with zoomSel })
  refresh st

/-- Handles `zoom in|out|actual|fitpage|fitwidth|auto ?X Y?` and `zoom choose KEY` (the zoom
drop-down, `Toolbar.ZoomChoice.ofKey`). -/
def zoom (st : IO.Ref State) (what : String) (pos : Option (Nat × Nat)) : App Unit := do
  let s ← App.getRef st
  -- The current effective (quantised) zoom: the fixed percentage's, or the one a fit mode
  -- came out at. Zoom in/out step on it (task 10.12, `View.stepInZ`/`stepOutZ`): the result
  -- is always strictly larger/smaller; at the end of the range nothing changes.
  let cur := match s.zoomSel.mode with
    | some (.scale p) => View.pctZoom p s.scaling
    | _ => s.shownZoom
  match what with
  | "in" => if let some p := View.stepInZ cur s.scaling then setMode st (.pct p) pos
  | "out" => if let some p := View.stepOutZ cur s.scaling then setMode st (.pct p) pos
  | "actual" => setMode st .actual pos
  | "fitpage" => setMode st .pageFit pos
  | "fitwidth" => setMode st .pageWidth pos
  | "auto" => setMode st .auto pos
  | _ => setStatus s!"internal: unknown zoom {what}"

/-- Handles `zoom choose KEY` from the zoom drop-down. -/
def zoomChoose (st : IO.Ref State) (key : String) : App Unit := do
  match Toolbar.ZoomChoice.ofKey key with
  | some c => setMode st c none
  | none => setStatus s!"internal: unknown zoom choice {key}"

/-- Handles `wheel AXIS KIND D` (task 9.2): a wheel or trackpad delta `D` of kind `KIND`
(`notch`, `line`, `pixel`; `View.WheelKind`) on axis `x` or `y`. `View.wheelStep` decides:
scroll within the page (small deltas accumulate), or, on the vertical axis after reaching the
edge and pushing on past it by `View.wheelThreshold`, turn to the top of the next page (spread)
or the bottom of the previous one, as the keys do. In the vertical modes the wheel only
scrolls (task 9.3). Task 9.r1: each axis has its own state (`View.Wheels`), no event is
swallowed after a turn, and the push beyond the threshold stays owed to the new page (kept
across `goTo`, which resets the wheel); a turn at either end of the document owes nothing. -/
def wheel (st : IO.Ref State) (axis kindS dS : String) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || s.shown.isNone then return
  let some d := dS.toInt? | return
  let kind : View.WheelKind ← match kindS with
    | "notch" => pure .notch
    | "line" => pure .line
    | "pixel" => pure .pixel
    | _ => return
  let isY := axis == "y"
  let some (a, b) := viewFracs (← run [".c", if isY then "yview" else "xview"]) | return
  let region := if isY then s.regionH else s.regionW
  let r : Rat := region
  let top := (a * r + 1 / 2).floor.toNat
  let view := ((b - a) * r + 1 / 2).floor.toNat
  let now ← App.monoMsNow
  -- In the vertical modes the wheel simply scrolls the whole document (task 9.3).
  let (w, act) := View.wheelStep (if isY then s.wheel.y else s.wheel.x) now
    (View.wheelPixels kind d view) (isY && s.scroll == .page) top view region
    (View.wheelThreshold kind view (region - view))
  let save (w : View.Wheel) : App Unit :=
    App.modifyRef st fun s => { s with wheel := if isY then { s.wheel with y := w } else { s.wheel with x := w } }
  match act with
  | .none => save w
  | .scrollTo p =>
    save w
    -- Tk rounds `moveto` to the nearest pixel, so the fraction p / region lands on p.
    discard <| run [".c", if isY then "yview" else "xview", "moveto",
      fmtFracFine ((p : Rat) / (max region 1 : Nat))]
    viewChanged st
  | .next =>
    let q := View.nextPage s.spread s.pageCount s.page
    if q != s.page then
      goTo st q .top
      save w
    else save { w with acc := 0 }
  | .prev =>
    let q := View.prevPage s.spread s.page
    if q != s.page then
      goTo st q .bottom
      save w
    else save { w with acc := 0 }

/-- Rotates the view by a quarter turn (`cw` or `ccw`), keeping the window centre's page
point at the centre. -/
def rotate (st : IO.Ref State) (cw : Bool) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  let (wx, wy) := anchorPos s none
  anchorAt st wx wy
  App.modifyRef st fun s => { s with rot := if cw then View.rotCw s.rot else View.rotCcw s.rot }
  refresh st

/-- Handles `viewMode scroll KEY` / `viewMode spread KEY` (task 9.3; View menu and the overflow
menu's radio entries) and `viewMode view KEY` (task 9.r4, the toolbar's view-mode drop-down,
`Toolbar.ViewChoice.modes`): switches the scroll mode (`page`, `vertical`), the spread mode
(`none`, `odd`, `even`) or both, keeping the current page, shown from its top. The radio
variables (`Menu.scrollVar`, `Menu.spreadVar`, the drop-down's `::safepdf::viewSel` with its
icon) and `::safepdf::continuous` (which makes key scrolling report `viewChanged`) are set to
the state whatever happens, so the View menu, the `»` menu and the drop-down agree. -/
def setViewMode (st : IO.Ref State) (what key : String) : App Unit := do
  let s ← App.getRef st
  let s' := match what with
    | "scroll" => (View.ScrollMode.ofKey key).map fun m => { s with scroll := m }
    | "spread" => (View.SpreadMode.ofKey key).map fun m => { s with spread := m }
    | "view" => (Toolbar.ViewChoice.ofKey key).map fun (c : Toolbar.ViewChoice) =>
      let (sc, sp) := c.modes s.spread
      { s with scroll := sc, spread := sp }
    | _ => none
  let changed := match s' with
    | some s' => s.doc.isSome && (s'.scroll != s.scroll || s'.spread != s.spread)
    | none => false
  if changed then
    if let some s' := s' then
      App.modifyRef st ({ · with scroll := s'.scroll, spread := s'.spread, pending := some .top,
                                 wheel := {} })
  let s ← App.getRef st
  discard <| run ["set", Menu.scrollVar, s.scroll.key]
  discard <| run ["set", Menu.spreadVar, s.spread.key]
  discard <| run ["set", "::safepdf::continuous", if s.scroll == .vertical then "1" else "0"]
  showViewChoice s s.doc.isSome
  if changed then refresh st

/-! ## Saving (task 9.5c) -/

/-- After an edit of the marks (task 9.5g): when saved marks changed, renders the pages again
from the preview (the document as the next save writes those edits); else from the document
itself. Task 13.14b: the document worker makes the preview (`preview`, priority 0, a newer
edit cancels an older request) and answers its update; the window waits for it at most
`State.openWaitMs` (smoke mode: until it is there), then `checkPreview` (the `openPoll` event)
shows it when it arrives: `bytes ++ update`, rendered by the second worker session
(`workerFor`), while text and links keep coming from the document's session. Only the
in-process fallback (`State.inProcess`) previews on its parse (`Save.preview`). On a preview
error the pages stay as they are and the status line says why (Save would report the same
error). Returns whether the pages changed now. -/
def updatePreview (st : IO.Ref State) : App Bool := do
  let s ← App.getRef st
  let some o := s.doc | return false
  let had := s.previewing || s.previewAsk.isSome
  let edited := !s.marks.changedSaved.isEmpty || !s.marks.deletedSaved.isEmpty
  if !edited && !had then return false
  let date ← nowDate
  if let some ops := s.inproc then
    -- The in-process fallback (the development build without a worker): its own parse.
    let some doc := s.parsed | return false
    let mut v : Option Doc := none
    if edited then
      match ← App.lazy fun _ => ops.preview limits doc s.marks date with
      | .ok v' => v := v'
      | .error e =>
        setStatus s!"cannot show the change of a saved mark: {e}"
        return false
    App.modifyRef st fun s => { s with view := v, gen := s.gen + 1,
                                       cache := ({ budget := Budget.ceilings.cacheBytes } : View.RenderCache),
                                       shown := none, srcSerial := s.srcSerial + 1 }
    for (p, _) in (← App.getRef st).photos do dropPhoto st p
    refresh st
    return true
  if let some pa := s.previewAsk then
    if let some ses := s.worker then ses.cancel pa.id
    App.modifyRef st ({ · with previewAsk := none })
  if !edited then
    applyPreview st none
    return true
  let some (ses, src) ← workerForText st o | return false
  let (id, task) ← ses.submit src (.preview s.marks date) 0
  App.modifyRef st ({ · with previewAsk := some { src, id, task } })
  waitTask task s.openWaitMs
  checkPreview st

/-- Asks `msg` in a Tk message box of `type` (`yesno`, `yesnocancel`) titled `title`
(`::safepdf::ask`; smoke mode answers with `::safepdf::autoAnswer`). Returns `yes`, `no` or
`cancel`. A question whose answer authorizes a write is `chooseGrant` instead. -/
def ask (type title msg : String) : App String := run ["::safepdf::ask", type, title, msg]

/-- Whether two paths name the same file (resolved when they exist, else compared as text;
both must be paths the monitor lets the viewer ask about: granted paths). -/
def samePath (a b : String) : App Bool := do
  let r (p : String) : App String :=
    App.tryCatch (App.perform (.query .realPath p)) fun _ => pure p
  return (← r a) == (← r b)

/-- The writable grant this session already wrote `path` with (a further save into it asks
nothing), if any. -/
def ownGrant (st : IO.Ref State) (path : String) : App (Option Grant) := do
  for g in (← App.getRef st).ownGrants do
    if ← samePath g.path path then return some g
  return none

/-- Whether the window runs on aqua (macOS): the dialogs' button order follows it. -/
def isAqua : App Bool := return (← run ["tk", "windowingsystem"]) == "aqua"

/-- Asks `msg` in the three-way dialog `::safepdf::choose` titled `title` with `buttons`
(key, label; display order from `Save.*Buttons`), `dflt` the default key, `cancel` the key of
Escape and the dialog's close button; smoke mode answers with `::safepdf::autoAnswer`. Returns
the chosen key. -/
def choose (title msg dflt : String) (buttons : List (String × String)) : App String :=
  run (["::safepdf::choose", title, msg, dflt, "cancel"] ++ buttons.flatMap fun (k, l) => [k, l])

/-- `choose` as the monitor's choice dialog (`Op.askChoice`, task 17.4b): answering
`grantKey` authorizes writing into `target` (the opened file's grant) and mints the writable
grant `⟨target.path, .confirmed⟩`. -/
def chooseGrant (title msg dflt : String) (buttons : List (String × String)) (grantKey : String)
    (target : Grant) : App String :=
  App.perform (.askChoice { title, msg, dflt, buttons, grantKey } (some target))

/-- **Revision-retention notice** (task 12.5): appended to the status of a Save that deleted
`n` saved marks. The update is incremental — the original bytes stay a prefix of the file
(C7) — so the earlier revision, with the deleted annotations, is still inside the written
file and can be recovered from it; a user deleting a mark to remove what it says must know.
Empty when nothing saved was deleted. -/
def retentionNote (n : Nat) : String := Save.retentionNote n

#guard retentionNote 0 == ""
#guard retentionNote 2 == "; note: the 2 deleted mark(s) are still in the file's earlier \
  revision (Save only appends an update) and can be recovered from it"

/-- After a save wrote `o.path` through the grant `g`: remembers the grant (a further Save
into it asks nothing), reopens the file through it on page `page` (the viewer goes on with the
new bytes, so a second Save works) and reports — with the revision-retention notice
(`retentionNote`, task 12.5) when saved marks were deleted. -/
def afterWrite (st : IO.Ref State) (page : Nat) (g : Grant) (o : Save.Outcome) : App Unit := do
  let deleted := (← App.getRef st).marks.deletedSaved.length
  let own := (← App.getRef st).ownGrants
  App.modifyRef st ({ · with ownGrants := g :: own.filter (·.path != g.path) })
  -- Task 9.r8: the reopen keeps the user's view (the document's open settings are not
  -- applied again). Task 13.14a: the reopen goes through the worker; once it is shown it goes
  -- to the page and reports.
  openFile st g (keepView := true) (after := some
    { page, status := Save.savedStatus o.path o.marks o.appended o.total o.notes deleted })

/-! ### Save through the document worker (task 13.14b) -/

/-- The protection state Save checks (`Save.Protection`) from the worker's facts (as
`Worker.Serve.toProtection`; this module never asks the worker's own modules). -/
def protectionOfFacts (p : Worker.Protocol.ProtectionFacts) : Save.Protection :=
  { methods := p.methods
    sig := match p.sig with
      | .unsigned => .unsigned
      | .signed => .signed
      | .certified n => .certified n }

/-- **Waits for a worker reply while the window keeps running** (task 13.14b: a save's
`saveBuild` and `strictCheck`): Tk events are processed (`update`) every few milliseconds until
`t` is done, so the window redraws, renders arrive and a stalled worker ends at the session
deadline with the window responsive; meanwhile `State.busy` holds `what` and only view events
are handled (`safeHandle`, `busyAllowed`), so no second save, open or edit starts in between. -/
def awaitUi (st : IO.Ref State) (what : String) (t : Task Worker.Reply) : App Worker.Reply := do
  if !(← App.hasFinished t) then
    let prev := (← App.getRef st).busy
    App.modifyRef st ({ · with busy := some what })
    try
      while !(← App.hasFinished t) do
        discard <| run ["update"]
        App.sleep 2
    finally
      App.modifyRef st ({ · with busy := prev })
  App.wait t

/-- What the strict check of a built Save still has to do (task 13.14b): `strictCheck` in a
fresh worker of `session` with the store and the ids written and deleted, or nothing (the
in-process fallback checked already: the number of marks read back). Data, not a program
(`Built` is kept by value). -/
inductive PendingCheck where
  /-- `strictCheck store written gone` in a fresh worker of the session. -/
  | worker (session : Worker.ClientApp.Session) (store : Marks.Store) (written gone : List Nat)
  /-- Checked already: the marks read back. -/
  | done (got : Nat)

/-- **A Save's bytes before their last check** (task 13.14b): `bytes ++ update` (the update from
the document worker's `saveBuild`), the marks written or deleted, the protection notes, and the
strict check still to run on them (`check`, run by `Built.runCheck`: `strictCheck` in a fresh
worker, giving the number of marks read back; already done in the in-process fallback). -/
structure Built where
  /-- The bytes read followed by the update. -/
  bytes : ByteArray
  /-- Marks written or deleted. -/
  marks : Nat
  /-- The protection notes (`Save.notes`; none when nothing was written). -/
  notes : List String
  /-- The strict reopen and read-back of `bytes` still to do. -/
  check : PendingCheck

/-- The IV seed of a Save (`Save.seedOf` on the effect layer, task 17.4b): `Save.seedSize` bytes
of fresh randomness (`Op.randomBytes`) when the worker's facts say the document is encrypted,
else empty. -/
def seedOfFacts (encrypted : Bool) : App (Except String ByteArray) := do
  if !encrypted then return .ok ByteArray.empty
  App.tryCatch (do return .ok (← App.perform (.randomBytes Save.seedSize)))
    fun e => return .error s!"cannot save an encrypted document: {Save.oneLine (toString e)}"

/-- **Builds a Save of the store** (task 13.14b): the IV seed from this process (`seedOfFacts`,
fresh randomness when the facts say the document is encrypted) and the date from its clock,
`saveBuild` in the document's worker (the plan, the protection policy, the writer, its own
strict check; a refusal is its message), then `bytes ++ update` from the bytes this process
read — the C7 prefix by construction. Waits with `awaitUi` (`what` the save's description).
The in-process fallback (`State.inProcess`) builds on its parse (`Fallback.Ops.build`, with the
same seed and date). -/
def buildSave (st : IO.Ref State) (o : Opened) (store : Marks.Store) (what : String) :
    App (Except String Built) := do
  let s ← App.getRef st
  if let some ops := s.inproc then
    let some doc := s.parsed | return .error "the document is not open"
    match ← seedOfFacts o.facts.protection.methods.isSome with
    | .error e => return .error e
    | .ok seed =>
      let date ← nowDate
      match ← App.lazy fun _ => ops.build limits doc store date seed with
      | .error e => return .error e
      | .ok (bytes, got, n, notes) =>
        return .ok { bytes, marks := n, notes, check := .done got }
  let some (ses, src) ← workerForText st o | return .error "no document worker"
  match ← seedOfFacts o.facts.protection.methods.isSome with
  | .error e => return .error e
  | .ok seed =>
    match ← ses.saveBuild src store (← nowDate) seed (awaitUi st what) with
    | .error e => return .error e
    | .ok u =>
      let out := o.bytes ++ u.update
      let n := u.written.length + u.gone.length
      return .ok { bytes := out, marks := n,
                   notes := if n == 0 then [] else Save.notes (protectionOfFacts o.facts.protection),
                   check := .worker ses store u.written u.gone }

/-- **The strict check of a built Save** (`Built.check`): `strictCheck` of its bytes in a fresh
worker, waited for with `awaitUi` (`what` the save's description): the number of marks read
back, or the refusal. -/
def Built.runCheck (b : Built) (st : IO.Ref State) (what : String) : App (Except String Nat) := do
  match b.check with
  | .done got => return .ok got
  | .worker ses store written gone =>
    match ← ses.strictCheck b.bytes store written gone (awaitUi st what) with
    | .ok got => return .ok got.length
    | .error e => return .error e

/-- **Writes a built Save into the grant's file** (task 13.14b; since task 17.4b one primitive,
`Op.writeFileAtomic`: temporary sibling, read-back, the replaced file's permissions kept,
rename): first the strict check of the bytes (`Built.check`: `strictCheck` in a fresh worker,
on the bytes in memory), then the write — so nothing replaces a byte of the target before the
bytes were validated. `resolve`: a symbolic link in the path is followed (Save into the opened
file). Returns the marks read back; throws the refusal or the write error. -/
def writeBuilt (st : IO.Ref State) (what : String) (b : Built) (g : Grant)
    (resolve : Bool := false) : App Nat := do
  let n ← match ← b.runCheck st what with
    | .ok n => pure n
    | .error e => throw (IO.userError e)
  Save.writeAtomicApp g b.bytes (resolve := resolve)
  return n

/-- The outcome of a save of `b` to `path` from the document `o` with `total` marks read back. -/
def outcomeOf (o : Opened) (b : Built) (path : String) (total : Nat) : Save.Outcome :=
  { path, marks := b.marks, appended := b.bytes.size - o.bytes.size, size := b.bytes.size,
    total, notes := b.notes }

/-- The expected output of a Save of `store` from `o` (`Save.outputEstimate`: the bytes read
plus `Save.updateEstimate`), reserved in the work pool first (task 12.3b). -/
def outputEstimateOf (o : Opened) (store : Marks.Store) : Nat :=
  o.bytes.size + Save.updateEstimate store

/-- Writes the document with its unsaved marks to another file, the save dialog's grant `g`
(Save As…): the update from the document worker (`buildSave`), `bytes ++ update` checked by a
strict reopen in a fresh worker, then written atomically keeping the permissions of a file it
replaces (`writeBuilt`), and the written file opened on the same page. Errors (an encrypted or
repaired document, a refusal, a failed check, a stalled worker, a write error) go to the status
line; returns whether the file was written. -/
def saveTo (st : IO.Ref State) (g : Grant) : App Bool := do
  let s ← App.getRef st
  let some o := s.doc | return false
  let target := g.path
  let name := baseName target
  -- Task 12.3b: the output (original bytes plus the update) is reserved in the work pool.
  withOutput st (outputEstimateOf o s.marks)
    (fun m => do setStatus s!"cannot save to {name}: {m}"; return false) do
  setStatus s!"saving to {target}..."
  match ← buildSave st o s.marks s!"saving to {name}" with
  | .error e =>
    setStatus s!"cannot save to {name}: {e}"
    return false
  | .ok b =>
    let w ← App.tryCatch (do return Except.ok (← writeBuilt st s!"saving to {name}" b g))
      fun e => return .error e
    match w with
    | .ok total =>
      afterWrite st s.page g (outcomeOf o b target total)
      return true
    | .error e =>
      setStatus s!"cannot save to {name}: {Save.oneLine (toString e)}"
      return false

/-- **Save into the opened file** (task 9.r2, Decision 2026-11-23): builds the update first
(`buildSave`: the document worker's `saveBuild` — an encrypted or repaired document, a certified
one, a page over the annotation cap is refused here, before any question); refuses a read-only
file or folder (`Save.writeProblem`); refuses when the file on disk no longer holds the bytes the
document was opened from (`Save.diskStateApp`, checked before the question and again just before
writing) and then offers Save As…; without a writable grant `wg?` asks Overwrite / Save As… /
Cancel (`chooseGrant`: Overwrite mints the `confirmed` grant of the opened file); then checks
`bytes ++ update` by a strict reopen in a fresh worker and writes it atomically (`writeBuilt`:
`Op.writeFileAtomic` resolving the path, so a symbolic link stays one, permissions kept) and
reopens in place. Returns `some saved`, or `none` when the user chose Save As…. -/
def overwriteInto (st : IO.Ref State) (wg? : Option Grant) : App (Option Bool) := do
  let s ← App.getRef st
  let (some o, some og) := (s.doc, s.grant) | return some false
  let path := og.path
  let name := baseName path
  -- Task 12.3b: the output (original bytes plus the update) is reserved in the work pool.
  withOutput st (outputEstimateOf o s.marks)
    (fun m => do setStatus s!"cannot save to {name}: {m}"; return some false) do
  setStatus s!"saving to {path}..."
  match ← buildSave st o s.marks s!"saving to {name}" with
  | .error e =>
    setStatus s!"cannot save to {name}: {e}"
    return some false
  | .ok b =>
    let real ← App.tryCatch (App.perform (.query .realPath path)) fun _ => pure path
    let dir := Effect.parentOf real
    let exists_ : Bool ← App.perform (.query .pathExists real)
    if exists_ then
      let fw : Bool ← App.perform (.query .writable real)
      let dw : Bool ← App.perform (.query .writable dir)
      if let some p := Save.writeProblem name fw dw then
        setStatus s!"cannot save: {p}"
        return some false
    let disk : App Save.DiskState := Save.diskStateApp o.bytes og
    let changed (ds : Save.DiskState) : App (Option Bool) := do
      let a ← choose "File changed on disk" (Save.changedQuestion name ds) "saveas"
        (Save.changedButtons (← isAqua))
      if a == "saveas" then return none
      setStatus s!"not saved: {name} changed on disk since it was opened; nothing was written \
        (Save As… writes a new file)"
      return some false
    let d0 ← disk
    if d0 != .same then return ← changed d0
    let mut wg := og
    match wg? with
    | some g => wg := g
    | none =>
      let a ← chooseGrant "Save" (Save.overwriteQuestion name s.marks.pending) "overwrite"
        (Save.overwriteButtons (← isAqua)) "overwrite" og
      if a == "saveas" then return none
      if a != "overwrite" then
        setStatus "save cancelled"
        return some false
      wg := ⟨path, .confirmed⟩
    let d1 ← disk
    if d1 != .same then return ← changed d1
    setStatus s!"saving to {path}..."
    let w ← App.tryCatch (do
        return Except.ok (← writeBuilt st s!"saving to {name}" b wg (resolve := true)))
      fun e => return .error e
    match w with
    | .ok total =>
      afterWrite st s.page wg (outcomeOf o b path total)
      return some true
    | .error e =>
      setStatus s!"cannot save to {name}: {Save.oneLine (toString e)}"
      return some false

/-- The directory of `path` for a file dialog (`.` when it has none). -/
def dirOf (path : String) : String := Effect.parentOf path

#guard dirOf "paper.pdf" == "." && dirOf "/tmp/x/paper.pdf" == "/tmp/x"

/-- Whether the file dialogs take the aqua form (task 9.r6): the platform the keys were set
up for (`platformRef`, which the smoke test can force to aqua on X11). -/
def onAqua : App Bool := return (← App.getRef platformRef) == .aqua

/-- The folder a file dialog for the document `path` (the opened file, a granted path)
starts in (task 9.r6, `Save.dialogDir`): the folder of the opened file when that folder exists
(and, with `write`, is writable), else the home folder. -/
def dialogDirOf (path : String) (write : Bool := true) : App String := do
  let dir := dirOf path
  let isDir : Bool ← App.perform (.query .isDir dir)
  let w : Bool ← App.perform (.query .writable dir)
  let usable := isDir && (w || !write)
  return Save.dialogDir dir usable (← App.getEnv .home)

/-- The file a Save As… or Export dialog returned (its grant `g`), made ready to write (task
9.r6): the type's extension `ext` added when missing (`Save.withExt`, a name the dialog's grant
covers, `DialogSpec.ext`; when that names an existing file, which the dialog did not confirm,
the user is asked first), then refused with a status message when it is a folder, a read-only
file, in a folder that is not writable or — `export` — the opened document itself
(`Save.targetProblem`). `none`: nothing is written. -/
def checkTarget (st : IO.Ref State) (g : Grant) (ext : String) (isExport : Bool) :
    App (Option Grant) := do
  let s ← App.getRef st
  let what := if isExport then "export" else "save"
  let chosen := g.path
  let target := Save.withExt chosen ext
  let name := baseName target
  if target != chosen && (← App.perform (.query .pathExists target)) then
    if (← ask "yesno" (if isExport then "Export annotations" else "Save As")
        (Save.replaceQuestion name)) != "yes" then
      setStatus s!"{what} cancelled"
      return none
  let isDir : Bool ← App.perform (.query .isDir target)
  let ex : Bool ← App.perform (.query .pathExists target)
  let fw ← if ex then App.perform (.query .writable target) else pure false
  let dw : Bool ← App.perform (.query .writable (dirOf target))
  let mut opened := false
  if isExport then
    if let some pdf := s.path then opened ← samePath target pdf
  match Save.targetProblem name isDir ex fw dw opened with
  | some p =>
    setStatus s!"cannot {what}: {p}"
    return none
  | none => return some ⟨target, g.source⟩

/-- One round of Save As…: asks for a file (the save dialog `Op.askSave`, kind `saveAs`:
`tk_getSaveFile`, which confirms replacing an existing file; options `Save.saveDialogOptions`,
starting in `dialogDirOf`), proposing `Save.defaultTarget` (`STEM-annotated.pdf`), checks it
(`checkTarget`: `.pdf` added, folder / read-only / unwritable folder refused; task 9.r6) and
writes the unsaved marks there (a plain copy when there are none). The opened file itself needs
an explicit yes (unless this session wrote it) and goes through `overwriteInto`
(changed-on-disk check); `none` when that asks for another file. -/
def saveAsOnce (st : IO.Ref State) : App (Option Bool) := do
  let s ← App.getRef st
  let (some path, some _) := (s.path, s.doc) | return some false
  let fp : System.FilePath := Save.defaultTarget path
  let spec : DialogSpec :=
    { title := "Save As", initialDir := some (← dialogDirOf path),
      initialFile := some (fp.fileName.getD "document.pdf"),
      options := Save.saveDialogOptions (← onAqua) "PDF files" "pdf", ext := some "pdf",
      kind := "saveAs" }
  let some g ← App.perform (.askSave spec)
    | setStatus "save cancelled"; return some false
  let some tg ← checkTarget st g "pdf" false | return some false
  if ← samePath tg.path path then
    if (← ownGrant st tg.path).isNone then
      let a ← ask "yesno" "Save As" (Save.openedOverwriteQuestion (baseName path))
      if a != "yes" then
        setStatus "save cancelled"
        return some false
    return ← overwriteInto st (some tg)
  return some (← saveTo st tg)

/-- **Save As…** (Ctrl+Shift+S, File → Save As…): `saveAsOnce`, asked again (at most three
times) while the chosen file is the opened one and it changed on disk. Returns whether the
marks were written. -/
def saveAs (st : IO.Ref State) : App Bool := do
  for _ in [0:3] do
    if let some r ← saveAsOnce st then return r
  return false

/-- **Save** (Ctrl+S, File → Save, the toolbar's Save; task 9.r2): `Save.route` — nothing to
do without unsaved marks; otherwise the marks are written **into the opened file**
(`overwriteInto`), asking Overwrite / Save As… / Cancel before the first overwrite of this
session (`confirmed`: the writable grant the unsaved-changes prompt minted). Returns whether
the marks are saved afterwards. -/
def save (st : IO.Ref State) (confirmed : Option Grant := none) : App Bool := do
  let s ← App.getRef st
  let (some path, some _) := (s.path, s.doc) | return false
  let own ← ownGrant st path
  let wg := confirmed <|> own
  -- `Save.route`'s `library` and `inMemory` routes are unused here since task 17.10 (they
  -- stay for the macOS front end's FFI, `FfiMarks.route`).
  match Save.route s.marks.dirty false false wg.isSome with
  | .nothing =>
    setStatus "no unsaved marks: nothing to save"
    return true
  | .library => return false
  | .saveAs => saveAs st
  | .overwrite q =>
    match ← overwriteInto st (if q then none else wg) with
    | some r => return r
    | none => saveAs st

/-- **The unsaved-changes prompt** (task 9.r2) before `what` (closing, quitting, opening
another file — every way a document goes away): with unsaved marks asks Save / Don't Save /
Cancel (`Save.unsavedQuestion`, `Save.unsavedButtons`: the macOS order on aqua; `chooseGrant`:
Save mints the writable grant of the opened file). Save saves (into the opened file without a
second question); a failed or cancelled save and Cancel abort `what` (`Save.closeGoesOn`).
Returns whether to go on. Nothing is ever saved without this answer. -/
def confirmDiscard (st : IO.Ref State) (what : String) : App Bool := do
  let s ← App.getRef st
  let (some path, some _, some og) := (s.path, s.doc, s.grant) | return true
  if !s.marks.dirty then return true
  let name := baseName path
  let own ← ownGrant st path
  let msg := Save.unsavedQuestion name what s.marks.pending false false own.isNone
  let ans := Save.onUnsavedAnswer
    (← chooseGrant "Unsaved marks" msg "save" (Save.unsavedButtons (← isAqua)) "save" og)
  let saved ← if ans == some true then save st (confirmed := some ⟨og.path, .confirmed⟩)
    else pure false
  let go := Save.closeGoesOn true ans saved
  if !go then
    if ans.isNone then setStatus s!"{what} cancelled: there are unsaved marks"
    else setStatus s!"{← run [".status", "cget", "-text"]}; {what} cancelled"
  return go

/-! ## XFDF import and export (task 9.11) -/

/-- The proposed export file of the PDF `path`: `STEM.xfdf` next to it. -/
def xfdfTarget (path : String) : String := Xfdf.exportTarget path

#guard xfdfTarget "/tmp/x/paper.pdf" == "/tmp/x/paper.xfdf" && xfdfTarget "a.b.PDF" == "a.b.xfdf"

/-- The status line after an import of `name`: added, already present and skipped counts, and
the first skipped annotation's reason. -/
def importStatus (name : String) (added dups : Nat) (rep : Xfdf.Report) : String :=
  Xfdf.importStatus name added dups rep.skippedCount
    (rep.skipped.head?.map fun k => (k.element, k.reason))

#guard importStatus "a.xfdf" 3 1 {} == "a.xfdf: 3 imported, 1 already present, 0 skipped"

/-- **Import annotations…** (File menu, `»` menu): asks for an XFDF file (the open dialog,
kind `xfdf`: `::safepdf::askXfdfOpen`), reads it through the dialog's grant
(`Xfdf.readGrant`) with the document's page count as bound and its page boxes
(`Save.pageBox`, task 16.4), adds its marks to the store as
unsaved marks (`Xfdf.importItems`: marks already present are not added again) and redraws. A
refused or unreadable file only shows its error in the status line. -/
def importXfdf (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let (some pdf, some doc) := (s.path, s.doc) | return
  let spec : DialogSpec :=
    { title := "Import annotations", initialDir := some (← dialogDirOf pdf (write := false)),
      kind := "xfdf" }
  let some g ← App.perform (.askOpen spec)
    | setStatus "import cancelled"
  let path := g.path
  -- Task 16.4: the page boxes place a moved icon's default exactly on non-Letter pages.
  match ← Xfdf.readGrant {} g (pages := some s.pageCount) (boxes := fun i => (doc.pages[i]?).map (·.box)) with
  | .error e => setStatus s!"cannot import {baseName path}: {e}"
  | .ok rep =>
    let s ← App.getRef st
    let (marks, ids, dups) := Xfdf.importItems s.marks rep.items
    -- task 13.42: the whole import is refused when a page it adds to would pass the cap
    if let some (q, n) := marks.overCap (Xfdf.CommentIndex.ofStore marks).commentOf
        (othersOn s) (marks.pagesOf ids) then
      setStatus s!"{baseName path}: nothing imported: {Marks.capReason q n}"
      return
    App.modifyRef st ({ · with marks })
    if !ids.isEmpty then
      marksChanged st
      if !(← updatePreview st) then repaint st
    setStatus (importStatus (baseName path) ids.length dups rep)

/-- **Export annotations…** (File menu, `»` menu): writes every mark of the store (saved or
not; `Xfdf.toXfdf`, dated now, `<f href>` the PDF's file name) to the file the save dialog
(kind `xfdfExport`: `::safepdf::askXfdfSave`, proposing `xfdfTarget`) grants, atomically
(`Op.writeFileAtomic`), after `checkTarget` (`.xfdf` added; never onto the opened PDF, a
folder or a read-only file; task 9.r6), keeping the permissions of a file it replaces. Errors
go to the status line. -/
def exportXfdf (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let (some pdf, some opened) := (s.path, s.doc) | return
  let fp : System.FilePath := xfdfTarget pdf
  let spec : DialogSpec :=
    { title := "Export annotations", initialDir := some (← dialogDirOf pdf),
      initialFile := some (fp.fileName.getD "annotations.xfdf"),
      options := Save.saveDialogOptions (← onAqua) "XFDF" "xfdf", ext := some "xfdf",
      kind := "xfdfExport" }
  let some g ← App.perform (.askSave spec)
    | setStatus "export cancelled"
  let some tg ← checkTarget st g "xfdf" true | return
  let path := tg.path
  -- Task 12.3b: the text (and its UTF-8 bytes) is reserved in the work pool first.
  withOutput st (2 * Xfdf.exportEstimate s.marks)
    (fun m => setStatus s!"cannot export to {baseName path}: {m}") do
  -- Task 13.14a: the page boxes from the worker's facts (`Save.pageBox` of the parse before).
  let xml := Xfdf.toXfdf s.marks (fun i => (opened.pages[i]?).map (·.box)) (← nowDate)
    (some (baseName pdf))
  App.tryCatch (do
      Save.writeAtomicApp tg xml.toUTF8
      setStatus s!"exported {s.marks.marks.size} mark(s) to {baseName path}")
    fun e => setStatus s!"cannot export to {baseName path}: {Save.oneLine (toString e)}"

/-- **Save attachment as…** (task 9.r10; double-click, Return or the context menu in the
attachments panel): decodes attachment `i` (`Core.Doc.Attachments.decode`: the filter chain
under the viewer's limits; an error is reported and nothing is asked; the result is kept for
its row), asks for a file (the save dialog, kind `attachment`: `::safepdf::askAttachSave`,
`tk_getSaveFile` without `-filetypes`, starting in the opened file's folder with the sanitized
`Attachment.fileName`; Tk confirms replacing a file), refuses a folder, the opened PDF, a
read-only file and an unwritable folder (`Attach.targetProblem`, the rules of task 9.r6) and
writes exactly the decoded bytes atomically through the dialog's grant. The attachment is never
opened, launched or executed. -/
def saveAttachment (st : IO.Ref State) (i : Nat) : App Unit := do
  let s ← App.getRef st
  let (some _, some a, some path) := (s.doc, s.attList[i]?, s.path) | return
  if let some p := a.problem then
    setStatus s!"cannot save attachment {a.name}: {p.message}"
    return
  -- Task 13.14a: decoded by the document worker (`attachment i`).
  let bytes ← match ← attachmentBytes st i limits with
    | .ok b =>
      attRecord st i (.decoded b.size)
      pure b
    | .error e =>
      attRecord st i (.failed e)
      setStatus s!"cannot save attachment {a.name}: {e}"
      return
  let spec : DialogSpec :=
    { title := "Save attachment as", initialDir := some (← dialogDirOf path),
      initialFile := some a.fileName, kind := "attachment" }
  let some g ← App.perform (.askSave spec)
    | setStatus "save attachment cancelled"
  let chosen := g.path
  let name := baseName chosen
  let isDir : Bool ← App.perform (.query .isDir chosen)
  let ex : Bool ← App.perform (.query .pathExists chosen)
  let fw ← if ex then App.perform (.query .writable chosen) else pure false
  let dw : Bool ← App.perform (.query .writable (dirOf chosen))
  let opened ← samePath chosen path
  match Attach.targetProblem name isDir ex fw dw opened with
  | some p => setStatus s!"cannot save attachment: {p}"
  | none =>
    App.tryCatch (do
        Save.writeAtomicApp g bytes
        setStatus s!"saved attachment {a.name} ({bytes.size} bytes) to {name}")
      fun e => setStatus s!"cannot save attachment to {name}: {Save.oneLine (toString e)}"

/-- Asks for a PDF (the open dialog `Op.askOpen`: `::safepdf::askOpenPath`, i.e.
`tk_getOpenFile`, starting in the opened file's folder) and opens the chosen file through the
dialog's grant (`keepView`: as `openFile`). Returns whether a file was chosen. Smoke runs
answer it with `::safepdf::autoPath`. -/
def openChosen (st : IO.Ref State) (keepView : Bool := false) : App Bool := do
  let s ← App.getRef st
  -- Start in the opened file's folder (task 9.r6); without a file Tk's own choice (the last
  -- folder of this session, else the working directory).
  let dir ← match s.path with
    | some p => pure (some (← dialogDirOf p (write := false)))
    | none => pure none
  let spec : DialogSpec :=
    { title := "Open PDF", initialDir := dir,
      options := ["-filetypes", "{{PDF files} {.pdf .PDF}} {{All files} *}"] }
  match ← App.perform (.askOpen spec) with
  | some g => openFile st g keepView; return true
  | none => return false

/-- The open dialog (after the unsaved-marks question); opens the chosen file (nothing when
cancelled). -/
def openDialog (st : IO.Ref State) : App Unit := do
  if !(← confirmDiscard st "opening another file") then return
  if !(← openChosen st) then setStatus "open cancelled"


/-! ## Menubar (task 9.1) -/

/-- Closes the document (File → Close, Ctrl+W): the window stays, empty, as after starting
without a file. -/
def closeFile (st : IO.Ref State) : App Unit := do
  App.modifyRef st fun s => { s with path := none, grant := none, doc := none, parsed := none, view := none, page := 0, shown := none,
                                     gen := s.gen + 1, cache := ({ budget := Budget.ceilings.cacheBytes } : View.RenderCache), pending := none,
                                     texts := #[], sel := none, pressPt := none, query := #[],
                                     hit := none, labels := #[], outline := #[], links := #[],
                                     hover := none, history := {}, toggleShown := none,
                                     marks := {}, markSel := none, markHist := {}, slots := #[],
                                     layoutKey := none, ownTop := none,
                                     ui := { s.ui with tool := false, popover := false,
                                                       picker := false },
                                     bubble := none, pickerAt := none, bubblePress := false,
                                     ocCfg := none, oc := none, lyRows := [] }
  workerStop st
  fillLayers st
  discard <| run ["pack", "forget", ".find", ".goto"]
  discard <| run ["::safepdf::noteClose"]
  App.modifyRef st ({ · with noteMode := .closed })
  discard <| run ["::safepdf::popHide"]
  discard <| run ["::safepdf::btnToggled", ".bar.highlight", "0"]
  discard <| run ["::safepdf::btnToggled", ".bar.select",
    if Toolbar.Mode.of (← App.getRef st).ui == .select then "1" else "0"]
  discard <| run ["set", Menu.hlToolVar, "0"]
  fillOutline st
  showOutline st false
  clearThumbs st
  discard <| run [".c", "configure", "-cursor", ""]
  refresh st
  setStatus (← keyText "No file. Press Ctrl+O or Open... to choose a PDF.")

/-- Tk image of the swatch of colour `c` (a 14 px square, task 9.4). -/
def swatch (c : Marks.Color) : String := s!"::safepdf::sw::{c.name}"

/-- Creates the colour menu `path` (task 9.4): one radio entry per `Marks.Color` with its
swatch, on the shared variable `Menu.colorVar`, running `Menu.colorScript`. -/
def colorMenu (path : String) : App Unit := do
  discard <| run ["menu", path, "-tearoff", "0"]
  for c in Marks.Color.all do
    discard <| run [path, "add", "radiobutton", "-label", c.label, "-image", swatch c,
      "-compound", "left", "-variable", Menu.colorVar, "-value", c.name,
      "-command", Menu.colorScript]

/-- Sets the application and window icon (task 9.r3): the embedded PNGs of `Icons.all`
become photo images `::safepdf::iconN` (Tk 9 reads PNG natively) and
`wm iconphoto . -default` gets them largest first (X11: `_NET_WM_ICON` with every size;
Windows: the window icons; macOS: the first image becomes the Dock and dialog icon of the
unbundled app). Embedded rather than read from `docs/branding/` so that an installed
`viewer` does not need the source tree (about 160 KB of base64 in the binary). A failure
only leaves Tk's default icon. -/
def setIcon : App Unit := do
  try
    for (n, d) in Icons.all do
      discard <| run ["image", "create", "photo", s!"::safepdf::icon{n}", "-format", "png",
        "-data", d]
    discard <| run (["wm", "iconphoto", ".", "-default"] ++
      Icons.all.map fun (n, _) => s!"::safepdf::icon{n}")
  catch e => App.eprintln s!"viewer: no icon: {e}"

/-- Builds the menubar `.menubar` from `Menu.menubar` (every word a literal through
`Tcl.quote`; the `-command` scripts are the model's constants) and attaches it to the main
window; then the mark entries of the context menu (`Menu.popupMarks`, task 9.4). -/
def buildMenus : App Unit := do
  let plat ← App.getRef platformRef
  for c in Marks.Color.all do
    discard <| run ["image", "create", "photo", swatch c, "-width", "14", "-height", "14"]
    discard <| run [swatch c, "put", "#8f8f9d", "-to", "0", "0", "14", "14"]
    discard <| run [swatch c, "put", c.hex, "-to", "1", "1", "13", "13"]
  discard <| run ["menu", Menu.barPath, "-tearoff", "0"]
  for m in Menu.menubar do
    discard <| run ["menu", m.path, "-tearoff", "0"]
    discard <| run [Menu.barPath, "add", "cascade", "-label", m.label, "-underline",
      toString m.underline, "-menu", m.path]
    for e in m.entries do
      match e with
      | .sep => discard <| run [m.path, "add", "separator"]
      | .colors path =>
        colorMenu path
        discard <| run [m.path, "add", "cascade", "-label", Menu.colorsLabel, "-menu", path]
      | .cmd c =>
        match c.radio? with
        | some (var, val) =>
          discard <| run [m.path, "add", "radiobutton", "-label", c.label, "-variable", var,
            "-value", val, "-underline", toString c.underline, "-command", c.script]
        | none =>
          discard <| run [m.path, "add", "command", "-label", c.label, "-accelerator", c.accelOn plat,
            "-underline", toString c.underline, "-command", c.script]
      | .check c var =>
        discard <| run [m.path, "add", "checkbutton", "-label", c.label, "-accelerator", c.accelOn plat,
          "-underline", toString c.underline, "-variable", var, "-onvalue", "1",
          "-offvalue", "0", "-command", c.script]
  -- Task 17.8: Help → Files touched… (after the table's entries, so their indices stay).
  for ws in Menu.filesEntryCmds do discard <| run ws
  discard <| run [".", "configure", "-menu", Menu.barPath]
  -- After Copy, Select all, Find… (entries 0–2 of the setup script's `.pop`).
  for (i, e) in (List.range Menu.popupMarks.length).zip Menu.popupMarks do
    let ix := toString (Menu.popFirst + i)
    match e with
    | .sep => discard <| run [Menu.popPath, "insert", ix, "separator"]
    | .colors path =>
      colorMenu path
      discard <| run [Menu.popPath, "insert", ix, "cascade", "-label", Menu.popColorsLabel,
        "-menu", path]
    | .cmd c | .check c _ =>
      discard <| run [Menu.popPath, "insert", ix, "command", "-label", c.label,
        "-accelerator", c.accelOn plat, "-command", c.popScript]

/-- The script of the view-mode menu's radio entries (`.viewmenu`, task 9.r4). -/
def viewMenuScript : String := "::safepdf::emit viewMode view $::safepdf::viewSel"

/-- The script of the zoom menu's radio entries (`.zoommenu`, task 9.7). -/
def zoomMenuScript : String := "::safepdf::emit zoom choose $::safepdf::zoomSel"

/-- Builds the toolbar from `Toolbar.layout` (task 9.7): icon buttons (`::safepdf::iconButton`
with the model's constant icon name, tooltip and script), separators, the page field and the
zoom drop-down (its menu `.zoommenu` lists `ZoomChoice.presets` as radio entries on
`::safepdf::zoomSel`), the view-mode drop-down (task 9.r4: `.bar.vmode`, menu `.viewmenu`
with `ViewChoice.all` as radio entries on `::safepdf::viewSel`), and the overflow menu `.more` (`Toolbar.overflow`). -/
def buildToolbar : App Unit := do
  let plat ← App.getRef platformRef
  for (g, items) in Toolbar.layout do
    for it in items do
      match it with
      | .button b =>
        discard <| run ["::safepdf::iconButton", b.path, b.icon, plat.keyText b.tip, b.script]
        discard <| run ["::safepdf::barPack", b.path, g, "-padx", "2", "-pady", "4"]
      | .sep w =>
        discard <| run ["::safepdf::vsep", w]
        discard <| run ["::safepdf::barPack", w, g, "-padx", "2"]
      | .pageField => discard <| run ["::safepdf::pageField"]
      | .zoomBox => discard <| run ["::safepdf::zoomBox"]
      | .viewBox => discard <| run ["::safepdf::viewBox"]
  -- Select text is the default tool (task 10.8, `Toolbar.Mode.of_default`).
  discard <| run ["::safepdf::btnToggled", ".bar.select", "1"]
  -- The sidebar's view buttons (task 9.r9, `Sidebar.panels`; packed per document by
  -- `syncPanelButtons`).
  for i in Sidebar.panels do
    discard <| run ["::safepdf::iconButton", i.button, i.icon, i.tip,
      s!"::safepdf::emit panel {i.key}", "body"]
  for c in Toolbar.ViewChoice.all do
    discard <| run [".viewmenu", "add", "radiobutton", "-label", c.label, "-value", c.key,
      "-variable", "::safepdf::viewSel",
      "-command", viewMenuScript]
  for c in Toolbar.ZoomChoice.presets do
    discard <| run [".zoommenu", "add", "radiobutton", "-label", c.label, "-value", c.key,
      "-variable", "::safepdf::zoomSel",
      "-command", zoomMenuScript]
  for e in Toolbar.overflow do
    match e with
    | none => discard <| run [Toolbar.morePath, "add", "separator"]
    | some c =>
      match c.radio? with
      | some (var, val) =>
        discard <| run [Toolbar.morePath, "add", "radiobutton", "-label", c.label, "-variable",
          var, "-value", val, "-command", c.script]
      | none =>
        discard <| run [Toolbar.morePath, "add", "command", "-label", c.label, "-accelerator",
          c.accelOn plat, "-command", c.script]

/-- The part of the state the enabled rules look at. -/
def menuCtx (s : State) : Menu.Ctx :=
  { hasDoc := s.doc.isSome && s.pageCount > 0, page := s.page, pages := s.pageCount,
    hasSel := s.sel.isSome, hasMark := s.markSel.isSome, hasOutline := !s.outline.isEmpty,
    canBack := !s.history.back.isEmpty, canForward := !s.history.fwd.isEmpty,
    dirty := s.doc.isSome && s.marks.dirty,
    canUndo := s.markHist.canUndo, canRedo := s.markHist.canRedo,
    onFirst := View.spreadOf s.spread s.page == 0,
    onLast := s.pageCount > 0 &&
      View.spreadOf s.spread s.page == View.spreadOf s.spread (s.pageCount - 1) }

/-- Sets the `-state` of every menubar entry, overflow-menu entry and toolbar button whose
enabled state (`Toolbar.states`) changed since the last call, and shows or hides the sidebar
toggle (`Sidebar.toggleVisible`). Runs after every event. Does nothing once the main window is
gone (the menubar command deleted): a handler that destroyed `.` (a smoke case ending, a quit) is followed by this sync, and
configuring the destroyed menubar would only print `invalid command name ".menubar.edit"`
(task 10.20). -/
def syncMenus (st : IO.Ref State) : App Unit := do
  -- Tk deletes the widget commands (`.menubar…`) with the main window.
  if (← run ["info", "commands", Menu.barPath]) == "" then return
  let s ← App.getRef st
  let c := menuCtx s
  let now := Toolbar.states c
  let old := if s.menuStates.length == now.length then s.menuStates else now.map (!·)
  for ((t, on), was) in (Toolbar.targets.zip now).zip old do
    if on != was then
      match t with
      | .entry p i =>
        discard <| run [p, "entryconfigure", toString i, "-state", if on then "normal" else "disabled"]
      | .button w => discard <| run ["::safepdf::btnState", w, if on then "normal" else "disabled"]
  let vis := Sidebar.toggleVisible c.hasDoc
  if s.toggleShown != some vis then
    discard <| run ["::safepdf::showToggle", if vis then "1" else "0"]
  let title := s.title
  if title != s.titleShown then setTitle title
  App.modifyRef st ({ · with menuStates := now, toggleShown := some vis, titleShown := title })
  syncThumbs st

/-! ## Links, jumps, history, go to page (task 8.2d) -/

/-- A shown string from the worker that must be printable ASCII (`lo` = 0x21 for a URI as
`Links.uriText` makes it, 0x20 for an action name): kept when it is, else percent-encoded again
(`Links.uriText`), so a misbehaving worker cannot put control or bidi characters in the status
line or the URI dialog. An honest worker's strings are kept as they are. -/
def asciiOr (lo : Nat) (u : String) : String :=
  if u.toList.all (fun c => lo ≤ c.toNat && c.toNat ≤ 0x7E) then u
  else Links.uriText u.toUTF8.toList

/-- A link from the worker's reply (task 12.2d, `Worker.Protocol.ViewLink`) as a link of this
process: strings re-checked (`asciiOr`, `safeText`), a jump to a page outside the document is
`badPage`. Equal to `Links.pageLinks`' link for an honest worker. -/
def linkOfWire (n : Nat) (l : Worker.Protocol.ViewLink) : Links.Link :=
  { box := l.box,
    action := match l.action with
      | .goto pg lf tp => if pg < n then .goto ⟨pg, lf, tp⟩ else .badPage
      | .uri u => .uri (asciiOr 0x21 u)
      | .badPage => .badPage
      | .unresolved nm => .unresolved (safeText nm)
      | .other k => .other (asciiOr 0x20 k)
      | .none => .none }

/-- The links of page `p`, read on first use (`Links.pageLinks`) and cached. Task 12.2d: with a
document worker (`workerForText`) the worker reads them (`Request.viewLinks`; `submit` asks for
them when the page is rendered); with `wait := false` (pointer motion) nothing waits: `#[]`
until the reply is there. A failed request is cached as no links (never read in this
process). Task 13.14a: read in this process only by a waiting call in the in-process fallback
(`State.parsed`). -/
def linksOf (st : IO.Ref State) (p : Nat) (wait : Bool := true) : App (Array Links.Link) := do
  let s ← App.getRef st
  let some doc := s.doc | return #[]
  match s.links[p]? with
  | some (some ls) => return ls
  | _ =>
    if let some (ses, src) ← workerForText st doc then
      let some j ← sideJob st ses src true p (if wait then 0 else 1) | return #[]
      if !wait && !(← App.hasFinished j.task) then return #[]
      let reply ← App.wait j.task
      dropSideJob st true j
      let ls? : Option (Array Links.Link) := match reply with
        | .response (.viewLinks ls) _ => some (ls.map (linkOfWire doc.pages.size)).toArray
        | .cancelled => none
        | _ => some #[]
      let some ls := ls? | return #[]
      App.modifyRef st fun s =>
        if s.gen == j.gen then { s with links := s.links.modify p (fun _ => some ls),
                                        workerLinks := s.workerLinks + 1 } else s
      return ls
    let (some here, some ops) := (s.parsed, s.inproc) | return #[]
    if !wait then return #[]
    let ls ← App.lazy fun _ => ops.links limits here p
    let gen := s.gen
    App.modifyRef st fun s =>
      if s.gen == gen then { s with links := s.links.modify p (fun _ => some ls) } else s
    return ls

/-- The first number of an `xview`/`yview` result. -/
def firstFrac (s : String) : Rat :=
  ((s.splitOn " ").head?.bind View.parseDecimal).getD 0

/-- Where the view is now (page and scroll fractions), for the history. -/
def curLoc (st : IO.Ref State) : App Links.Loc := do
  let s ← App.getRef st
  return ⟨s.page, firstFrac (← run [".c", "xview"]), firstFrac (← run [".c", "yview"])⟩

/-- Shows page `p` (clamped) scrolled as `whereTo`, also when it is the current page. -/
def showAt (st : IO.Ref State) (p : Nat) (whereTo : ScrollTo) : App Unit := do
  let s ← App.getRef st
  if s.pageCount == 0 then return
  let p := min p (s.pageCount - 1)
  App.modifyRef st fun s => { s with page := p, pending := some whereTo, pressPt := none, hover := none,
                                     sel := if p == s.page || s.scroll == .vertical then s.sel else none,
                                     wheel := {} }
  discard <| run [".c", "configure", "-cursor", ""]
  refresh st

/-- Jumps to `j` (a link, an outline item, Ctrl+G), recording the current place in the
history. -/
def jumpTo (st : IO.Ref State) (j : Links.Jump) : App Unit := do
  let s ← App.getRef st
  if j.page ≥ s.pageCount then
    setStatus s!"destination page {j.page + 1} is not in the document"
    return
  let here ← curLoc st
  App.modifyRef st fun s => { s with history := s.history.push here }
  showAt st j.page (.dest j.left j.top)

/-- Handles `thClick Y` (task 9.r9): a click at canvas y `Y` of the thumbnails panel goes to
that thumbnail's page (recorded in the history, as PDF.js's thumbnail links). -/
def thumbClick (st : IO.Ref State) (ys : String) : App Unit := do
  let s ← App.getRef st
  let some y := (ys.splitOn ".").head?.bind (·.toInt?) | return
  let half : Int := (Sidebar.thumbGap / 2 : Nat)
  let some t := s.thSlots.find? fun t => (t.y : Int) - half ≤ y && y < (t.bottom : Int) + half
    | return
  App.modifyRef st ({ · with thSel := none })
  discard <| run [".ol.th", "delete", "thfocus"]
  if t.page != s.page then jumpTo st { page := t.page }

/-- Handles `thKey up|down|go` (task 9.r9): Up and Down move the keyboard selection in the
thumbnails panel (from the current page when there is none; `Sidebar.thumbStep`), Return goes
to the selected page. -/
def thumbKey (st : IO.Ref State) (k : String) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || s.thSlots.isEmpty then return
  let cur := s.thSel.getD s.page
  match k with
  | "go" =>
    App.modifyRef st ({ · with thSel := none })
    discard <| run [".ol.th", "delete", "thfocus"]
    if cur != s.page then jumpTo st { page := cur }
  | _ =>
    let p := Sidebar.thumbStep s.thSlots.size cur (k == "down")
    App.modifyRef st ({ · with thSel := some p })
    thumbFocus st p

/-- Back (`back = true`, Alt+Left) or Forward (Alt+Right) in the history. -/
def histMove (st : IO.Ref State) (back : Bool) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  let here ← curLoc st
  match (if back then s.history.goBack here else s.history.goForward here) with
  | some (l, h) =>
    App.modifyRef st ({ · with history := h })
    showAt st l.page (.frac l.x l.y)
  | none => setStatus (if back then "nothing to go back to" else "nothing to go forward to")

/-- Asks whether to copy an external link's address (dialog `::safepdf::askUri`, which shows
the exact address); copies it to the clipboard only when confirmed. Nothing is opened. -/
def confirmUri (u : String) : App Unit := do
  let ans ← run ["::safepdf::askUri", u]
  if ans == "1" then
    discard <| run ["clipboard", "clear"]
    setVar "::safepdf::clip" u
    discard <| script "clipboard append -- $::safepdf::clip"
    setStatus s!"copied the link address to the clipboard (not opened): {u}"
  else setStatus s!"external link not followed: {u}"

/-- Activates a link or outline action. -/
def activate (st : IO.Ref State) (a : Links.Action) : App Unit := do
  match a with
  | .goto j => jumpTo st j
  | .uri u => confirmUri u
  | a =>
    let s ← App.getRef st
    setStatus (Links.describe s.labels s.pageCount a)

/-- The link under window position `(wx, wy)` (on the page under it, task 9.3), if any. -/
def linkUnder (st : IO.Ref State) (wx wy : Int) : App (Option ((Nat × Nat) × Links.Link)) := do
  let some (pg, p) ← pagePointAt st wx wy | return none
  return (Links.linkAt (← linksOf st pg) p).map fun (i, l) => ((pg, i), l)

/-- What lies under window position `pos` of the page canvas for the cursor (task 10.8,
`Toolbar.hitOf`: a mark, else a link, else a glyph box of the page text) and the link there.
The text index is consulted only when the cursor depends on it (Select text and Highlight,
nothing above the text); it is the per-page cached index of the selection. -/
def pointerHit (st : IO.Ref State) (pos : Option (Int × Int)) :
    App (Toolbar.Hit × Option ((Nat × Nat) × Links.Link)) := do
  let some (x, y) := pos | return (.empty, none)
  let some (pg, p) ← pagePointAt st x y | return (.empty, none)
  let s ← App.getRef st
  let l := (Links.linkAt (← linksOf st pg (wait := false)) p).map fun (i, l) => ((pg, i), l)
  let store := if s.ui.showAll then s.marks
    else { s.marks with marks := s.marks.marks.filter (!·.isHighlight) }
  let mark := match slotOf s pg with
    | some sl => (store.hitAt sl.vp.box pg p).isSome
    | none => false
  let mode := Toolbar.Mode.of s.ui
  let text ← if mark || l.isSome || mode == .draw || mode == .text then pure false else
    match ← pageIndex st pg (wait := false) with
    | .ok ix => pure (ix.cells.any fun c => Links.Box.contains c.box p)
    | .error _ => pure false
  return (Toolbar.hitOf mark l.isSome text, l)

/-- Sets the page canvas cursor to `c`, calling Tk only when it changes. -/
def setCursor (c : String) : App Unit := do
  if (← run [".c", "cget", "-cursor"]) != c then
    discard <| run [".c", "configure", "-cursor", c]

/-- Brings the page canvas cursor in step with the active tool at the last pointer position
(task 10.8; after a tool change without pointer motion). -/
def refreshCursor (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let (h, _) ← pointerHit st s.pointer
  setCursor (Toolbar.cursorFor (Toolbar.Mode.of s.ui) h)

/-- Pointer motion: the cursor telegraphs what a press does there (task 10.8,
`Toolbar.cursorFor`: I-beam over text, hand over links and marks, crosshair in Draw); over a
link the status line shows the target (the full address of a URI); leaving it restores the
status line. -/
def hover (st : IO.Ref State) (pos : Option (Int × Int)) : App Unit := do
  let s ← App.getRef st
  if s.pressPt.isSome then return
  App.modifyRef st ({ · with pointer := pos })
  let (h, l) ← pointerHit st pos
  setCursor (Toolbar.cursorFor (Toolbar.Mode.of s.ui) h)
  let idx := l.map (·.1)
  if idx == s.hover then return
  if s.hover.isNone then
    let cur ← run [".status", "cget", "-text"]
    App.modifyRef st ({ · with savedStatus := cur })
  App.modifyRef st ({ · with hover := idx })
  match l with
  | some (_, k) => setStatus (Links.describe s.labels s.pageCount k.action)
  | none => setStatus (← App.getRef st).savedStatus

/-- Handles `outline ID`: activates the outline entry of outline row `oK`. -/
def outlineClick (st : IO.Ref State) (id : String) : App Unit := do
  let s ← App.getRef st
  let some k := (id.drop 1).toString.toNat? | return
  if !id.startsWith "o" then return
  let some e := s.outline[k]? | return
  discard <| run ["::safepdf::olMark", toString k]
  activate st e.action

/-- Handles `goto TEXT` (Ctrl+G): a page label or number (`Links.gotoPage`). -/
def gotoText (st : IO.Ref State) (txt : String) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  match Links.gotoPage s.labels txt with
  | some p =>
    discard <| run ["::safepdf::hideGoto"]
    jumpTo st ⟨p, none, none⟩
  | none => setStatus s!"no page with label or number \"{txt}\""

/-- Handles `pageEntry TEXT` (Enter in the toolbar's page field, task 9.7): jumps to the page
it names (`Toolbar.pageEntry`: label, number, label ignoring case; recorded in the history as
PDF.js does); an invalid entry reverts the field to the current page. -/
def pageEntry (st : IO.Ref State) (txt : String) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || s.pageCount == 0 then return
  let (p, ok) := Toolbar.pageEntry s.labels s.pageCount s.page txt
  if ok && p != s.page then jumpTo st ⟨p, none, none⟩
  else
    showPageField s
    if !ok then setStatus s!"no page \"{txt}\" (enter a page number or label)"

/-! ## Highlights and notes (task 9.4) -/

/-- What the status line calls a mark. -/
def markName (m : Marks.Mark) : String :=
  match m.kind with
  | .note .. => "note"
  | .highlight _ => s!"{m.color.name} highlight"
  | .freeText .. => "text box"
  | .ink .. => "drawing"

/-- Draws the Highlight pop-over `.hlbar` (task 9.8, layout `Bubble.Popover`, after PDF.js's
`#editorHighlightParamsToolbar`): "Highlight color" with the five swatches (the current colour
ringed), "Thickness" with the small and large example dots and the slider, a divider, and the
"Show all" switch. -/
def drawPopover (s : State) : App Unit := do
  let c := ".hlbar"
  let W := Bubble.Popover.width
  let H := Bubble.Popover.height
  let px := Bubble.Popover.padX
  let sy := Bubble.Popover.sliderY
  let text (y : Rat) (t : String) : App Unit := do
    discard <| run [c, "create", "text", num px, num y, "-anchor", "w", "-text", t, "-font",
      "::safepdf::fBar", "-fill", "#15141a"]
  discard <| run [c, "delete", "all"]
  discard <| run ["::safepdf::rrect", c, "0.5", "0.5", num (W - 1 / 2), num (H - 1 / 2), "8",
    "-fill", "white", "-outline", "#d7d7db"]
  text Bubble.Popover.titleY "Highlight color"
  for (i, col) in (List.range Marks.Color.all.length).zip Marks.Color.all do
    discard <| run ["::safepdf::swatch", c, num (Bubble.Popover.swatchX i),
      num Bubble.Popover.swatchY, num Bubble.Popover.swatchD, col.hex,
      if col == s.hlColor then "1" else "0", s!"c:{col.name}"]
  text Bubble.Popover.thickY "Thickness"
  discard <| run [c, "create", "oval", num px, num (sy - 4), num (px + 8), num (sy + 4), "-fill",
    "#b7b7c1", "-outline", ""]
  discard <| run [c, "create", "oval", num (W - px - 24), num (sy - 12), num (W - px),
    num (sy + 12), "-fill", "#b7b7c1", "-outline", ""]
  let x0 := Bubble.Popover.sliderX0
  let tx := Bubble.Popover.thumbX s.ui.thickness
  discard <| run [c, "create", "line", num x0, num sy, num Bubble.Popover.sliderX1, num sy,
    "-fill", "#c6c5c7", "-width", "2", "-capstyle", "round"]
  discard <| run [c, "create", "line", num x0, num sy, num tx, num sy, "-fill", "#c1b0ec",
    "-width", "2", "-capstyle", "round"]
  discard <| run ["::safepdf::rrect", c, num (tx - 7), num (sy - 7), num (tx + 7), num (sy + 7),
    "3", "-fill", "#c3b5ee", "-outline", "#b3a3e6", "-tags", "thumb"]
  discard <| run [c, "create", "line", num px, num Bubble.Popover.dividerY, num (W - px),
    num Bubble.Popover.dividerY, "-fill", "#d7d7db"]
  text Bubble.Popover.toggleY "Show all"
  let t := Bubble.Popover.toggleRect
  let on := s.ui.showAll
  discard <| run ["::safepdf::rrect", c, num t.x0, num t.y0, num t.x1, num t.y1, "8", "-fill",
    if on then "#6b45d3" else "white", "-outline", if on then "#6b45d3" else "#8f8f9d",
    "-tags", "switch"]
  let (k0, k1) := if on then (t.x1 - 14, t.x1 - 3) else (t.x0 + 3, t.x0 + 14)
  discard <| run [c, "create", "oval", num k0, num (t.y0 + 5 / 2), num k1, num (t.y1 - 5 / 2),
    "-fill", if on then "white" else "#8f8f9d", "-outline", "", "-tags", "knob"]

/-- The slider of row `row` of the Add text / Draw pop-over and its current value. -/
def edSlider (u : Bubble.Ui) (row : Nat) : Bubble.Slider × Nat :=
  match u.editor, row with
  | .draw, 2 => (Bubble.EdPop.opacity, u.inkOpacity)
  | .draw, _ => (Bubble.EdPop.thickness, u.inkThick)
  | _, _ => (Bubble.EdPop.fontSize, u.ftSize)

/-- Draws the Add text / Draw pop-over `.edbar` (task 9.9, after PDF.js's
`.editorParamsToolbar`: 220 px, 10 px padding, a label per row with its control): the colour
swatches (`Bubble.EdPop.palette`, the current one ringed), then Font size, or Thickness and
Opacity, as sliders with their value at the right. -/
def drawEdPop (s : State) : App Unit := do
  let c := ".edbar"
  let e := s.ui.editor
  let W := Bubble.EdPop.width
  let H := Bubble.EdPop.height e
  let px := Bubble.EdPop.padX
  let text (x y : Rat) (anchor t : String) : App Unit := do
    discard <| run [c, "create", "text", num x, num y, "-anchor", anchor, "-text", t, "-font",
      "::safepdf::fBar", "-fill", "#15141a"]
  discard <| run [c, "delete", "all"]
  discard <| run ["::safepdf::rrect", c, "0.5", "0.5", num (W - 1 / 2), num (H - 1 / 2), "8",
    "-fill", "white", "-outline", "#d7d7db"]
  let labels := Bubble.EdPop.labels e
  let cur := if e == .draw then s.ui.inkColor else s.ui.ftColor
  text px (Bubble.EdPop.labelY 0) "w" (labels.headD "")
  let pal := Bubble.EdPop.palette
  for (i, col) in (List.range pal.length).zip pal do
    discard <| run ["::safepdf::swatch", c, num (Bubble.EdPop.swatchX i),
      num (Bubble.EdPop.ctrlY 0), num Bubble.EdPop.swatchD, Marks.rgbHex col,
      if col == cur then "1" else "0", s!"c:{i}"]
  for row in [1:labels.length] do
    let (sl, v) := edSlider s.ui row
    text px (Bubble.EdPop.labelY row) "w" (labels.getD row "")
    text (W - px) (Bubble.EdPop.labelY row) "e" (if e == .draw && row == 2 then s!"{v}%" else toString v)
    let y := Bubble.EdPop.ctrlY row
    let tx := sl.thumbX v
    discard <| run [c, "create", "line", num Bubble.EdPop.sliderX0, num y,
      num Bubble.EdPop.sliderX1, num y, "-fill", "#c6c5c7", "-width", "2", "-capstyle", "round"]
    discard <| run [c, "create", "line", num Bubble.EdPop.sliderX0, num y, num tx, num y,
      "-fill", "#c1b0ec", "-width", "2", "-capstyle", "round"]
    discard <| run ["::safepdf::rrect", c, num (tx - 7), num (y - 7), num (tx + 7), num (y + 7),
      "3", "-fill", "#c3b5ee", "-outline", "#b3a3e6", "-tags", s!"thumb{row}"]

/-- Brings the Tk side in step with the Add text / Draw mode (task 9.9): the toggled look of
their buttons and the pop-over `.edbar`, placed under the active button (right-aligned, as the
Highlight pop-over). -/
def syncEditor (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let b (v : Bool) : String := if v then "1" else "0"
  discard <| run ["::safepdf::btnToggled", ".bar.text", b (s.ui.editor == .text)]
  discard <| run ["::safepdf::btnToggled", ".bar.draw", b (s.ui.editor == .draw)]
  if s.ui.edPop && s.ui.editor != .none && s.doc.isSome then
    drawEdPop s
    let w := if s.ui.editor == .draw then ".bar.draw" else ".bar.text"
    let num? (ws : List String) : App Rat := return (View.parseDecimal (← run ws)).getD 0
    let bx := (← num? ["winfo", "rootx", w]) - (← num? ["winfo", "rootx", "."])
    let bw ← num? ["winfo", "width", w]
    let ww ← num? ["winfo", "width", "."]
    discard <| run ["::safepdf::edShow", toString (Bubble.Popover.left bx bw ww).floor,
      toString (Bubble.EdPop.height s.ui.editor).floor]
  else discard <| run ["::safepdf::edHide"]

/-- Brings the Tk side in step with the Highlight tool state (task 9.8): the Edit menu's check
variables, the toolbar button's toggled look, and the pop-over (drawn and placed under the
Highlight button, right-aligned with it, `Bubble.Popover.left`; hidden when closed). -/
def syncTool (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let b (v : Bool) : String := if v then "1" else "0"
  discard <| run ["set", Menu.hlToolVar, b s.ui.tool]
  discard <| run ["set", Menu.showAllVar, b s.ui.showAll]
  discard <| run ["::safepdf::btnToggled", ".bar.select", b (Toolbar.pressed s.ui .select)]
  discard <| run ["::safepdf::btnToggled", ".bar.highlight", b s.ui.tool]
  if s.ui.popover && s.doc.isSome then
    drawPopover s
    let num? (w : List String) : App Rat := return (View.parseDecimal (← run w)).getD 0
    let bx := (← num? ["winfo", "rootx", ".bar.highlight"]) - (← num? ["winfo", "rootx", "."])
    let bw ← num? ["winfo", "width", ".bar.highlight"]
    let ww ← num? ["winfo", "width", "."]
    discard <| run ["::safepdf::popShow", toString (Bubble.Popover.left bx bw ww).floor]
  else discard <| run ["::safepdf::popHide"]
  syncEditor st
  refreshCursor st

/-- Sets the current highlight colour (and the colour menus' radio variable; the pop-over's
ring follows). -/
def setColor (st : IO.Ref State) (c : Marks.Color) : App Unit := do
  App.modifyRef st ({ · with hlColor := c })
  discard <| run ["set", Menu.colorVar, c.name]
  if (← App.getRef st).ui.popover then syncTool st

/-- Handles `highlight [COLOR]` (toolbar, `h`, Edit → Highlight selection, a colour entry):
with a selection, highlights it (its quads are the C3 glyph boxes of the selected line runs,
`Select.rangeBoxes`) in `COLOR` or the current colour, selects the new mark and clears the
text selection; else, with a selected mark and a colour, recolours that mark; else only
makes `COLOR` the current colour. Hook for the selection bubble (task 9.8). -/
def highlight (st : IO.Ref State) (color : Option String) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  let chosen := color.bind Marks.Color.ofName
  let c := chosen.getD s.hlColor
  setColor st c
  match s.sel with
  | some (p, a, b) =>
    let .ok ix ← pageIndex st p | return
    match s.marks.addHighlight p c (Select.rangeBoxes ix.cells a b) with
    | some (marks, id) =>
      if let some why := capCheck s marks "highlight" p then
        setStatus why
        return
      App.modifyRef st ({ · with marks, markSel := some id, sel := none })
      marksChanged st
      repaint st
      setStatus s!"page {p + 1}: highlighted {(Select.rangeText ix.cells a b).length} \
        characters in {c.name} (click it to select it; Delete removes it)"
    | none => setStatus "nothing to highlight"
  | none =>
    match s.markSel, chosen with
    | some id, some c =>
      if ((s.marks.find? id).map (·.isEditor)).getD false then
        setStatus s!"highlight colour: {c.name} (a text box or drawing takes its colour from \
          its own pop-over)"
      else
      App.modifyRef st ({ · with marks := s.marks.recolor id c })
      marksChanged st
      if !(← updatePreview st) then repaint st
      setStatus s!"mark recoloured: {c.name}"
    | _, some c => setStatus s!"highlight colour: {c.name} (select text, then Highlight)"
    | _, none => setStatus "select text first (drag over it or double-click a word), then Highlight"

/-! ### The note editor (task 16.4, the mode machine `Note.step`) -/

/-- The note editor's mode, closed when the `.note` window is gone (a document was opened or
closed, or the window was destroyed otherwise). -/
def noteModeNow (st : IO.Ref State) : App Note.Mode := do
  let m := (← App.getRef st).noteMode
  if m.isOpen && (← try run ["winfo", "exists", ".note"] catch _ => pure "0") != "1" then
    App.modifyRef st ({ · with noteMode := .closed })
    return .closed
  return m

/-- The text the note editor shows now (empty when it is closed). -/
def noteShown : App String := do
  try run [".note.t", "get", "1.0", "end - 1 chars"] catch _ => pure ""

/-- Opens the editor window of note `id` showing `text` next to the note's icon (the
`openWindow` effect); at the top left of the page canvas when the icon is not laid out. -/
def noteWindow (st : IO.Ref State) (id : Nat) (text : String) : App Unit := do
  let s ← App.getRef st
  let (some rx, some ry) := ((← run ["winfo", "rootx", ".c"]).toInt?,
    (← run ["winfo", "rooty", ".c"]).toInt?) | return
  let mut x : Int := rx + 40
  let mut y : Int := ry + 40
  if let some m := s.marks.find? id then
    if let some sl := slotOf s m.page then
      if let some ib := m.iconBox sl.vp.box then
        let (_, y0, x1, _) := sl.rect ib
        if let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
            View.parseDecimal (← run [".c", "canvasy", "0"])) then
          x := rx + (x1 - vx).ceil + 8
          y := ry + (y0 - vy).floor
  discard <| run ["::safepdf::noteOpen", toString id, text, toString (max 0 x),
    toString (max 0 y)]

/-- Stores `text` into note `id` (the editor's `save` effect; Save, Return, a click-away). -/
def noteSave (st : IO.Ref State) (idS text : String) : App Unit := do
  let some id := idS.toNat? | return
  let s ← App.getRef st
  let some m := s.marks.find? id | return
  if m.text == text then
    setStatus "note unchanged"
    return
  App.modifyRef st ({ · with marks := s.marks.setText id text })
  marksChanged st
  if !(← updatePreview st) then drawOverlay st
  setStatus s!"note saved ({text.length} characters)"

/-- Removes mark `id` and, for a highlight, its comment (`Marks.Store.removeWithComment`);
the note editor is not told (`deleteMark` tells it). -/
def deleteMarkCore (st : IO.Ref State) (id : Nat) : App Unit := do
  let s ← App.getRef st
  let some m := s.marks.find? id | return
  App.modifyRef st ({ · with marks := s.marks.removeWithComment id,
                             markSel := if s.markSel == some id then none else s.markSel })
  marksChanged st
  if !(← updatePreview st) then repaint st
  setStatus s!"{markName m} deleted"

/-- Carries out one effect of the note editor (`Note.Effect`, task 16.4). Texts reach Tcl as
words (`run` quotes every word), never as script. -/
def noteApply (st : IO.Ref State) : Note.Effect → App Unit
  | .save id t => noteSave st (toString id) t
  | .delete id => deleteMarkCore st id
  | .reload t => discard <| run ["::safepdf::noteReload", t]
  | .newline => discard <| run ["::safepdf::noteNewline"]
  | .closeWindow => discard <| run ["::safepdf::noteClose"]
  | .openWindow id t => noteWindow st id t
  | .raise => discard <| run ["::safepdf::noteRaise"]
  | .view => discard <| run ["::safepdf::noteMode", "view"]
  | .edit => discard <| run ["::safepdf::noteMode", "edit"]

/-- The status line after a step of the note editor from mode `m` to `m'` with effects `fx`
(`none`: keep what the effects said, e.g. `noteSave`'s "note saved"). -/
def noteStepStatus (m m' : Note.Mode) (e : Note.Event) (fx : List Note.Effect) :
    Option String :=
  let deleted := fx.any fun | .delete _ => true | _ => false
  let saved := fx.any fun | .save .. => true | _ => false
  let opened := fx.any fun | .openWindow .. => true | _ => false
  let reloaded := fx.any fun | .reload _ => true | _ => false
  let isEdit : Note.Mode → Bool := fun | .edit _ => true | _ => false
  if deleted then
    some (if e == .deleteButton then "note deleted" else "empty note removed")
  else if saved then none
  else if isEdit m' && !(isEdit m && m.id? == m'.id?) then
    some "editing the note: Return saves, Ctrl+Return starts a new line, Escape cancels"
  else if opened then
    some "note: double-click the text (or Edit) to change it"
  else if reloaded && isEdit m && !isEdit m' then some "note edits discarded"
  else match e with
    | .enter _ | .saveButton _ => if isEdit m then some "note unchanged" else none
    | _ => none

#guard noteStepStatus .closed (.view 1) (.openNote 1 "") [.openWindow 1 "a", .view] ==
  some "note: double-click the text (or Edit) to change it"
#guard noteStepStatus (.view 1) (.edit 1) .doubleClick [.edit] ==
  some "editing the note: Return saves, Ctrl+Return starts a new line, Escape cancels"
#guard noteStepStatus (.edit 1) (.view 1) (.escape "x") [.reload "a", .view] ==
  some "note edits discarded"
#guard noteStepStatus (.edit 1) .closed (.clickAway "") [.delete 1, .closeWindow] ==
  some "empty note removed"
#guard noteStepStatus (.edit 1) (.view 1) (.enter "b") [.save 1 "b", .view] == none
#guard noteStepStatus (.edit 1) (.view 1) (.enter "a") [.view] == some "note unchanged"

/-- **One step of the note editor** (task 16.4): `Note.step` on the store as it is now and the
current mode, then its effects in order (`noteApply`), then the status line
(`noteStepStatus`). Every way the editor changes goes through here: the editor's own keys and
buttons (`noteEvent`), opening a note (`openNote`), the click-away and Escape dismissals
(`dismiss`), and a store changed elsewhere (`changed`, from `deleteMark` and `undoRedo`). -/
def noteStep (st : IO.Ref State) (e : Note.Event) : App Unit := do
  let m ← noteModeNow st
  let (m', fx) := Note.step (← App.getRef st).marks m e
  App.modifyRef st ({ · with noteMode := m' })
  for x in fx do noteApply st x
  if let some msg := noteStepStatus m m' e fx then setStatus (← keyText msg)

/-- Opens the editor of note `id` (a click on its icon, a new note, a highlight's Comment):
the `open` event of `Note.step` (a new note opens in edit, any other in view; another open
note is closed first as by a click-away). -/
def openNote (st : IO.Ref State) (id : Nat) : App Unit := do
  noteStep st (.openNote id (← noteShown))

/-- Handles `noteEv WORD [TEXT]` from the editor window (`::safepdf::noteEv`;
`Note.Event.ofWords`). Unknown words are ignored. -/
def noteEvent (st : IO.Ref State) (words : List String) : App Unit := do
  if let some e := Note.Event.ofWords words then noteStep st e

/-- Removes mark `id` (Delete, Edit → Delete mark, a highlight's bubble Delete); the note
editor is told (`changed`: it closes when its note went, the note or a deleted highlight's
comment). -/
def deleteMark (st : IO.Ref State) (id : Nat) : App Unit := do
  deleteMarkCore st id
  noteStep st .changed

/-- Handles `note [X Y]` (Edit → Add note…, the selection bubble's Add comment, or the context
menu at window position `(X, Y)`). Without a position: a note anchored to the selection on the
shown page (a comment on that text); else, with a highlight selected, opens that highlight's
comment (the note anchored to its quads, `Marks.Store.noteOn`) or adds one in its colour (task
9.8); else a note at the window centre. With a position (right-click → Add note…, task 10.17):
a note at the page point under it, unless the click is inside the selection's highlight boxes
(`Marks.noteAnchor`), which makes it a comment on the selection. Selects it, opens its popup. -/
def addNote (st : IO.Ref State) (pos : Option (Int × Int)) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone || (shownBox s).isNone then return
  let mut anchor : Option Marks.Anchor := none
  let mut page := s.page
  -- The point under the click, and the selection's boxes on that page (empty: not there).
  let click ← match pos with
    | some (wx, wy) => pagePointAt st wx wy
    | none => pure none
  let mut selQs : List Box := []
  let mut selPage := s.page
  if let some (p, a, b) := s.sel then
    if (slotOf s p).isSome then
      if let .ok ix ← pageIndex st p then
        selQs := Select.rangeBoxes ix.cells a b
        selPage := p
  if let some (pg, pt) := click then
    -- A click on another page than the selection is never inside it.
    anchor := Marks.noteAnchor (if pg == selPage then selQs else []) (some pt)
    page := if (anchor.map fun | .quads _ _ => true | _ => false) == some true then selPage else pg
  else if pos.isNone then
    anchor := Marks.noteAnchor selQs none
    page := selPage
  -- The comment of the selected highlight (the edit bubble's Comment, task 9.8): its note,
  -- or a new note anchored to its quads in its colour.
  let mut color := Marks.Color.yellow
  if anchor.isNone && pos.isNone then
    if let some m := s.markSel.bind s.marks.find? then
      if (slotOf s m.page).isSome && !m.isNote && !m.quads.isEmpty then
        if let some id := s.marks.noteOn m.page m.quads then
          setStatus s!"page {m.page + 1}: comment of the {m.color.name} highlight"
          openNote st id
          return
        anchor := some (.quads m.quads none)
        page := m.page
        color := m.color
  if anchor.isNone then
    let (wx, wy) := (((s.canvasW / 2 : Nat) : Int), ((s.canvasH / 2 : Nat) : Int))
    if let some (pg, p) ← pagePointAt st wx wy then
      anchor := some (.point p)
      page := pg
  let some anc := anchor | return
  let (marks, id) := s.marks.addNote page color "" anc
  if let some why := capCheck s marks "note" page then
    setStatus why
    return
  App.modifyRef st ({ · with marks, markSel := some id, sel := none })
  marksChanged st
  repaint st
  openNote st id
  setStatus (← keyText s!"page {page + 1}: note added (type its text; Return saves, \
    Ctrl+Return starts a new line, Escape cancels)")

/-- Handles `markDelete`: removes the selected mark. -/
def markDelete (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  match s.markSel with
  | some id => deleteMark st id
  | none => if s.doc.isSome then setStatus "no mark selected (click a highlight or note)"

/-- Selects the mark under point `p` of page `pg`, if any (a note also opens its
popup when `openIt` is set). Returns whether there was one. -/
def selectMarkAt (st : IO.Ref State) (pg : Nat) (p : Pt) (openIt : Bool) : App Bool := do
  let s ← App.getRef st
  let some sl := slotOf s pg | return false
  let store := if s.ui.showAll then s.marks
    else { s.marks with marks := s.marks.marks.filter (!·.isHighlight) }
  match store.hitAt sl.vp.box pg p with
  | some id =>
    App.modifyRef st ({ · with markSel := some id })
    drawOverlay st
    if let some m := s.marks.find? id then
      setStatus s!"{markName m} selected (Delete removes it; a colour in the Highlight menu \
        recolours it)"
      if openIt && m.isNote then openNote st id
    return true
  | none => return false

/-- Handles `popup X Y RX RY` (right button at window `(X, Y)`, screen `(RX, RY)`): remembers
the point for Add note…, selects the mark under it (or deselects the selected one when there
is none), sets the states of the mark entries and
posts the context menu. -/
def popup (st : IO.Ref State) (x y rx ry : String) : App Unit := do
  discard <| run ["set", "::safepdf::popX", x]
  discard <| run ["set", "::safepdf::popY", y]
  if let (some wx, some wy) := (x.toInt?, y.toInt?) then
    if let some (pg, p) ← pagePointAt st wx wy then
      if !(← selectMarkAt st pg p false) && (← App.getRef st).markSel.isSome then
        App.modifyRef st ({ · with markSel := none })
        drawOverlay st
  let s ← App.getRef st
  let on (b : Bool) : String := if b then "normal" else "disabled"
  let doc := s.doc.isSome && s.shown.isSome
  discard <| run [Menu.popPath, "entryconfigure", Menu.popColorsLabel, "-state", on doc]
  discard <| run [Menu.popPath, "entryconfigure", Menu.Cmd.addNote.label, "-state", on doc]
  discard <| run [Menu.popPath, "entryconfigure", Menu.Cmd.deleteMark.label, "-state",
    on (doc && s.markSel.isSome)]
  if s.smokeDir.isNone then discard <| run ["tk_popup", Menu.popPath, rx, ry]

/-- Status line after the Highlight tool was turned on or off. -/
def toolStatus (st : IO.Ref State) : App Unit := do
  if (← App.getRef st).ui.tool then
    setStatus "Highlight tool on: choose the highlight colour, then select text (it is \
      highlighted at once; Escape closes the pop-over, the button ends the tool)"
  else setStatus "Highlight tool off"

/-- The toolbar's Highlight button (`Bubble.Ui.toolClick`): with a selection, highlights it in
the current colour (task 9.4); without one, turns the Highlight tool on with its pop-over, or
off (task 9.8, PDF.js's editor mode button). -/
def toolHighlight (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let (u, hl) := s.ui.toolClick s.sel.isSome
  if hl then highlight st none
  else
    App.modifyRef st ({ · with ui := u })
    syncTool st
    toolStatus st

/-- Edit → Highlight tool: turns the tool (and its pop-over) on or off (task 9.8). -/
def hlToolToggle (st : IO.Ref State) : App Unit := do
  if (← App.getRef st).doc.isNone then return
  App.modifyRef st fun s => { s with ui := s.ui.toggleTool }
  syncTool st
  toolStatus st

/-- "Show all" (the pop-over switch, Edit → Show all highlights; task 9.8): hides or shows all
highlights of the page view (notes stay); a hidden highlight cannot stay selected. -/
def toggleShowAll (st : IO.Ref State) : App Unit := do
  App.modifyRef st fun s =>
    let on := !s.ui.showAll
    let keep := on || ((s.markSel.bind s.marks.find?).map (!·.isHighlight)).getD true
    { s with ui := { s.ui with showAll := on }, markSel := if keep then s.markSel else none }
  repaint st
  syncTool st
  setStatus (if (← App.getRef st).ui.showAll then "highlights shown" else "highlights hidden (Show all is off)")

/-- A press in the pop-over at `(x, y)` (`Bubble.Popover.hit`): a swatch makes its colour the
current one and recolours a selected highlight (PDF.js applies the parameters to the selected
editor); the slider sets the thickness (and follows drags, `popDrag`); the switch toggles
"Show all". -/
def popClick (st : IO.Ref State) (xs ys : String) : App Unit := do
  let (some x, some y) := (xs.toInt?, ys.toInt?) | return
  App.modifyRef st ({ · with popSlide := false })
  match Bubble.Popover.hit x y with
  | some (.color c) =>
    setColor st c
    let s ← App.getRef st
    match s.markSel.bind s.marks.find? with
    | some m =>
      if m.isHighlight then
        App.modifyRef st ({ · with marks := s.marks.recolor m.id c })
        marksChanged st
        if !(← updatePreview st) then repaint st
        setStatus s!"highlight recoloured: {c.name}"
      else setStatus s!"highlight colour: {c.name}"
    | none => setStatus s!"highlight colour: {c.name}"
  | some .slider =>
    App.modifyRef st fun s => { s with popSlide := true,
                                       ui := s.ui.setThickness (Bubble.Popover.thicknessAt x) }
    syncTool st
    setStatus s!"thickness {(← App.getRef st).ui.thickness} (used by free highlights)"
  | some .toggle => toggleShowAll st
  | none => pure ()

/-- A drag in the pop-over after a press on the slider moves it (`Bubble.Popover.thicknessAt`). -/
def popDrag (st : IO.Ref State) (xs _ys : String) : App Unit := do
  let some x := xs.toInt? | return
  let s ← App.getRef st
  if !s.popSlide then return
  let v := Bubble.Popover.thicknessAt x
  if v == s.ui.thickness then return
  App.modifyRef st fun s => { s with ui := s.ui.setThickness v }
  syncTool st
  setStatus s!"thickness {v} (used by free highlights)"

/-! ## Dismissing transients (task 10.6) -/

/-- The transients open now (`Toolbar.Transient`, in `Transient.order`): the note popup and
the bars from Tk (a bar counts as open while it is packed), the picker and the pop-overs
from the tool state (a pop-over only with a document, as `syncTool` shows it). -/
def openTransients (st : IO.Ref State) : App (List Toolbar.Transient) := do
  let s ← App.getRef st
  let packed (w : String) : App Bool := do
    return !(← try run ["winfo", "manager", w] catch _ => pure "").isEmpty
  let note := (← try run ["winfo", "exists", ".note"] catch _ => pure "0") == "1"
  let goto ← packed ".goto"
  let find ← packed ".find"
  let hl := s.ui.popover && s.doc.isSome
  let ed := s.ui.edPop && s.ui.editor != .none && s.doc.isSome
  return Toolbar.Transient.order.filter fun
    | .note => note
    | .picker => s.pickerAt.isSome || s.ui.picker
    | .hlPop => hl
    | .edPop => ed
    | .goto => goto
    | .find => find

/-- Closes transient `t` the way its own Close does: the note editor through the mode machine
(task 16.4, `Note.step`): `escape` for Escape (`esc`; in edit it only leaves edit mode,
`Note.escapeCloses`), else `clickAway` (edit: the text is saved, a blank note removed; view:
closed, 9.r12), never a bare `destroy .note`; the bars through `hideFind` / `hideGoto`, the
picker and the pop-overs in the tool state (`Transient.closeUi`: the tool and the mode stay
on). -/
def dismiss (st : IO.Ref State) (t : Toolbar.Transient) (esc : Bool := false) : App Unit := do
  match t with
  | .note =>
    let shown ← noteShown
    noteStep st (if esc then .escape shown else .clickAway shown)
  | .goto => discard <| run ["::safepdf::hideGoto"]
  | .find => discard <| run ["::safepdf::hideFind"]
  | .picker =>
    App.modifyRef st fun s => { s with ui := t.closeUi s.ui }
    drawOverlay st
  | .hlPop | .edPop =>
    App.modifyRef st fun s => { s with ui := t.closeUi s.ui }
    syncTool st

/-- Handles `clickAway W` (task 10.6): a mouse press on widget `W` of the main window closes
the open transients it lies outside of (`Toolbar.onClick`). The press is not consumed: the
widget's own bindings have already run (the binding sits on the tag `all`). -/
def clickAway (st : IO.Ref State) (w : String) : App Unit := do
  -- Task 16.4: a press on the icon of the note being shown (to drag it, or the second press
  -- of a double click) is not a click-away for its editor.
  let keep := (← App.getRef st).keepNote
  App.modifyRef st ({ · with keepNote := false })
  for t in Toolbar.onClick (← openTransients st) w do
    match t with
    | .note => if !keep then dismiss st t
    | _ => dismiss st t

/-- Handles `opening find` / `opening goto` (task 10.6): before a bar opens, its rival closes
(`Toolbar.onOpen`; the pop-overs' rivalry is in `Bubble.Ui`). -/
def opening (st : IO.Ref State) (name : String) : App Unit := do
  let t : Option Toolbar.Transient := match name with
    | "find" => some .find
    | "goto" => some .goto
    | _ => none
  let some t := t | return
  for u in Toolbar.onOpen (← openTransients st) t do dismiss st u

/-- Escape (tasks 9.8, 10.6): closes the topmost open transient (`Toolbar.onEscape`: the note
popup, the picker, a pop-over, then the go-to or find bar); only when none was open does it
leave full screen or bring back what the document hid (task 9.r8, `escapeWindow`). Every
Escape also dismisses the bubble (the text selection and the selected mark are cleared, the
picker with it) and ends a drawing session; the Highlight tool and the Add text / Draw mode
stay on. -/
def escape (st : IO.Ref State) : App Unit := do
  let closed := Toolbar.onEscape (← openTransients st)
  for t in closed do dismiss st t (esc := true)
  if closed.isEmpty then discard <| escapeWindow st
  App.modifyRef st fun s => { s with ui := { s.ui with picker := false }, sel := none, markSel := none,
                                     pressPt := none, inkSession := none }
  drawOverlay st
  syncTool st

/-- A mouse press at window `(wx, wy)` on the bubble or its colour picker (task 9.8): a picker
row recolours the selected highlight; the colour button opens or closes the picker; the other
buttons run their `Menu.Cmd` script (`Bubble.Btn.cmd?`) at the next idle moment, as a menu
entry would. Returns whether the press was on them (then it is not a text selection). -/
def bubbleClick (st : IO.Ref State) (wx wy : Int) : App Bool := do
  let s ← App.getRef st
  if s.bubble.isNone && s.pickerAt.isNone then return false
  let some (cx, cy) ← canvasPos wx wy | return false
  if let some pr := s.pickerAt then
    if pr.contains cx cy then
      App.modifyRef st ({ · with bubblePress := true })
      if let some c := Bubble.pickerHit pr cx cy then
        App.modifyRef st fun s => { s with ui := { s.ui with picker := false } }
        highlight st (some c.name)
      return true
  if let some (k, r) := s.bubble then
    if r.contains cx cy then
      App.modifyRef st ({ · with bubblePress := true })
      discard <| run ["::safepdf::bubTipHide"]
      match Bubble.hit k r cx cy with
      | some .color =>
        App.modifyRef st fun s => { s with ui := { s.ui with picker := !s.ui.picker } }
        drawOverlay st
      | some b =>
        if let some c := b.cmd? then discard <| run ["after", "idle", c.script]
      | none => pure ()
      return true
  return false

/-! ## Add text and Draw (task 9.9) -/

/-- Opens the free-text editor on page `pg` with its box's upper-left corner at `pos` (page
space), holding `text`, at font size `size` in colour `rgb`; `id` is the mark it edits
(`none`: a new one). -/
def ftOpenAt (st : IO.Ref State) (id : Option Nat) (pg : Nat) (pos : Pt) (text : String)
    (size : Nat) (rgb : Marks.Rgb) : App Unit := do
  let s ← App.getRef st
  let some sl := slotOf s pg | return
  let pad := SafePdf.Core.Write.Annots.ftPad
  let (x, y, _, _) := sl.rect ⟨pos.x + pad, pos.y - pad, pos.x + pad, pos.y - pad⟩
  discard <| run ["::safepdf::ftOpen", num x, num y, text,
    toString (max 1 (((size : Rat) * sl.vp.zoom + 1 / 2).floor.toNat)), Marks.rgbHex rgb]
  App.modifyRef st ({ · with ftEdit := some ⟨id, pg, pos, size, rgb⟩, sel := none, pressPt := none })
  drawOverlay st
  setStatus s!"page {pg + 1}: type the text (a click elsewhere or Escape finishes it)"

/-- Commits the open free-text editor (a click elsewhere, Escape, a tool change, Save): a new
box becomes a free-text mark (dropped when empty); an edited one gets the new text (deleted
when emptied). Returns whether an editor was open. -/
def commitFt (st : IO.Ref State) : App Bool := do
  let s ← App.getRef st
  let some fe := s.ftEdit | return false
  let raw ← try run [".c.ft", "get", "1.0", "end - 1 chars"] catch _ => pure ""
  discard <| run ["destroy", ".c.ft"]
  discard <| run [".c", "delete", "ftedit"]
  discard <| run ["focus", ".c"]
  App.modifyRef st ({ · with ftEdit := none })
  let t := String.ofList ((raw.toList.reverse.dropWhile (· == '\n')).reverse)
  let blank := t.all Char.isWhitespace
  match fe.id with
  | none =>
    if blank then
      drawOverlay st
      setStatus "empty text box discarded"
    else
      let (marks, id) := s.marks.add fe.page .yellow (.freeText t fe.pos fe.size fe.rgb)
      if let some why := capCheck s marks "text box" fe.page then
        drawOverlay st
        setStatus why
        return true
      App.modifyRef st ({ · with marks, markSel := some id })
      marksChanged st
      drawOverlay st
      setStatus s!"page {fe.page + 1}: text added ({t.length} characters; drag it to move it, \
        double-click to edit, Delete removes it)"
  | some id =>
    if blank then
      App.modifyRef st fun s => { s with marks := s.marks.remove id,
                                         markSel := if s.markSel == some id then none else s.markSel }
      marksChanged st
      if !(← updatePreview st) then drawOverlay st
      setStatus "text box deleted (emptied)"
    else if ((s.marks.find? id).map (·.text)) == some t then
      drawOverlay st
      setStatus "text unchanged"
    else
      App.modifyRef st ({ · with marks := s.marks.setText id t, markSel := some id })
      marksChanged st
      if !(← updatePreview st) then drawOverlay st
      setStatus s!"text edited ({t.length} characters)"
  return true

/-- Status line after the Add text / Draw mode changed. -/
def editorStatus (st : IO.Ref State) : App Unit := do
  match (← App.getRef st).ui.editor with
  | .text => setStatus "Add text: click on the page to place a text box (font colour and size in \
      the pop-over; Escape closes it, the button ends the mode)"
  | .draw => setStatus "Draw: drag on the page to draw (colour, thickness and opacity in the \
      pop-over; the strokes until Escape or the end of the mode form one drawing)"
  | .none => setStatus "Add text / Draw off"

/-- The toolbar's Add text or Draw button: turns that mode on (with its pop-over; the Highlight
tool off) or off (`Bubble.Ui.selectEditor`); an open text box is committed and a drawing
session ends. -/
def toggleEditor (st : IO.Ref State) (e : Bubble.Editor) : App Unit := do
  if (← App.getRef st).doc.isNone then return
  discard <| commitFt st
  App.modifyRef st fun s => { s with ui := s.ui.selectEditor e, inkSession := none }
  syncTool st
  editorStatus st

/-- Applies a pop-over change to the selected mark when it is of the mode's kind (`pred`),
as PDF.js applies the parameters to the selected editor. `merge`: a step of a slider drag
(one undo step per drag, task 10.7). -/
def edApply (st : IO.Ref State) (pred : Marks.Mark → Bool)
    (f : Marks.Store → Nat → Marks.Store) (merge : Bool := false) : App Unit := do
  let s ← App.getRef st
  let some m := s.markSel.bind s.marks.find? | return
  if !pred m then return
  App.modifyRef st ({ · with marks := f s.marks m.id })
  marksChanged st merge
  if !(← updatePreview st) then drawOverlay st

/-- Whether a mark is free text / ink. -/
def isFt (m : Marks.Mark) : Bool := match m.kind with | .freeText .. => true | _ => false
/-- See `isFt`. -/
def isInk (m : Marks.Mark) : Bool := match m.kind with | .ink .. => true | _ => false

/-- Sets slider `row` of the pop-over to the value at x position `x`. -/
def edSlideTo (st : IO.Ref State) (row : Nat) (x : Rat) : App Unit := do
  let s ← App.getRef st
  let (sl, old) := edSlider s.ui row
  let v := sl.valueAt x
  if v == old then return
  match s.ui.editor, row with
  | .draw, 2 =>
    App.modifyRef st fun s => { s with ui := { s.ui with inkOpacity := v } }
    edApply st isInk (fun ms id => ms.setOpacity id v) (merge := true)
    setStatus s!"opacity {v}%"
  | .draw, _ =>
    App.modifyRef st fun s => { s with ui := { s.ui with inkThick := v } }
    edApply st isInk (fun ms id => ms.setSize id v) (merge := true)
    setStatus s!"thickness {v}"
  | _, _ =>
    App.modifyRef st fun s => { s with ui := { s.ui with ftSize := v },
                                       ftEdit := s.ftEdit.map ({ · with size := v }) }
    edApply st isFt (fun ms id => ms.setSize id v) (merge := true)
    setStatus s!"font size {v}"
  syncTool st
  drawOverlay st

/-- A press in the Add text / Draw pop-over at `(x, y)` (`Bubble.EdPop.hit`): a swatch sets
the colour, a slider row its value (drags follow, `edDrag`); both apply to the selected mark
of the mode's kind and to an open text box. -/
def edClick (st : IO.Ref State) (xs ys : String) : App Unit := do
  let (some x, some y) := (xs.toInt?, ys.toInt?) | return
  App.modifyRef st ({ · with edSlide := none })
  let s ← App.getRef st
  match Bubble.EdPop.hit s.ui.editor x y with
  | some (.color i) =>
    let some c := Bubble.EdPop.palette[i]? | return
    if s.ui.editor == .draw then
      App.modifyRef st fun s => { s with ui := { s.ui with inkColor := c } }
      edApply st isInk fun ms id => ms.setRgb id c
    else
      App.modifyRef st fun s => { s with ui := { s.ui with ftColor := c },
                                         ftEdit := s.ftEdit.map ({ · with rgb := c }) }
      edApply st isFt fun ms id => ms.setRgb id c
    syncTool st
    drawOverlay st
    setStatus s!"colour {Marks.rgbHex c}"
  | some (.slider row) =>
    -- A new drag: its steps form one undo step of their own (task 10.7).
    App.modifyRef st fun s => { s with edSlide := some row, markHist := s.markHist.seal }
    edSlideTo st row x
  | none => pure ()

/-- A drag in the pop-over after a press on a slider moves it. -/
def edDrag (st : IO.Ref State) (xs _ys : String) : App Unit := do
  let some x := xs.toInt? | return
  let some row := (← App.getRef st).edSlide | return
  edSlideTo st row x

/-- Starts a stroke at point `p` of page `pg` (Draw mode, task 9.9): canvas line `inkcur` in
the drawing's colour and thickness. -/
def inkBegin (st : IO.Ref State) (pg : Nat) (p : Pt) : App Unit := do
  let s ← App.getRef st
  let some sl := slotOf s pg | return
  let (x, y, _, _) := sl.rect ⟨p.x, p.y, p.x, p.y⟩
  App.modifyRef st ({ · with inkStroke := some (pg, #[p]), sel := none, pressPt := none,
                             bubble := none })
  discard <| run [".c", "delete", "bub"]
  discard <| run ["::safepdf::inkStart", num x, num y,
    num (max 1 ((s.ui.inkThick : Rat) * sl.vp.zoom)), Marks.rgbHex s.ui.inkColor]

/-- Ends the stroke being drawn: it joins the session's drawing when that is still unsaved and
on the same page, else it starts a new drawing (one ink mark per session, as PDF.js). -/
def inkEnd (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some (pg, pts) := s.inkStroke | return
  App.modifyRef st ({ · with inkStroke := none })
  discard <| run [".c", "delete", "inkcur"]
  let stroke := pts.toList
  let joins := s.inkSession.bind fun id => (s.marks.find? id).filter fun m =>
    m.page == pg && !s.marks.isSaved id && isInk m
  let (marks, id, n) := match joins with
    | some m => (s.marks.addStroke m.id stroke, m.id, match m.kind with
        | .ink ss .. => ss.length + 1
        | _ => 1)
    | none =>
      let (ms, id) := s.marks.add pg .yellow
        (.ink [stroke] s.ui.inkThick s.ui.inkOpacity s.ui.inkColor)
      (ms, id, 1)
  if joins.isNone then
    if let some why := capCheck s marks "drawing" pg then
      drawOverlay st
      setStatus why
      return
  App.modifyRef st ({ · with marks, inkSession := some id, markSel := some id })
  marksChanged st
  drawOverlay st
  setStatus s!"page {pg + 1}: drawing with {n} stroke(s) (Escape ends it; Delete removes it)"

/-- A drag to window `(wx, wy)` while a stroke is drawn: adds the point when it is at least a
pixel away from the last one; on release the stroke ends (`inkEnd`). -/
def inkMove (st : IO.Ref State) (wx wy : Int) (final : Bool) : App Unit := do
  let s ← App.getRef st
  let some (pg, pts) := s.inkStroke | return
  if let some p ← pagePointOn st pg wx wy then
    if let (some sl, some last) := (slotOf s pg, pts.back?) then
      let d := sl.vp.zoom * (max (p.x - last.x) (last.x - p.x) + max (p.y - last.y) (last.y - p.y))
      if d ≥ 1 then
        App.modifyRef st ({ · with inkStroke := some (pg, pts.push p) })
        let (x, y, _, _) := sl.rect ⟨p.x, p.y, p.x, p.y⟩
        discard <| run ["::safepdf::inkAdd", num x, num y]
  if final then inkEnd st

/-- The marks a click can hit: all of them, or none of the highlights while "Show all" is off
(task 9.8). -/
def hittable (s : State) : Marks.Store :=
  if s.ui.showAll then s.marks
  else { s.marks with marks := s.marks.marks.filter (!·.isHighlight) }

/-- The note whose icon is the topmost mark under page point `p` of page `pg` (task 16.4: a
press there starts a drag of the note; its quads do not). -/
def noteIconAt (s : State) (pg : Nat) (p : Pt) : Option Marks.Mark := do
  let sl ← slotOf s pg
  let id ← (hittable s).hitAt sl.vp.box pg p
  let m ← s.marks.find? id
  if m.isNote && (m.iconBox sl.vp.box).any (Marks.Box.contains · p) then some m else none

/-- How far (in pixels, along x plus along y) the pointer must move after a press on a note
icon before the press is a drag (task 16.4): less is a click, which opens the note, so a
click or a double click is never a tiny move. -/
def noteDragPx : Rat := 4

/-- The status line after note `m` (before the move) was dragged to `moved`. -/
def noteMoveStatus (s : Marks.Store) (m moved : Marks.Mark) : String :=
  match moved.kind with
  | .note _ (.quads _ none) => "the note's icon is back at its place"
  | .note _ (.quads _ (some _)) =>
    if s.isComment m then
      s!"comment moved (it stays the comment of its {m.color.name} highlight; the dashed \
        line leads to it)"
    else "note moved (it stays anchored to its text; the dashed line leads to it)"
  | _ => "note moved"

/-- A drag of note `id` from page point `p0` to `p` on the page of slot `sl` (task 16.4):
past `noteDragPx` its canvas items follow the pointer (drawn again at the moved place,
`Store.moveNote`, with the leader line of a moved comment; a saved note, drawn by the
renderer, gets its icon on the canvas while dragged) and the cursor is a move cursor. On
release a drag moves the note (`Store.moveNote`: one undo step) and redraws it, saved notes
through the preview as moved saved free text and ink; a release before `noteDragPx` is a
click: the note is selected and its editor opens (`openNote`). -/
def noteDrag (st : IO.Ref State) (sl : Slot) (id : Nat) (p0 p : Pt) (final : Bool) :
    App Unit := do
  let s ← App.getRef st
  let some m := s.marks.find? id | return
  let dx := p.x - p0.x
  let dy := p.y - p0.y
  let far := sl.vp.zoom * (max dx (-dx) + max dy (-dy)) ≥ noteDragPx
  let bx := sl.vp.box
  if !final then
    App.modifyRef st ({ · with moveFrom := some (id, p0, p) })
    let shown := if far then m.moveIcon bx dx dy else m
    discard <| run [".c", "delete", s!"m{id}"]
    drawNote sl shown s!"mark m{id}" true
    if let some ib := shown.iconBox bx then
      let (x0, y0, x1, y1) := sl.rect ib
      discard <| run [".c", "create", "rectangle", toString (x0.floor - 2),
        toString (y0.floor - 2), toString (x1.ceil + 2), toString (y1.ceil + 2),
        "-outline", "#0060df", "-width", "2", "-tags", s!"mark m{id} marksel"]
    setCursor (if far then "fleur" else "hand2")
    if far then setStatus "moving the note (release to drop it)"
    return
  App.modifyRef st ({ · with moveFrom := none })
  if far then
    let marks := s.marks.moveNote bx id dx dy
    App.modifyRef st ({ · with marks, markSel := some id })
    marksChanged st
    if !(← updatePreview st) then drawOverlay st
    refreshCursor st
    setStatus (noteMoveStatus s.marks m ((marks.find? id).getD m))
  else
    App.modifyRef st ({ · with markSel := some id })
    drawOverlay st
    refreshCursor st
    openNote st id

/-- A drag of a free text or drawing (task 9.9): its canvas items follow the pointer; on
release the mark is moved by the distance dragged (`Marks.Store.translate`). A note is
dragged by `noteDrag` (task 16.4). -/
def moveDrag (st : IO.Ref State) (wx wy : Int) (final : Bool) : App Unit := do
  let s ← App.getRef st
  let some (id, p0, last) := s.moveFrom | return
  let some m := s.marks.find? id | return
  let some sl := slotOf s m.page | return
  let some p ← pagePointOn st m.page wx wy | return
  if m.isNote then
    noteDrag st sl id p0 p final
    return
  let (ax, ay, _, _) := sl.rect ⟨last.x, last.y, last.x, last.y⟩
  let (bx, by', _, _) := sl.rect ⟨p.x, p.y, p.x, p.y⟩
  discard <| run [".c", "move", s!"m{id}", num (bx - ax), num (by' - ay)]
  App.modifyRef st ({ · with moveFrom := if final then none else some (id, p0, p) })
  if final then
    let dx := p.x - p0.x
    let dy := p.y - p0.y
    if sl.vp.zoom * (max dx (-dx) + max dy (-dy)) ≥ 2 then
      App.modifyRef st fun s => { s with marks := s.marks.translate id dx dy }
      marksChanged st
      if !(← updatePreview st) then drawOverlay st
      setStatus s!"{markName m} moved"
    else drawOverlay st

/-- **Undo** (`undo`, Ctrl+Z, Edit → Undo) or **Redo** (Ctrl+Shift+Z, Edit → Redo) of a mark
edit (task 10.7, `Marks.History`): an open text box is committed first (its edit becomes the
step undone); the marks go back (forward) one step and are drawn again — saved marks through
the preview (9.5g), so a saved mark whose edit or deletion is undone shows as in the file and
the title's `*` goes when nothing is left to save. The selection is kept when its mark is
still there; a drawing session ends; the note editor is told (`changed`: it closes when its note
is gone, shows the restored text in view mode). -/
def undoRedo (st : IO.Ref State) (undo : Bool) : App Unit := do
  if (← App.getRef st).doc.isNone then return
  discard <| commitFt st
  -- In step with the store (every edit records itself; this only makes sure).
  App.modifyRef st fun s => { s with markHist := s.markHist.record s.marks.marks }
  let s ← App.getRef st
  let some (h, marks) := (if undo then s.markHist.undo s.marks else s.markHist.redo s.marks) | do
    setStatus (if undo then "nothing to undo" else "nothing to redo")
  let sel := s.markSel.filter fun id => (marks.find? id).isSome
  App.modifyRef st ({ · with marks, markHist := h, markSel := sel, inkSession := none,
                             moveFrom := none })
  marksChanged st
  if !(← updatePreview st) then repaint st
  -- Task 16.4: the note editor reloads the stored text in view (keeps the edits in edit) and
  -- closes when its note is gone (`Note.Event.changed`).
  noteStep st .changed
  let n := (if undo then h.future else h.past).length
  let left := if undo then h.past.length else h.future.length
  setStatus (← keyText (if undo then
      s!"undone ({left} more to undo, {n} to redo with Ctrl+Shift+Z)"
    else s!"redone ({left} more to redo, {n} to undo with Ctrl+Z)"))

/-- The free text or drawing under page point `p` of page `pg` (`Marks.Store.hitAt`). -/
def editorAt (s : State) (pg : Nat) (p : Pt) : Option Marks.Mark := do
  let sl ← slotOf s pg
  let id ← s.marks.hitAt sl.vp.box pg p
  (s.marks.find? id).filter (·.isEditor)

/-- The Select text button (task 10.8, `Toolbar.selectTool`): turns Highlight, Add text and
Draw off with their pop-overs (an open text box is committed, a drawing session ends); Select
text is then the active tool. Pressing it while it is active changes nothing. -/
def selectToolOn (st : IO.Ref State) : App Unit := do
  if (← App.getRef st).doc.isNone then return
  discard <| commitFt st
  App.modifyRef st fun s => { s with ui := Toolbar.selectTool s.ui, inkSession := none }
  syncTool st
  setStatus "Select text: drag over the text to select it; click a link to follow it, a mark \
    to select it"

/-- Handles `tool NAME` (an annotation tool or Save): Select text (task 10.8), Highlight (task 9.4), Add comment
(a note, `addNote`), Add text and Draw (task 9.9); Add image is not available yet (Print has no button for now). -/
def tool (st : IO.Ref State) (name : String) : App Unit := do
  match Toolbar.toolOf name with
  | some .select => selectToolOn st
  | some .highlight => toolHighlight st
  | some .comment => addNote st none
  | some .text => toggleEditor st .text
  | some .draw => toggleEditor st .draw
  | some t => setStatus s!"{t.tip}: not available yet ({t.task})"
  | none => setStatus s!"internal: unknown tool {name}"

/-! ## Selection, copy and search (task 8.2c) -/

/-- Status line after a selection change. -/
def selStatus (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some (p, a, b) := s.sel | return
  if let .ok ix ← pageIndex st p then
    setStatus s!"page {p + 1}: selected {(Select.rangeText ix.cells a b).length} characters \
      ({← keyText "Ctrl+C"} copies)"

/-- Mouse press at window position `(wx, wy)`: clears the selection and remembers the page
point where a drag starts. -/
def press (st : IO.Ref State) (wx wy : Int) : App Unit := do
  App.modifyRef st ({ · with bubblePress := false, moveFrom := none, keepNote := false })
  if ← bubbleClick st wx wy then return
  -- Task 9.9: a click elsewhere commits an open text box (and does nothing else, as PDF.js);
  -- in Draw mode a press starts a stroke; a press on a free text or drawing selects it and
  -- starts moving it.
  if ← commitFt st then
    App.modifyRef st ({ · with bubblePress := true })
    return
  if (← App.getRef st).ui.editor == .draw then
    if let some (pg, p) ← pagePointAt st wx wy then inkBegin st pg p
    return
  if let some (pg, p) ← pagePointAt st wx wy then
    if let some m := editorAt (← App.getRef st) pg p then
      App.modifyRef st fun s => { s with sel := none, pressPt := none, markSel := some m.id,
                                         moveFrom := some (m.id, p, p), ui := { s.ui with picker := false } }
      drawOverlay st
      let dbl := if isFt m then "; double-click edits it" else ""
      setStatus s!"{markName m} selected (drag to move it; Delete removes it{dbl})"
      return
    -- Task 16.4: a press on a note icon may start a drag of the note (`noteDrag`); released
    -- in place it opens the note. A press on the icon of the note being shown keeps its
    -- editor open (`keepNote`, read by the click-away that follows).
    if let some m := noteIconAt (← App.getRef st) pg p then
      let shownId := (← noteModeNow st).id?
      App.modifyRef st fun s => { s with sel := none, pressPt := none, markSel := some m.id,
                                         moveFrom := some (m.id, p, p), keepNote := shownId == some m.id,
                                         ui := { s.ui with picker := false } }
      drawOverlay st
      setStatus "note selected (drag the icon to move it; a click opens it, Delete removes it)"
      return
  App.modifyRef st fun s => { s with sel := none, pressPt := none, markSel := none,
                                     ui := { s.ui with picker := false } }
  if let some (pg, p) ← pagePointAt st wx wy then
    App.modifyRef st ({ · with pressPt := some p, pressPage := pg })
  drawOverlay st

/-- Mouse drag (`final`: release) to `(wx, wy)`: selects the glyphs from the one nearest to
the press point to the one nearest to this point, in reading order. A release where the press
was (a click) selects nothing. -/
def dragTo (st : IO.Ref State) (wx wy : Int) (final : Bool) : App Unit := do
  let s ← App.getRef st
  if s.bubblePress then
    if final then App.modifyRef st ({ · with bubblePress := false })
    return
  if s.inkStroke.isSome then inkMove st wx wy final; return
  if s.moveFrom.isSome then moveDrag st wx wy final; return
  let some p0 := s.pressPt | return
  if final then App.modifyRef st ({ · with pressPt := none })
  -- The drag selects on the page it started on (task 9.3).
  let pg := s.pressPage
  let some p1 ← pagePointOn st pg wx wy | return
  if final && p0 == p1 then
    -- A click in place: select the mark under it (task 9.4; marks lie above links), else
    -- activate the link under it (task 8.2d).
    if ← selectMarkAt st pg p1 true then return
    -- Add text mode: a click places a text box (task 9.9).
    if s.ui.editor == .text then
      ftOpenAt st none pg p1 "" s.ui.ftSize s.ui.ftColor
      return
    -- A file attachment annotation's icon selects its row in the attachments panel (task
    -- 9.r10); the attachment is not opened.
    if let some i := Attach.iconAt s.attIcons pg p1 then
      attSelect st i
      return
    if let some (_, l) := Links.linkAt (← linksOf st pg) p1 then activate st l.action
    return
  -- Add text mode: dragging selects nothing.
  if s.ui.editor == .text then return
  match ← pageIndex st pg with
  | .ok ix =>
    if let some (a, b) := Select.dragRange ix.cells p0 p1 then
      App.modifyRef st ({ · with sel := some (pg, a, b) })
      drawOverlay st
      if final then
        selStatus st
        -- With the Highlight tool on, the mouse-up highlights at once (PDF.js, task 9.8).
        if (← App.getRef st).ui.highlightOnRelease true then highlight st none
  | .error e => setStatus s!"page {pg + 1}: no text: {e}"

/-- Double click at `(wx, wy)`: selects the word of the nearest glyph (`Select.wordAt`). -/
def selectWord (st : IO.Ref State) (wx wy : Int) : App Unit := do
  App.modifyRef st ({ · with pressPt := none, moveFrom := none, keepNote := false })
  let s ← App.getRef st
  -- The second click of a double click on the bubble is not a word selection (task 9.8).
  if let some (cx, cy) ← canvasPos wx wy then
    if (s.bubble.any fun (_, r) => r.contains cx cy) || (s.pickerAt.any (·.contains cx cy)) then
      return
  -- Task 9.9: in Draw mode the second press draws; an open text box keeps the double click;
  -- a double click on a text box edits it.
  if s.ui.editor == .draw then
    if let some (pg, p) ← pagePointAt st wx wy then inkBegin st pg p
    return
  if s.ftEdit.isSome then return
  if let some (pg, p) ← pagePointAt st wx wy then
    if let some m := editorAt s pg p then
      if let .freeText t pos sz c := m.kind then
        App.modifyRef st ({ · with markSel := some m.id })
        ftOpenAt st (some m.id) pg pos t sz c
      return
    -- Task 16.4: a double click on a note icon edits the note (its first click opened it;
    -- this press is no click-away for it).
    if let some m := noteIconAt s pg p then
      App.modifyRef st ({ · with markSel := some m.id })
      if (← noteModeNow st).id? != some m.id then openNote st m.id
      App.modifyRef st ({ · with keepNote := true })
      noteStep st .doubleClick
      return
  let some (pg, p) ← pagePointAt st wx wy | return
  match ← pageIndex st pg with
  | .ok ix =>
    if let some i := Select.nearest ix.cells p then
      let (a, b) := Select.wordAt ix.cells i
      App.modifyRef st ({ · with sel := some (pg, a, b) })
      drawOverlay st
      selStatus st
      if (← App.getRef st).ui.highlightOnRelease true then highlight st none
  | .error e => setStatus s!"page {pg + 1}: no text: {e}"

/-- Selects all the text of the current page (Ctrl+A). -/
def selectAll (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  if s.doc.isNone then return
  match ← pageIndex st s.page with
  | .ok ix =>
    if ix.cells.size == 0 then setStatus s!"page {s.page + 1}: no text"
    else
      App.modifyRef st ({ · with sel := some (s.page, 0, ix.cells.size - 1) })
      drawOverlay st
      selStatus st
  | .error e => setStatus s!"page {s.page + 1}: no text: {e}"

/-- Copies the selected text to the clipboard (Ctrl+C); the text is one quoted Tcl word.
Invisible text (`Tr 3`/`Tr 7`) is copied and counted in the status (`copyStatus`, task 12.5);
text outside the CropBox or clipped away is never in the selection. -/
def copySel (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  match s.sel with
  | some (p, a, b) =>
    if let .ok ix ← pageIndex st p then
      let t := Select.rangeText ix.cells a b
      discard <| run ["clipboard", "clear"]
      setVar "::safepdf::clip" t
      discard <| script "clipboard append -- $::safepdf::clip"
      setStatus (Select.copyStatus t.length (ix.hiddenChars a b))
  | none => setStatus (← keyText "nothing selected (drag over text, double-click a word, or Ctrl+A)")

/-- Scrolls the current search hit into view (centred on an axis where it is not visible). -/
def scrollToHit (st : IO.Ref State) : App Unit := do
  let s ← App.getRef st
  let some (p, k) := s.hit | return
  let some sl := slotOf s p | return
  let .ok ix ← pageIndex st p | return
  let some (a, b) := (ix.hits s.query)[k]? | return
  let some u := (Select.rangeBoxes ix.cells a b).foldl (fun acc b =>
    some (match acc with | some u => Select.Box.union u b | none => b)) none | return
  let (x0, y0, x1, y1) := sl.rect u
  let (some vx, some vy) := (View.parseDecimal (← run [".c", "canvasx", "0"]),
    View.parseDecimal (← run [".c", "canvasy", "0"])) | return
  let cw : Rat := s.canvasW
  let ch : Rat := s.canvasH
  if x0 < vx || vx + cw < x1 then
    discard <| run [".c", "xview", "moveto", fmtFrac (((x0 + x1) / 2 - cw / 2) / (s.regionW : Rat))]
  if y0 < vy || vy + ch < y1 then
    discard <| run [".c", "yview", "moveto", fmtFrac (((y0 + y1) / 2 - ch / 2) / (s.regionH : Rat))]
  viewChanged st

/-- Whether page `p`'s text index is cached (searching it costs no work). -/
def textCached (s : State) (p : Nat) : Bool :=
  match s.texts[p]? with
  | some (some _) => true
  | _ => false

/-- How a search ended: a hit (page, index on the page, hits on the page, wrapped around), no
hit, or (task 12.3) stopped after indexing this many pages because its shared work allowance
(`Budget.Allowance`) was used up. -/
inductive SearchEnd where
  /-- A hit. -/
  | hit (p k c : Nat) (wrapped : Bool)
  /-- No hit in the document. -/
  | none
  /-- The work allowance ran out after indexing `pages` pages. -/
  | stopped (pages : Nat)

/-- The next (`forward`) or previous search hit after the current one. Searches the current
page, then the following (preceding) pages, wrapping around to the current page. Task 12.3:
the whole search shares **one work allowance** (`Budget.Allowance`: pages to index and wall
time); a page whose index is cached costs nothing, every other page spends one page of it, and
when it is used up the search stops (`SearchEnd.stopped`; the next Find goes on from where the
indexed pages end, since they are cached now). -/
def nextHit (st : IO.Ref State) (forward : Bool) : App SearchEnd := do
  let s ← App.getRef st
  let n := s.pageCount
  let q := s.query
  let cur := match s.hit with
    | some (p, k) => if p == s.page then some k else none
    | none => none
  let mut allow := Budget.Allowance.start Budget.ceilings (← App.monoMsNow)
  let mut spent := 0
  if !textCached s s.page then
    match allow.spend (← App.monoMsNow) with
    | some a => allow := a; spent := spent + 1
    | none => return .stopped spent
  if let .ok ix ← pageIndex st s.page then
    let c := (ix.hits q).size
    if let some k := Select.hitOnCurrent c cur forward then return .hit s.page k c false
  for p in Select.searchPages n s.page forward do
    if !textCached (← App.getRef st) p then
      match allow.spend (← App.monoMsNow) with
      | some a => allow := a; spent := spent + 1
      | none =>
        App.modifyRef st fun s => { s with searchStops := s.searchStops + 1 }
        return .stopped spent
    if let .ok ix ← pageIndex st p then
      let c := (ix.hits q).size
      if c > 0 then
        return .hit p (Select.firstHitOn forward c) c (Select.wrappedTo forward s.page p)
  return .none

/-- Shows a search's result `msg` in the status line and keeps it as `State.findNote` with the
current page's render key (task 13.68), so that a later redraw of that page keeps it
(`showStatus`, `findStatusText`). -/
def setFindStatus (st : IO.Ref State) (msg : String) : App Unit := do
  let s ← App.getRef st
  App.modifyRef st ({ · with findNote := (slotOf s s.page).map fun sl => (keyOf s sl, msg) })
  setStatus msg

/-- Handles `find next|prev QUERY` and `find close`. -/
def find (st : IO.Ref State) (args : List String) : App Unit := do
  match args with
  | ["close"] =>
    App.modifyRef st ({ · with query := #[], hit := none, findNote := none })
    drawOverlay st
  | [dir, query] =>
    let s ← App.getRef st
    if s.doc.isNone then return
    let q := Select.normQuery query
    let qs := String.ofList q.toList
    if q.isEmpty then
      App.modifyRef st ({ · with query := #[], hit := none, findNote := none })
      drawOverlay st
      setStatus "search: empty query"
      return
    if q != s.query then App.modifyRef st ({ · with query := q, hit := none })
    App.modifyRef st ({ · with findNote := none })
    match ← nextHit st (dir != "prev") with
    | .none =>
      App.modifyRef st ({ · with hit := none })
      drawOverlay st
      setFindStatus st s!"\"{qs}\": not found"
    | .stopped n =>
      drawOverlay st
      setFindStatus st s!"\"{qs}\": not found in the {n} pages searched so far (this search's work \
        allowance is used up); search again to go on"
    | .hit p k c wrapped =>
      App.modifyRef st ({ · with hit := some (p, k) })
      if p != s.page then goTo st p
      drawOverlay st
      scrollToHit st
      setFindStatus st s!"\"{qs}\": hit {k + 1}/{c} on page {p + 1}{if wrapped then " (wrapped)" else ""}"
  | _ => setStatus s!"internal: bad find {args}"

/-! ## Test hooks (task 17.4a) -/

/-- The seam between the viewer and its test executable (task 17.4a, ledger Decisions 17.1
§8). The shipped `viewer` runs with the empty record `{}`: no smoke driver, no Tk `send`, no
test-only environment variable. `viewer-test` (`SafePdf.Shell.App.Smoke.Main`) fills it from
its environment, with the smoke steps of `SafePdf.Shell.App.Smoke`; it keeps Tk's `send` (the
corpus driver's drive mode) through `Shim.setTestOptions` before the viewer starts (task 17.6:
the shim deletes `send` at Tk start-up otherwise). -/
structure Hooks where
  /-- Smoke run: the output directory and the mode (`State.smokeDir`, `State.smokeMode`). The
  run answers its own dialogs (`::safepdf::autoConfirm`), never asks for a file and schedules
  the first `smoke` event 300 ms after start. -/
  smoke : Option (String × String) := none
  /-- Use the aqua key mapping whatever the windowing system (smoke runs on X11). -/
  forceAqua : Bool := false
  /-- Deadline of a worker request (ms) instead of `workerDeadlineMs`. -/
  workerDeadlineMs : Option Nat := none
  /-- The state reference to use (task 17.4b: `viewer-test` makes it, so its smoke steps,
which run in the test executable's backend around the `smoke` event, can read the state); the
shipped viewer makes its own (`Op.newRef`). -/
  state : Option (IO.Ref State) := none
  /-- Lines appended to the usage text (the test executable's variables). -/
  usage : String := ""
  /-- **The in-process document operations** (tasks 13.14a, 13.16, ledger Decision 13.12): only
  the development build `viewer-dev` (`apps/SafePdfViewerDev.lean`) passes them
  (`Fallback.InProcess.ops`); with them `SAFEPDF_VIEWER_WORKER=0` or a missing worker executable
  makes the viewer work in this process (`startWorker`, `State.inproc`). The shipped `viewer`
  passes none, so its program does not reach the parser, interpreter, renderer or writer (the
  reach guard, `scripts/envscan.lean --reach`). -/
  fallback : Option Fallback.Ops := none

/-! ## The files-touched panel (task 17.8) -/

/-- **Help → Files touched…**: reads the capability monitor's file log (`Op.filesTouched`,
passive: it touches no file and leaves the log as it was, `Effect.filesTouched_log_unchanged`)
and shows it in the `.files` window (`Menu.filesPanelScript`): the rows `Menu.panelRows log`,
the trace's file projection (`Menu.panel_eq_fsOps`), and the summary `Menu.panelSummary log`.
Rows and summary are data in Tcl variables (`setVar`: a path equal to a word the monitor
refuses cannot make it refuse the panel). Each time it is opened it shows the log as it is
then. -/
def showFilesTouched : App Unit := do
  let log ← App.perform .filesTouched
  setVar Menu.filesRowsVar (Tcl.Word.renderList ((Menu.panelRows log).map .lit))
  setVar Menu.filesSumVar (Menu.panelSummary log)
  discard <| script "::safepdf::filesPanel"

/-! ## Events -/

/-- Parses an optional `X Y` window position. -/
def posOf : List String → Option (Nat × Nat)
  | [x, y] => match x.toInt?, y.toInt? with
    | some x, some y => some (x.toNat, y.toNat)
    | _, _ => none
  | _ => none

/-- Parses a window position `X Y` (integers, possibly negative while dragging outside). -/
def intPos (x y : String) : Option (Int × Int) :=
  match x.toInt?, y.toInt? with
  | some x, some y => some (x, y)
  | _, _ => none

/-- Handles one `::safepdf::emit` call. The `smoke` event of a smoke run does nothing here:
`viewer-test`'s backend runs the smoke step before it (task 17.4b). -/
def handle (hooks : Hooks) (st : IO.Ref State) (args : Array String) : App Unit := do
  let s ← App.getRef st
  match args.toList with
  | ["next"] => goTo st (View.nextPage s.spread s.pageCount s.page)
  | ["prev"] => goTo st (View.prevPage s.spread s.page)
  | ["prevEnd"] => goTo st (View.prevPage s.spread s.page) .bottom
  | ["viewChanged"] => viewChanged st
  | ["renderMore"] => renderMore st
  | ["poll"] => poll st
  | ["viewMode", what, key] => setViewMode st what key
  | ["first"] => goTo st 0
  | ["last"] => goTo st (s.pageCount - 1)
  | ["openFile"] => openDialog st
  | ["smoke"] => pure ()
  | ["prefetch"] => prefetch st
  | ["zoom", "choose", key] => zoomChoose st key
  | "zoom" :: what :: pos => zoom st what (posOf pos)
  | ["rotate", "cw"] => rotate st true
  | ["rotate", "ccw"] => rotate st false
  | ["press", x, y] => if let some (x, y) := intPos x y then press st x y
  | ["drag", x, y] => if let some (x, y) := intPos x y then dragTo st x y false
  | ["release", x, y] => if let some (x, y) := intPos x y then dragTo st x y true
  | ["word", x, y] => if let some (x, y) := intPos x y then selectWord st x y
  | ["selectall"] => selectAll st
  | ["copy"] => copySel st
  | "find" :: rest => find st rest
  | ["hover", x, y] => hover st (intPos x y)
  | ["back"] => histMove st true
  | ["forward"] => histMove st false
  | ["outlineToggle"] =>
    if s.doc.isSome then showSidebar st (Sidebar.afterToggle s.outlineShown s.panel (contentOf s))
    else showOutline st false
  | ["panel", k] => panelClick st k
  | ["attSave", k] => if let some i := k.toNat? then saveAttachment st i
  | ["openPoll"] => checkOpen st
  | ["attProbe", k] => if let some i := k.toNat? then attProbe st i
  | ["attSelect", k] =>
    if let some i := k.toNat? then if let some t := attText s i then setStatus t
  | ["thView"] => thumbView st
  | ["thClick", y] => thumbClick st y
  | ["thKey", k] => thumbKey st k
  | ["thBlur"] =>
    App.modifyRef st ({ · with thSel := none })
    discard <| run [".ol.th", "delete", "thfocus"]
  | ["olToggle", k] => olToggle st k
  | ["layer", k] => layerClick st k
  | ["lyToggle", k] => lyToggle st k
  | ["pageEntry", txt] => pageEntry st txt
  | ["pageRevert"] => if s.doc.isSome && s.pageCount > 0 then showPageField s
  | ["tool", name] => tool st name
  | ["highlight"] => highlight st none
  | ["highlight", c] => highlight st (some c)
  | ["note"] => addNote st none
  | ["note", x, y] => addNote st (intPos x y)
  | "noteEv" :: ws => noteEvent st ws
  | ["markDelete"] => markDelete st
  | ["backspace"] =>
    if s.doc.isSome && s.markSel.isSome then markDelete st
    else discard <| run ["::safepdf::step", "y", "-1", "pages"]
  | ["undo"] => undoRedo st true
  | ["redo"] => undoRedo st false
  | ["hlTool"] => hlToolToggle st
  | ["showAll"] => toggleShowAll st
  | ["escape"] => escape st
  | ["clickAway", w] => clickAway st w
  | ["opening", name] => opening st name
  | ["popClick", x, y] => popClick st x y
  | ["edClick", x, y] => edClick st x y
  | ["edDrag", x, y] => edDrag st x y
  | ["ftCommit"] => discard <| commitFt st
  | ["popDrag", x, y] => popDrag st x y
  | ["popup", x, y, rx, ry] => popup st x y rx ry
  | ["wheel", axis, kind, d] => wheel st axis kind d
  | ["close"] =>
    discard <| commitFt st
    if ← confirmDiscard st "closing" then closeFile st
  | ["save"] => discard <| commitFt st; discard <| save st
  | ["saveAs"] => discard <| commitFt st; discard <| saveAs st
  | ["importXfdf"] => importXfdf st
  | ["filesTouched"] => showFilesTouched
  | ["exportXfdf"] => exportXfdf st
  | ["quit"] =>
    discard <| commitFt st
    if ← confirmDiscard st "quitting" then discard <| run ["after", "0", "destroy ."]
  | ["outline", id] => outlineClick st id
  | ["goto", txt] => gotoText st txt
  | ["resize", w, h] =>
    match w.toNat?, h.toNat? with
    | some w, some h =>
      if w ≥ 2 && h ≥ 2 && (w, h) != (s.canvasW, s.canvasH) then
        App.modifyRef st ({ · with canvasW := w, canvasH := h })
        refresh st
        if (← App.getRef st).ui.popover then syncTool st
    | _, _ => pure ()
  | _ => setStatus s!"internal: unknown event {args}"

/-- Runs `act`, showing an exception in the status line instead of letting it escape into
Tk (stderr when even the status line fails). -/
def guarded (act : App Unit) : App Unit :=
  App.tryCatch act fun e =>
    App.tryCatch (setStatus s!"error: {e}") fun _ => App.eprintln s!"viewer: {e}"

/-- The events handled while the window waits for a worker (task 13.14b, `State.busy`): view
events only — renders arriving, scrolling, zooming, resizing, pointer motion — never a command
that opens, saves, closes or edits. -/
def busyAllowed : List String :=
  ["poll", "renderMore", "prefetch", "viewChanged", "resize", "hover", "wheel", "thView",
   "openPoll", "next", "prev", "prevEnd", "first", "last", "zoom", "rotate"]

/-- `handle`, with every exception shown in the status line instead of escaping into Tk;
then the menubar and toolbar enabled states are brought up to date (`syncMenus`). Task 13.14b:
while the window waits for a worker (`State.busy`, `awaitUi`) only `busyAllowed` events are
handled; a smoke step is put off, any other event dropped with a status note. -/
def safeHandle (hooks : Hooks) (st : IO.Ref State) (args : Array String) : App Unit := do
  if let some what := (← App.getRef st).busy then
    match args.toList with
    | ["smoke"] =>
      guarded (discard <| run ["after", "100", "::safepdf::emit smoke"])
      return
    | k :: _ =>
      if !busyAllowed.contains k then
        guarded (setStatus s!"{what}...: wait until it has finished")
        return
    | [] => return
  guarded (handle hooks st args)
  guarded (syncMenus st)

/-- The worker's font search, from this process's environment (task 12.2d): the worker reads
no environment, so `SAFEPDF_SUBST_FONTS=0`, `$HOME` (for `~/Library/Fonts`) and
`$SAFEPDF_FONT_DIR` become its flags `--no-subst`, `--home=`, `--font-dir=` — the search
`Fonts.substFontsApp` makes here, so both render with the same substitute fonts. -/
def workerStart : App Worker.Protocol.StartConfig := do
  let noSubst := (← App.getEnv .substFonts) == some "0"
  let home := (← App.getEnv .home).filter (!·.isEmpty)
  let fontDirs := Fonts.splitDirs (← App.getEnv .fontDir)
  return { limits, noSubst, home, fontDirs,
           memLimitMiB := Budget.ceilings.workerMemMiB, cpuLimitS := Budget.ceilings.workerCpuS }

/-- **Starts the document worker session** (task 12.2c; `Worker.ClientApp`), or says why there
is none. Task 13.14a (ledger Decision 13.12, `Fallback`): a release build always uses the worker
— `SAFEPDF_VIEWER_WORKER=0` is ignored there (said on the status line) and a missing worker
executable (`Op.workerFound`) means no session, so every open is refused with that reason (as
the macOS app does). Only with the in-process operations in the hooks (`Hooks.fallback`: the
development build `viewer-dev`) do `SAFEPDF_VIEWER_WORKER=0` and a missing executable give the
in-process fallback, and the status line always says so. Returns the session, the status note
and the in-process operations to use. `Hooks.workerDeadlineMs` overrides `workerDeadlineMs`
(only `viewer-test` sets it); the test executable's backend may also point the interpreter at
another worker executable (`SAFEPDF_VIEWER_WORKER_EXE`, to test a missing one) and stop overdue
workers with diagnostics (task 13.c7, `Op.workerStopOverdue`). -/
def startWorker (hooks : Hooks) :
    App (Option Worker.ClientApp.Session × String × Option Fallback.Ops) := do
  let fallback := hooks.fallback
  let off := (← App.getEnv .viewerWorker) == some "0"
  if off && fallback.isSome then
    return (none, "development build: pages render in this process (SAFEPDF_VIEWER_WORKER=0)", fallback)
  let (exe, found) ← App.perform .workerFound
  if !found then
    if fallback.isSome then
      return (none, s!"development build: no document worker at {exe}, pages render in this process", fallback)
    return (none, s!"no document worker at {exe} (this viewer opens documents only through it)", none)
  let deadlineMs := hooks.workerDeadlineMs.getD workerDeadlineMs
  let ses ← Worker.ClientApp.Session.start { limits, deadlineMs, start := ← workerStart }
  let note := if off then
      "SAFEPDF_VIEWER_WORKER=0 ignored: only a development build renders in this process"
    else ""
  return (some ses, note, none)

/-- Parses a window size `WxH` (`SAFEPDF_VIEWER_GEOMETRY`), each side 200–10000 pixels. -/
def parseGeometry (g : String) : Option (Nat × Nat) :=
  match g.splitOn "x" with
  | [w, h] => do
    let w ← w.toNat?
    let h ← h.toNat?
    if 200 ≤ w ∧ w ≤ 10000 ∧ 200 ≤ h ∧ h ≤ 10000 then some (w, h) else none
  | _ => none

#guard parseGeometry "1900x940" == some (1900, 940)
#guard parseGeometry "1900x" == none && parseGeometry "10x10" == none &&
  parseGeometry "1x2x3" == none

/-! ## The constant scripts pass the monitor's Tcl check (task 17.6) -/

/-- The command that asks for a file once the window is up, when none was opened (the
`openFile` event: an event named `open` would be the forbidden Tcl word). -/
def startupOpenCmd : List String := ["after", "idle", "::safepdf::emit openFile"]

-- `tclStream_safe` on the viewer side (Plan.md §6 "Phase 17 — Capability theorems"): every
-- constant script and every constant command the viewer issues passes the reference monitor's
-- check (`Menu.scriptPasses`/`Menu.wordsPass`, i.e. `Effect.Policy.check`): no `socket`,
-- `open`, `exec`, `file` or `send` as a Tcl word, no numeric escape. (The menubar, context menu,
-- key bindings and `Menu.platformScript` are checked in `Menu`.)
#guard Menu.scriptPasses resourceGuardScript && Menu.scriptPasses setupScript
#guard Menu.wordsPass startupOpenCmd && Menu.wordsPass ["after", "300", "::safepdf::emit smoke"] &&
  Menu.wordsPass ["after", "0", "destroy ."] && Menu.wordsPass ["after", "1", "::safepdf::emit renderMore"] &&
  Menu.wordsPass ["after", "idle", "::safepdf::emit thView"] &&
  Menu.wordsPass ["after", "100", "::safepdf::emit prefetch"] &&
  Menu.wordsPass ["after", toString pollMs, "::safepdf::emit poll"]
#guard ["tk windowingsystem", "tk scaling", "update", "winfo width .c", "winfo height .c"].all
  Menu.scriptPasses
-- The colour menus (`colorMenu`), the view and zoom menus and the overflow menu (`buildToolbar`).
#guard Marks.Color.all.all fun c => Menu.wordsPass [".menubar.edit.hl", "add", "radiobutton",
  "-label", c.label, "-image", swatch c, "-compound", "left", "-variable", Menu.colorVar,
  "-value", c.name, "-command", Menu.colorScript]
#guard Toolbar.ViewChoice.all.all fun c => Menu.wordsPass [".viewmenu", "add", "radiobutton",
  "-label", c.label, "-value", c.key, "-variable", "::safepdf::viewSel", "-command", viewMenuScript]
#guard Toolbar.ZoomChoice.presets.all fun c => Menu.wordsPass [".zoommenu", "add",
  "radiobutton", "-label", c.label, "-value", c.key, "-variable", "::safepdf::zoomSel",
  "-command", zoomMenuScript]
#guard [Menu.Platform.other, .aqua].all fun p => Toolbar.overflow.all fun
  | none => true
  | some c => Menu.wordsPass [Toolbar.morePath, "add", "command", "-label", c.label,
      "-accelerator", c.accelOn p, "-variable", (c.radio?.map (·.1)).getD "", "-value",
      (c.radio?.map (·.2)).getD "", "-command", c.script]
-- The toolbar and sidebar buttons (`::safepdf::iconButton`: path, icon, tooltip, script; the
-- script also checked as a script, since `::safepdf::btnInvoke` evaluates it), and the
-- bubble's buttons (`after idle` of a command's script).
#guard [Menu.Platform.other, .aqua].all fun p => Toolbar.layout.all fun (g, items) =>
  items.all fun
    | .button b => Menu.wordsPass ["::safepdf::iconButton", b.path, b.icon, p.keyText b.tip,
        b.script] && Menu.scriptPasses b.script &&
        Menu.wordsPass ["::safepdf::barPack", b.path, g, "-padx", "2", "-pady", "4"]
    | .sep w => Menu.wordsPass ["::safepdf::vsep", w]
    | _ => true
#guard Sidebar.panels.all fun i => Menu.wordsPass ["::safepdf::iconButton", i.button, i.icon,
  i.tip, s!"::safepdf::emit panel {i.key}", "body"] &&
  Menu.scriptPasses s!"::safepdf::emit panel {i.key}"
#guard [Bubble.Btn.highlight, .color, .comment, .delete].all fun b =>
  (b.cmd?.all fun c => Menu.wordsPass ["after", "idle", c.script]) &&
  Menu.wordsPass [".c", "bind", s!"b:{b.name}", "<Enter>", s!"::safepdf::bubTip b:{b.name} \{{b.tip}}"]

/-- Usage text. -/
def usage : String :=
  "usage: viewer [FILE.pdf]
Opens FILE (or asks for one) in a window.
Keys: Next/space, Prior/BackSpace scroll by a window (then next/previous page);
Down/Up/Right/Left scroll; Home/End first/last page; + - zoom in/out; 0 actual size;
f fit page; w fit width; r/R rotate right/left; Ctrl+wheel zoom; Ctrl+O open; Ctrl+W close;
View menu: Page/Vertical Scrolling, No/Odd/Even Spreads (continuous and facing pages);
Ctrl+Q quit (on macOS every Ctrl key is also Command). The menubar (File, Edit, View, Go) has every command.
Mouse drag selects text, double-click a word; Ctrl+A select page; Ctrl+C copy;
Ctrl+F find (Enter/F3 next, Shift+F3 previous, Escape close).
Add text: click to place a text box (Escape or a click elsewhere ends it, double-click
edits); Draw: drag to draw strokes; drag a text box or drawing to move it.
h or the Highlight button highlights the selection (the button without one: Highlight
tool and its pop-over); a selection shows a Highlight bubble, a selected highlight its
colour/comment/delete bubble; Escape dismisses them; right button: Highlight colours,
Add note...; click a mark to select it (a note opens its text), Delete or Backspace
removes it; Ctrl+Z undoes a mark edit, Ctrl+Shift+Z redoes it (Edit > Undo / Redo).
Ctrl+S saves the marks into FILE-annotated.pdf (an incremental update: the original bytes
stay unchanged at its start); Ctrl+Shift+S saves to a chosen file; marks saved in a file are
restored when it is opened; saved marks can be recoloured, deleted and edited (9.5g). Closing or quitting asks about unsaved marks.
File > Import annotations... / Export annotations... read and write XFDF (STEM.xfdf by default).
Files open as their /PageLayout, /PageMode, /OpenAction (destinations only; JavaScript and
other actions are never run) and viewer preferences say; Escape leaves full screen and shows
a toolbar, menubar or scroll bars the document hid.
F9 outline panel; click a link to follow it (external addresses are only shown and, if
confirmed, copied); Alt+Left/Alt+Right back/forward; Ctrl+G go to a page number or label.
SAFEPDF_VIEWER_GEOMETRY=WxH: initial window size (default 1200x960).
SAFEPDF_VIEWER_VIEW=single|continuous|facing|continuous-facing: view mode of files without
/PageLayout (facing: odd spreads; View menu: Page/Vertical Scrolling, No/Odd/Even Spreads)."

/-- Builds the window (the constant setup script, platform keys, icon, menus, toolbar) and
reads its first size and the start-up settings (`SAFEPDF_VIEWER_GEOMETRY`,
`SAFEPDF_VIEWER_VIEW`). -/
def buildWindow (st : IO.Ref State) (hooks : Hooks) (smoke : Bool) : App Unit := do
  discard <| script setupScript
  -- Task 17.8: the files-touched panel's procedure (Help → Files touched…).
  discard <| script Menu.filesPanelScript
  -- Task 9.r3: keys and labels for the platform (Command on macOS), then the icon. A
  -- smoke run can ask for the aqua mapping on X11 (`Hooks.forceAqua`).
  let ws ← script "tk windowingsystem"
  let plat := if hooks.forceAqua then .aqua else Menu.Platform.ofWindowingSystem ws
  App.setRef platformRef plat
  setIcon
  buildMenus
  buildToolbar
  discard <| script (Menu.platformScript plat)
  if let some g ← App.getEnv .viewerGeometry then
    if let some (w, h) := parseGeometry g then
      discard <| run ["wm", "geometry", ".", s!"{w}x{h}"]
  if smoke then discard <| run ["set", "::safepdf::autoConfirm", "1"]
  -- The initial view mode (task 9.3).
  if let some v ← App.getEnv .viewerView then
    if let some (sc, sp) := View.viewModeOf v then
      App.modifyRef st ({ · with scroll := sc, spread := sp, defaultView := (sc, sp) })
      discard <| run ["set", Menu.scrollVar, sc.key]
      discard <| run ["set", Menu.spreadVar, sp.key]
      discard <| run ["set", "::safepdf::continuous", if sc == .vertical then "1" else "0"]
  showViewChoice (← App.getRef st) false
  if (← script "tk windowingsystem") == "aqua" then App.modifyRef st ({ · with stipple := false })
  -- Screen scale (pixels per point), kept in [1/2, 8].
  if let some sc := View.parseDecimal (← script "tk scaling") then
    App.modifyRef st ({ · with scaling := max (1 / 2) (min 8 sc) })
  -- Lay the window out so that the first render uses the real canvas size.
  discard <| script "update"
  let w ← script "winfo width .c"
  let h ← script "winfo height .c"
  if let (some w, some h) := (w.toNat?, h.toNat?) then
    if w ≥ 2 && h ≥ 2 then App.modifyRef st ({ · with canvasW := w, canvasH := h })

/-- **The viewer as an `App` program** (task 17.4b; `apps/SafePdfViewer.lean` runs it with
`Run.run Run.Tk.backend {args}`). Startup: Tk (`Op.uiInit`), the substitute fonts (the
startup exception `Op.startupFonts`, `Fonts.substFontsApp`), the worker session, the state
reference and the event handler (`Op.uiSetHandler`, which ends the startup phase); then the
window, the file named in `args` (its command-line grant, `Op.cliGrant`), and the Tk event loop
(`Op.uiMainLoop`), whose callbacks are `safeHandle`. When nothing was opened the window asks
for a file (the open dialog, not in a smoke run). `hooks` are the test hooks (`Hooks`): empty in
the shipped `viewer`. Exit codes: 0 after the window closes; 2 usage error; 3 Tk failed to start
(no display, missing Tk). -/
def program (args : List String) (hooks : Hooks := {}) : App UInt32 := do
  let file ← match args with
    | [] => pure none
    | ["--help"] | ["-h"] => App.println (usage ++ hooks.usage); return 0
    | [f] => pure (some f)
    | _ => App.eprintln (usage ++ hooks.usage); return 2
  -- Task 8.7/17.6: `uiInit` also deletes `send`, `exec` and `socket` (the belt), before any
  -- event loop runs (Tk handles incoming sends only there).
  let tk ← App.tryCatch (do App.perform .uiInit; pure none) fun e => pure (some e)
  if let some e := tk then
    App.eprintln s!"viewer: cannot start Tk: {e}"
    return 3
  let smokeDir := hooks.smoke.map (·.1)
  let smokeMode := (hooks.smoke.map (·.2)).getD ""
  let subst ← Fonts.substFontsApp limits
  -- Task 8.8: an event waits at most 100 ms for the renders of the pages it shows; in smoke
  -- mode until they are done (the steps look at the pages at once), except in the `async` test.
  let syncWaitMs := if smokeDir.isNone || smokeMode == "async" then
    some (if smokeMode == "async" then 0 else 100) else none
  let (worker, workerNote, inproc) ← startWorker hooks
  -- Task 13.14a: an open waits for the worker's facts at most 100 ms (smoke mode: until done).
  let openWaitMs := if smokeDir.isNone then some 100 else none
  let init : State := { smokeDir, smokeMode, subst, syncWaitMs, worker, workerNote, inproc,
                        openWaitMs }
  let st ← match hooks.state with
    | some r => do App.setRef r init; pure r
    | none => App.mkRef init
  App.perform (.uiSetHandler (safeHandle hooks st))
  let built ← App.tryCatch (do buildWindow st hooks smokeDir.isSome; pure none)
    fun e => pure (some e)
  if let some e := built then
    App.eprintln s!"viewer: cannot build the window: {e}"
    return 3
  if let some f := file then
    guarded do openFile st (← App.perform (.cliGrant f false))
  if (← App.getRef st).path.isNone then
    setStatus (← keyText "No file. Press Ctrl+O or Open... to choose a PDF.")
    if smokeDir.isNone then discard <| run startupOpenCmd
  guarded (syncMenus st)
  if smokeDir.isSome then discard <| run ["after", "300", "::safepdf::emit smoke"]
  App.perform .uiMainLoop
  -- Task 12.2c: the worker is killed with the window (waited for at most 2 s); task 13.14b:
  -- the preview session's too.
  if let some w := (← App.getRef st).worker then w.shutdown
  if let some w := (← App.getRef st).previewWorker then w.shutdown
  return 0

/-- Runs the viewer (`program`, with the test hooks `hooks`, empty in the shipped `viewer`):
opens the file named in `args`, else asks for one. Exits the process as soon as the window is
closed (task 8.8: `Op.exit`): a page render still running on a worker thread cannot be
interrupted, and the Lean runtime would wait for it. -/
def main (args : List String) (hooks : Hooks := {}) : App UInt32 := do
  let code ← program args hooks
  App.exit (if code > 255 then 1 else code.toUInt8)

end SafePdf.Shell.App.Viewer
