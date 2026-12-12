import SafePdf.Shell.Worker.Serve
import SafePdf.Core.Raster.Glyph
import SafePdf.Core.Raster.Region
import SafePdf.Core.Doc.Attachments

/-!
# The viewer's in-process fallback: the switch and the in-process operations (tasks 13.14a, 13.16)

Plan.md §6 Phase 13 (Hardening II), ledger Decision 13.12 ("Document work leaves the GUI
processes"): the confined document worker (`SafePdf.Shell.Worker`) does all document work;
**release builds have no in-process fallback** — a missing worker executable or a worker that
cannot confine itself makes the Tk viewer refuse the open with a message, as the macOS app does.
The decision is pending the human's confirmation, so the policy is this one module:

* `Ops` — every piece of document work the Tk viewer can do in its own process (open, outline,
  render, a tile's region (task 16.12), page text, links, an attachment's bytes, the saved-mark preview, a Save's build). The
  viewer calls them only through a record handed to it at start-up, never by name.
* `InProcess.ops` — **the only record of them** (the parser, interpreter, renderer and writer
  calls behind the fallback). It is referenced by `install` alone.
* The record goes to the viewer in its hooks (`Viewer.Hooks.fallback`), passed only by the root
  of the development/test executable `viewer-dev` (`apps/SafePdfViewerDev.lean`, `lake build
  viewer-dev`). **The switch is at compile time**: the release executable `viewer`
  (`apps/SafePdfViewer.lean`) passes empty hooks, so the release program does not contain a
  reference to `InProcess` at all, and no environment variable or argument can switch it to
  in-process work. 13.16's reach guard (`scripts/envscan.lean --reach`) checks exactly that:
  from the release `main`, nothing under `Fallback.InProcess` (nor any parser, interpreter,
  renderer or writer entry point) is reachable. Giving release builds the fallback back would
  be: the record in `apps/SafePdfViewer.lean` too, and the guard's target and the Decision
  updated. With it the viewer works in-process when the worker is off
  (`SAFEPDF_VIEWER_WORKER=0`, honoured only then) or missing; the status line always says so
  (`Viewer.startWorker`).

Since the Phase 17 merge (2026-12-11) every operation is a pure function: the viewer, an
`Effect.App` program, supplies the date, the IV seed (`Op.randomBytes`) and the evaluation
(`App.lazy`) itself. (Before, a global `IO.Ref` set by `install` held the record.)
-/

namespace SafePdf.Shell.App.Fallback

open SafePdf

/-- **The in-process document operations** of the Tk viewer's fallback (task 13.16): what the
development build does in its own process when there is no document worker. Every field works
on this process's parse (`Viewer.State.parsed`, made by `openDoc`). -/
structure Ops where
  /-- The open of `bytes` under the limits (the lenient path allowed, as the worker's `openDoc`
  from the viewer): the parsed document and its facts (the worker's own `Serve.factsOf`), or the
  error text. -/
  openDoc : Limits → ByteArray → Except String (Core.Doc.Doc × Worker.Protocol.DocFacts)
  /-- The outline entries (`Links.outlineEntries`). -/
  outline : Limits → Core.Doc.Doc → Array Links.Entry
  /-- Renders page `p` at a zoom and user rotation with a fresh budget, the substitute fonts and
  a layers state (`Raster.Glyph.renderDocPagePartial`, the worker's call). -/
  render : Limits → Core.Doc.Doc → Nat → Rat → Core.Doc.Rotation → Core.Raster.Subst.SubstFonts →
    Option Core.Doc.OptionalContent.State → Except Error Core.Raster.Glyph.PageRender
  /-- Renders the window `(x, y, w, h)` (page-image pixels) of page `p` (task 16.12, a tile of
  a deep-zoomed page; `Raster.Region.renderDocPageRegion`, as the worker's `renderRegion` on a
  fresh preparation), with a fresh budget, the substitute fonts and a layers state. -/
  renderRegion : Limits → Core.Doc.Doc → Nat → Rat → Core.Doc.Rotation →
    Core.Raster.Subst.SubstFonts → Option Core.Doc.OptionalContent.State → Nat × Nat × Nat × Nat →
    Except Error Core.Raster.Clip.Image
  /-- The text index of page `p` under a layers state (`Annot.extractDocPageAnnots`). -/
  pageText : Limits → Core.Doc.Doc → Nat → Option Core.Doc.OptionalContent.State →
    Except String Select.PageIndex
  /-- The links of page `p` (`Links.pageLinks`). -/
  links : Limits → Core.Doc.Doc → Nat → Array Links.Link
  /-- The decoded bytes of an attachment (`Core.Doc.Attachments.decode`). -/
  attachment : Limits → Core.Doc.Doc → Core.Doc.Attachments.Attachment → Except String ByteArray
  /-- The document with the store's saved-mark edits applied, dated (`Save.preview`). -/
  preview : Limits → Core.Doc.Doc → Marks.Store → String → Except String (Option Core.Doc.Doc)
  /-- A Save of the store dated `date` with the IV seed `seed` (`Save.build`, checked strictly):
  the bytes, the marks read back, the marks written or deleted, the protection notes. -/
  build : Limits → Core.Doc.Doc → Marks.Store → String → ByteArray →
    Except String (ByteArray × Nat × Nat × List String)

namespace InProcess

/-- The renderer call of the fallback (as the worker's `render`). -/
def render (limits : Limits) (doc : Core.Doc.Doc) (p : Nat) (zoom : Rat) (rot : Core.Doc.Rotation)
    (subst : Core.Raster.Subst.SubstFonts) (oc : Option Core.Doc.OptionalContent.State) :
    Except Error Core.Raster.Glyph.PageRender :=
  match doc.pages[p]? with
  | some page =>
    (Core.Raster.Glyph.renderDocPagePartial limits doc page zoom rot
      (Core.Filter.Budget.init limits) (subst := subst) (oc := oc)).1
  | none => .error (.malformed 0 "page index out of range")

/-- The region call of the fallback (task 16.12; the worker's `renderRegion` without its cache). -/
def renderRegion (limits : Limits) (doc : Core.Doc.Doc) (p : Nat) (zoom : Rat)
    (rot : Core.Doc.Rotation) (subst : Core.Raster.Subst.SubstFonts)
    (oc : Option Core.Doc.OptionalContent.State) (win : Nat × Nat × Nat × Nat) :
    Except Error Core.Raster.Clip.Image :=
  match doc.pages[p]? with
  | some page =>
    (Core.Raster.Region.renderDocPageRegion limits doc page zoom rot
      (Core.Filter.Budget.init limits) win.1 win.2.1 win.2.2.1 win.2.2.2 (subst := subst)
      (oc := oc)).1
  | none => .error (.malformed 0 "page index out of range")

/-- The text index of page `p` (as the worker's `pageIndex`). -/
def pageText (limits : Limits) (doc : Core.Doc.Doc) (p : Nat)
    (oc : Option Core.Doc.OptionalContent.State) : Except String Select.PageIndex :=
  match doc.pages[p]? with
  | none => .error "page index out of range"
  | some page =>
    match (Core.Annot.extractDocPageAnnots limits doc page (Core.Filter.Budget.init limits)
        (oc := oc)).1 with
    | .ok pt => .ok (Select.PageIndex.ofText pt)
    | .error e => .error (renderError e)

/-- The open of the fallback (as the worker's `openDoc`, then its `docFacts`). -/
def openDoc (limits : Limits) (bytes : ByteArray) :
    Except String (Core.Doc.Doc × Worker.Protocol.DocFacts) :=
  match Api.openBytes bytes { limits } with
  | .ok d => .ok (d.doc, Worker.Serve.factsOf limits d.doc)
  | .error e => .error e.message

/-- A Save of the store in this process (`Save.build`, dated `date`, IV seed `seed`). -/
def build (limits : Limits) (doc : Core.Doc.Doc) (store : Marks.Store) (date : String)
    (seed : ByteArray) : Except String (ByteArray × Nat × Nat × List String) :=
  match Save.build limits doc store date seed with
  | .error e => .error e
  | .ok (bytes, got, n) => .ok (bytes, got.length, n, Save.notesFor limits doc n)

/-- **The record of the in-process operations** — referenced only by `install`. -/
def ops : Ops where
  openDoc := openDoc
  outline := fun limits doc => (Links.outlineEntries doc limits).toArray
  render := render
  renderRegion := renderRegion
  pageText := pageText
  links := fun limits doc p => Links.pageLinks doc limits p
  attachment := fun limits doc a => (Core.Doc.Attachments.decode doc limits a).mapError renderError
  preview := Save.preview
  build := build

end InProcess

end SafePdf.Shell.App.Fallback
