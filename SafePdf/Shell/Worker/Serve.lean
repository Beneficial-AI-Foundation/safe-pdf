import SafePdf.Api
import SafePdf.Core.Raster.Region
import SafePdf.Shell.Worker.Wire
import SafePdf.Shell.Worker.TestHooks
import SafePdf.Core.Annot
import SafePdf.Shell.App.Select
import SafePdf.Shell.App.Links
import SafePdf.Shell.Views.Common
import SafePdf.Shell.App.Save
import SafePdf.Shell.Effect.AllOps

/-!
# The document worker: request handling and loop (task 12.2a)

Plan.md §6 Phase 12, "Restricted, stoppable document worker": a separate process that holds
the open document and does the work on untrusted bytes (parsing, rendering, text extraction),
so that the GUI can stop it (kill) at any time and, in task 12.2b, run it in a sandbox.

* **Input is bytes, never a path.** The worker opens no document file: the client sends the
  document in a `Request.openDoc` frame (`SafePdf.Api.openBytes`, strict mode available). The
  only files it reads are the substitute fonts in the fixed system font directories
  (`Worker.workerFaces`), read once at startup **before** the worker confines itself (task
  12.2b, `SafePdf.Shell.Worker.Sandbox`); the loop receives them as the initial `State` and
  does no file or environment access of its own.
* **No environment needed.** Nothing reads environment variables or the working directory;
  the client starts it with an empty environment and `/` as working directory.
* **Loop.** Read a frame from stdin (`Worker.readFrame`, cap `Protocol.requestCap`), decode it
  (`Protocol.decodeBody`), answer with one frame on stdout (`Protocol.frameResponse`, cap
  `Protocol.responseCap`). A payload that does not decode gets an `error .malformed` answer
  and the loop goes on (the frame boundary is intact). A header above the cap gets an
  `error .tooLong` answer and the worker exits with status 2 (the stream cannot be
  resynchronised without reading the oversized payload). End of input or `quit` ends it.
* **Partial pages** (task 13.4d). A render whose work allowance (`Limits.renderStepFactor`,
  `renderStepFloor`; the worker's limits are the startup configuration's) is spent is answered
  with `image … (complete := false)`: the pixels painted until the allowance ran out
  (`Glyph.renderDocPagePartial`, `PageRender.exceeded`), `4 · w · h` bytes as for any page. It
  is a successful answer, not an error; the client shows it with a message and does not ask
  again. A complete page has `complete := true`.
* **The same calls as the viewer.** Rendering is `Core.Raster.Glyph.renderDocPagePartial` with the
  substitute fonts (as `App.Viewer.renderPage` and the FFI's test-only `Shell.Ffi.V2.testRender`); text is
  `SafePdf.Api.pageText` (with or without annotation text); page info, outline and links are
  `SafePdf.Api.pageInfo`, `outline`, `pageLinks`. Limits are the startup configuration's
  (`Protocol.StartConfig`, flag `--limits=`; task 12.2d), `Limits.default` without the flag.
* **The viewer's text and links** (task 12.2d). `pageIndex` answers with exactly what the
  viewer's selection, copy and search index (`App.Select.PageIndex.ofText` of
  `Core.Annot.extractDocPageAnnots`: page and annotation text, glyphs outside the CropBox and
  clipped glyphs left out) holds, computed here with the same calls under the requested layers
  state; `viewLinks` answers with `App.Links.pageLinks`. Renders take a layers state too.
* **Document facts and attachments** (task 13.13a). `docFacts` answers with `factsOf`: the
  facts the shells read from their own parse at open today, computed here with the same calls
  (`Box.ofRect page.cropBox`, `/Rotate`, `App.Links.labels`, `Core.Doc.OpenSettings.read`, the
  layers read of `Viewer.loadLayers`, `Core.Doc.Attachments.list`, `App.Save.protection`,
  `App.Save.scan` and its marks), in one answer; it cannot fail, and an answer above
  `responseCap` is sent as a `responseTooLarge` error. `attachment i` answers with the decoded
  bytes of entry `i` (`attachmentOf`; at most `maxDecodedStreamBytes`, `attachmentOf_size`) or
  a `pageFailed` error with the shells' text. The wire forms convert back
  (`entryOfSaved_savedOf`, `toProtection_protectionOf`, and the protocol's
  `OpenFacts.toSettings_ofSettings`, `LayersFacts.toConfig_ofConfig`).
* **Save, strict check and preview** (task 13.13b). `saveBuild store date ivSeed` answers with
  `saveBuildOf`: `App.Save.buildPlan` — the same plan, protection refusal, writer (with the
  GUI's IV seed; an encrypted document with a seed shorter than `App.Save.seedSize` is refused,
  `seedOk`), C7 prefix check, strict reopen and read-back as `Save.build` — answered with the
  **update only** (`saveUpdate`, the bytes after the original ones) and the plan's written and
  deleted ids; `saveBuildOf_update` proves `Save.build` gives `bytes ++ update`
  (`append_extract_of_isPrefix`), `saveBuildOf_error` that a refusal carries `Save.build`'s
  message. `strictCheck bytes store written gone` answers with `strictCheckOf` =
  `App.Save.checkOutput` (the tail of `Save.build`: strict reopen, `verify` of the marks read
  back), `checked marks` or the refusal; it needs no open document, so the GUI sends it to a
  fresh worker with `bytes ++ update`. `preview store date` answers with `previewOf`:
  `App.Save.preview`'s document as an update (`previewOf_update`) or none (`previewOf_none`).
  Errors are `pageFailed` with the in-process message. The date comes from the GUI: the
  worker reads no clock.
* **One decode budget per request** (task 12.3b). `answer` makes the request's
  `Filter.Budget` once (`requestBudget`, the full `Limits.maxDecodedTotalBytes`) and threads it
  through everything the request decodes (`answerDocB`: the render, the text, the selection
  index); no request covers more than one page, so no page gets a budget of its own beside the
  request's. The budget is not carried **across** requests (a search's pages, a session):
  that would make a page's answer depend on the requests before it, so a worker's answer would
  no longer equal the in-process call (`Api.renderPage`, `Api.pageText`, which start from a
  fresh budget; the `worker` suite checks byte equality), and the protocol would have to carry
  the remainder. Work across requests is bounded by the viewer instead: a search's shared
  allowance (`App.Budget.Allowance`, pages), the work pool (memory) and the worker's fences
  (deadline, `RLIMIT_CPU`, memory ceiling).

* **Region requests and the prepared page** (task 16.11, issue #38). `renderRegion page zoom
  rot oc x y w h` answers the window `(x, y, w, h)` of the page image (`image`, `w × h`) with
  `Core.Raster.Region`: the page is prepared once (`prepareDocPage`: display list, fonts,
  glyph sources, images at their drawn extents, shadings, tilings, Type 3 — exactly what
  `.render` loads before it paints, with the same substitute fonts and layers state, so a
  window is the crop of the whole render), then the window is painted (`renderRegion`). The
  window is checked first, from the page box alone, so a refused window costs no preparation:
  more than `maxRegionPixels` pixels is `limitExceeded`, a window past the uncropped page
  image is `unsupported` (both `error .pageFailed`).
  **The cache.** The state keeps the **last prepared page** (`State.prepared`: one entry,
  key page, zoom, rotation and layers state), so the tiles of one view prepare once. A region
  request of another key drops it before anything else (and a successful preparation of the
  new key takes its place); `openDoc` drops it. Whole-page renders and the other requests
  leave it alone. `State.prepares` counts preparations (a test hook: two tiles of one page
  count one).
  **Budget.** A preparation draws on the decode budget of the request that makes it
  (`requestBudget`, as a render's); a cache hit decodes nothing, so charges nothing. Because
  each request's budget starts full, the cached page *is* what a fresh preparation would
  give: `answer_cache_transparent` proves that, under the cache invariant `CacheOk` (the
  entry equals the fresh preparation of its key on the open document, kept by every request:
  `answer_cacheOk`), every answer equals the answer with an empty cache, which for a region
  is `answerDocB` from `requestBudget` (`answer_region_fresh`) — the cache changes no reply,
  only the work.
  **Memory.** One entry, at most one `PreparedPage`: its decoded images are at most their
  drawn extents (and never above their own size), its other decodes drew on one request
  budget (`Limits.maxDecodedTotalBytes`), so it holds no more than one whole-page render of
  that page at that zoom holds while it runs; the worker's memory fence
  (`--mem-limit-mib`, `Budget.ceilings.workerMemMiB`) bounds the process as before, and the
  interleave scenario's 512 MiB worker target is measured with tiles in task 16.14.

Nothing but frames is written to stdout. The executable's `main` is in
`SafePdf.Shell.Worker.Main`, its startup in `SafePdf.Shell.Worker.Startup`; this module holds
the request handling and the loop, so tests can import it.

**Task 17.2 (Plan.md §6 "Phase 17 — Capability theorems").** The loop is an `App` program
(`serveStep`, `serveLoop`, `serve`) over `Op.readStdin`/`Op.writeStdout` (`Wire.stdinFrame`,
`Wire.stdoutWrite`), `Op.selfArmCpu`, the test hooks' `Op.sleep`/`Op.monoNanos`, and
`Op.exit`, run by the interpreter (`SafePdf.Shell.Run`). `worker_ops_stdio_only` proves that
every operation it can issue, for every input, has capability `stdio`, `clock` or
`lifecycle`. The loop has a fuel argument (2⁶⁴ requests in the shipped worker, `serveFuel`)
so that it is a finite-depth value the theorem unfolds; the theorem holds for every fuel.
-/

namespace SafePdf.Shell.Worker.Serve

open SafePdf SafePdf.Core
open SafePdf.Shell.Worker SafePdf.Shell.Effect
open SafePdf.Shell.Worker.Protocol (Request Response ErrorKind)

/-- The key of a prepared page (task 16.11): page index, zoom, user rotation (quarter turns,
as on the wire) and layers state, the fields of a `renderRegion` request that the preparation
depends on. -/
structure RegionKey where
  /-- Page index (0-based). -/
  page : Nat
  /-- Zoom (pixels per point). -/
  zoom : Rat
  /-- Extra clockwise rotation in quarter turns. -/
  rot : Nat
  /-- Layers state (`none`: the document's default). -/
  oc : Option Doc.OptionalContent.State
  deriving DecidableEq

/-- A prepared page kept by the worker (task 16.11): its key and the preparation. -/
structure Prepared where
  /-- What it was prepared for. -/
  key : RegionKey
  /-- `Core.Raster.Region.prepareDocPage` of the key on the open document. -/
  pp : Raster.Region.PreparedPage

/-- The worker's state: the open document, the substitute fonts (loaded at startup) and the
test hook's request names; since task 16.11 also the last prepared page and a count of
preparations (pure loop state). -/
structure State where
  /-- The open document. -/
  doc : Option Api.Document := none
  /-- Substitute fonts for non-embedded standard-14 faces. -/
  subst : Raster.Subst.SubstFonts := {}
  /-- Task 16.11: the last prepared page (at most one; see the module doc). -/
  prepared : Option Prepared := none
  /-- Task 16.11, test hook: preparations made by region requests so far. -/
  prepares : Nat := 0
  /-- The requests the test stall applies to (`--test-stall-on=NAMES`, tasks 13.14a/13.15;
  `TestHooks.stalls`; empty: `render` only). Set at startup, never changed. -/
  stallOn : List String := []

/-- The protocol's target of an API target. -/
def target : Api.Target → Protocol.Target
  | .none => .none
  | .page i f => .page i f
  | .danglingDest f => .danglingDest f
  | .unresolved n => .unresolved n
  | .uri u => .uri u
  | .action k => .action k

/-- The protocol's glyph of an API glyph. -/
def glyph (g : Api.Glyph) : Protocol.Glyph :=
  { text := g.text, origin := g.origin, box := g.box, fontSize := g.fontSize, dir := g.dir
    visible := g.visible, item := g.item, seq := g.seq }

/-- A failed per-page call. -/
def pageError (e : Api.Error) : Response := .error .pageFailed e.message

/-- The protocol's cell of a selection cell. -/
def cell (c : App.Select.Cell) : Protocol.Cell :=
  { text := c.text, sep := c.sep, box := c.box, line := c.line }

/-- The protocol's action of a viewer link action. -/
def action : App.Links.Action → Protocol.Action
  | .goto j => .goto j.page j.left j.top
  | .uri s => .uri s
  | .badPage => .badPage
  | .unresolved n => .unresolved n
  | .other k => .other k
  | .none => .none

/-- **The selection index of page `p`** as the viewer builds it in process (task 12.2d):
`Select.PageIndex.ofText` of `Annot.extractDocPageAnnots` with a fresh budget under `oc`. An
error is the viewer's text for it (`Shell.renderError`). -/
def pageIndexOf (limits : Limits) (doc : Doc.Doc) (page : Doc.Page)
    (oc : Option Doc.OptionalContent.State) : Except String App.Select.PageIndex :=
  match (Annot.extractDocPageAnnots limits doc page (Filter.Budget.init limits) (oc := oc)).1 with
  | .ok pt => .ok (App.Select.PageIndex.ofText pt)
  | .error e => .error (Shell.renderError e)

/-- **The request's decode budget** (task 12.3b): one per request, the full document budget. -/
def requestBudget (limits : Limits) : Filter.Budget := Filter.Budget.init limits

/-- `Api.pageTextCore` with the request's budget `b` instead of a fresh one (task 12.3b);
equal to it from `requestBudget` (`pageTextB_init`). -/
def pageTextB (d : Api.Document) (i : Nat) (o : Api.TextOptions) (b : Filter.Budget) :
    Except Api.Error Text.PageText := do
  let p ← d.page i
  let r := if o.withAnnots then (Annot.extractDocPageAnnots d.limits d.doc p b o.layout o.oc).1
    else (Text.extractDocPage d.limits d.doc p b o.layout o.oc).1
  match r with
  | .ok pt => .ok pt
  | .error e => .error (.pdf e)

/-- From the request's budget the worker's text is the API's. -/
theorem pageTextB_init (d : Api.Document) (i : Nat) (o : Api.TextOptions) :
    pageTextB d i o (requestBudget d.limits) = Api.pageTextCore d i o := rfl

/-- The selection index of page `page` with the request's budget `b` (`pageIndexOf`). -/
def pageIndexB (limits : Limits) (doc : Doc.Doc) (page : Doc.Page)
    (oc : Option Doc.OptionalContent.State) (b : Filter.Budget) :
    Except String App.Select.PageIndex :=
  match (Annot.extractDocPageAnnots limits doc page b (oc := oc)).1 with
  | .ok pt => .ok (App.Select.PageIndex.ofText pt)
  | .error e => .error (Shell.renderError e)

/-- From the request's budget the worker's index is the viewer's in-process one. -/
theorem pageIndexB_init (limits : Limits) (doc : Doc.Doc) (page : Doc.Page)
    (oc : Option Doc.OptionalContent.State) :
    pageIndexB limits doc page oc (requestBudget limits) = pageIndexOf limits doc page oc := rfl

/-! ## Region requests (task 16.11) -/

/-- `Core.Raster.Region.maxRegionPixels` is the protocol's bound. -/
theorem maxRegionPixels_eq : Protocol.maxRegionPixels = Raster.Region.maxRegionPixels := rfl

/-- **The window check** of a region request, from the page box alone (no preparation):
`renderRegion`'s own check on the page's uncropped pixel box (`Region.fullPageSize`) — too
many pixels, then a window past the page image. `none`: acceptable. -/
def regionCheck (p : Doc.Page) (zoom : Rat) (r : Doc.Rotation) (x y w h : Nat) : Option Error :=
  let full := Raster.Region.fullPageSize zoom (Raster.Geom.rotAdd p.rotate r)
    (Raster.Geom.Box.ofRect p.cropBox)
  if w * h ≤ Raster.Region.maxRegionPixels then
    if x + w ≤ full.1 && y + h ≤ full.2 then none
    else some (.unsupported "region outside the page")
  else some (.limitExceeded .imagePixels)

/-- The answer for a window of a prepared page: its pixels, `complete` unless the window spent
its render work allowance (task 13.4d, `Region.renderRegionR`). The preparation runs on the
document with an object-stream call window (`Doc.Doc.withWindow`, task 13.57), as `render`. -/
def regionResponse (pp : Raster.Region.PreparedPage) (x y w h : Nat) : Response :=
  match Raster.Region.renderRegionR pp x y w h with
  | .ok r => .image r.image.w r.image.h r.image.data !r.exceeded
  | .error e => pageError (.pdf e)

/-- **Answer a region request** for key `k` and window `(x, y, w, h)` on the open document `d`
with the request's decode budget `b` and the worker's prepared page `cache` (pure). Returns the
cache to keep, the response and the number of preparations made (0 or 1). A cache of another
key is dropped first; the window is checked before anything is prepared; a hit paints the
cached preparation (no decode: nothing charged to `b`); a miss prepares the page with `b`
(as `.render` does, same fonts and layers state) and keeps it when it succeeds. -/
def answerRegion (d : Api.Document) (subst : Raster.Subst.SubstFonts) (b : Filter.Budget)
    (cache : Option Prepared) (k : RegionKey) (x y w h : Nat) :
    Option Prepared × Response × Nat :=
  let cache := cache.filter (·.key == k)
  match rotationOfNat? k.rot with
  | none => (cache, .error .pageFailed s!"rotation must be 0–3 quarter turns (got {k.rot})", 0)
  | some r =>
    match d.page k.page with
    | .error e => (cache, pageError e, 0)
    | .ok p =>
      if k.zoom ≤ 0 then (cache, pageError (.badZoom k.zoom), 0)
      else
        match regionCheck p k.zoom r x y w h with
        | some e => (cache, pageError (.pdf e), 0)
        | none =>
          match cache with
          | some c => (cache, regionResponse c.pp x y w h, 0)
          | none =>
            match (Raster.Region.prepareDocPage d.limits d.doc.withWindow p k.zoom r b (subst := subst)
                (oc := k.oc)).1 with
            | .ok pp => (some ⟨k, pp⟩, regionResponse pp x y w h, 1)
            | .error e => (none, pageError (.pdf e), 1)

/-! ## Task 13.13a: document facts and attachments -/

/-- The wire form of one scanned annotation of ours (`App.Save.Entry`). -/
def savedOf (e : App.Save.Entry) : Protocol.SavedMark :=
  ⟨e.mark, e.ref, e.popup, e.comment, e.commentId, e.created, e.commentIcon⟩

/-- The scan entry of its wire form. -/
def entryOfSaved (s : Protocol.SavedMark) : App.Save.Entry :=
  { mark := s.mark, ref := s.ref, popup := s.popup, comment := s.comment,
    commentId := s.commentId, created := s.created, commentIcon := s.commentIcon }

/-- A scan entry comes back from its wire form. -/
theorem entryOfSaved_savedOf (e : App.Save.Entry) : entryOfSaved (savedOf e) = e := by
  cases e; rfl

/-- The wire form of a signature state. -/
def sigOf : App.Save.SigState → Protocol.SigFacts
  | .unsigned => .unsigned
  | .signed => .signed
  | .certified p => .certified p

/-- The wire form of the protection state Save checks (`App.Save.Protection`). -/
def protectionOf (p : App.Save.Protection) : Protocol.ProtectionFacts := ⟨p.methods, sigOf p.sig⟩

/-- The protection state of its wire form. -/
def toProtection (p : Protocol.ProtectionFacts) : App.Save.Protection :=
  { methods := p.methods
    sig := match p.sig with
      | .unsigned => .unsigned
      | .signed => .signed
      | .certified n => .certified n }

/-- The protection state comes back from its wire form. -/
theorem toProtection_protectionOf (p : App.Save.Protection) : toProtection (protectionOf p) = p := by
  obtain ⟨m, s⟩ := p
  cases s <;> rfl

/-- **The layers configuration as the shells read it** (`Viewer.loadLayers`, `Ffi.V2`): the
optional content of the catalog through the document's object source, with a fresh budget. -/
def layersOf (limits : Limits) (doc : Doc.Doc) : Option Doc.OptionalContent.Config :=
  (Doc.OptionalContent.read (Content.Run.resolve (Text.docSource limits doc)) limits
    (Filter.Budget.init limits) doc.catalog).1

/-! ### Task 13.59: the `/Annots` count of a page as the writer counts it -/

/-- **The `/Annots` count of page `i`** (task 13.59): the number of elements of the page's
annotation list as the writer's cap check (rule A16) counts its original list —
`Core.Write.Annots.editCount` of an edit of page `i` that adds and removes nothing (the whole
list, not only the first `Annot.maxAnnots`); 0 when the page or its list cannot be read (the
writer then refuses any edit of that page on its own). -/
def annotsCount (limits : Limits) (doc : Doc.Doc) (i : Nat) : Nat :=
  (Write.Annots.editCount limits doc { index := i }).getD 0

/-- **The writer's count of a page that only gains dictionaries** is the facts' count plus the
added dictionaries (rule A16): `editCount` of an edit adding `add` to page `i` and removing
nothing is the count of the empty edit plus `add.length`. -/
theorem editCount_add (limits : Limits) (doc : Doc.Doc) (i : Nat) (add : List Dict) :
    Write.Annots.editCount limits doc { index := i, add := add } =
      (Write.Annots.editCount limits doc { index := i }).map (· + add.length) := by
  unfold Write.Annots.editCount
  simp only [Write.Incremental.refObjs, List.map_nil, List.not_mem_nil, not_false_eq_true,
    decide_true, List.length_nil, Nat.add_zero]
  cases doc.pages[i]? with
  | none => rfl
  | some p =>
    simp only
    generalize doc.getObjectC limits p.num p.gen = r
    rcases r with e | b
    · rfl
    · cases b <;> try rfl
      rename_i o
      cases o <;> try rfl
      rename_i pd
      simp only
      generalize Write.Incremental.annotItemsC doc limits pd = q
      cases q <;> simp

/-- **The writer refuses exactly what the facts' arithmetic refuses** (task 13.59, rule A16): on
a page whose list the writer can read (`editCount` of the empty edit is `some n`, and then
`annotsCount` is `n`), an edit that adds the non-empty `add` and removes nothing is refused by
the writer's cap step (`capStep`) exactly when `Write.Annots.fitsCap n add.length` fails, with
the page index and `n + add.length` — the same function and arguments as the shells' add-time
check (`App.Marks.Store.overCap`) with the page's `/Annots` count from the facts. -/
theorem capStep_add (limits : Limits) (doc : Doc.Doc) (i n : Nat) (add : List Dict)
    (h : Write.Annots.editCount limits doc { index := i } = some n) (ha : add ≠ []) :
    annotsCount limits doc i = n ∧
      Write.Annots.capStep limits doc { index := i, add := add } =
        if Write.Annots.fitsCap n add.length then none else some (i, n + add.length) := by
  refine ⟨by simp [annotsCount, h], ?_⟩
  have he : add.isEmpty = false := by
    cases add with
    | nil => exact absurd rfl ha
    | cons _ _ => rfl
  unfold Write.Annots.capStep
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [editCount_add, h]
  simp only [Option.map_some, Write.Annots.fitsCap, decide_eq_true_eq]

/-- **The document facts** (task 13.13a) of `doc` under `limits`, with exactly the calls the
shells make in process today: per page `Box.ofRect page.cropBox`, `/Rotate` and
`App.Links.labels`, and (task 13.59) the page's `/Annots` count (`annotsCount`, through the
document with a fresh object-stream call window, `Doc.Doc.withWindow`, as `capProblem` fetches
the pages); `Core.Doc.OpenSettings.read`; `layersOf`; `Core.Doc.Attachments.list`;
`App.Save.protection`; `App.Save.scan` and its marks (`App.Save.marksOf`, i.e.
`Save.readMarks`). Each call makes its own budget, as in the shells; the request budget of
`answerDocB` is not used (no page is decoded). Total: there is no failing case; an answer above
`responseCap` becomes a `responseTooLarge` error in `frameResponse`. -/
def factsOf (limits : Limits) (doc : Doc.Doc) : Protocol.DocFacts :=
  let labels := App.Links.labels doc limits
  let es := App.Save.scan doc limits
  let dw := doc.withWindow
  { pages := doc.pages.toList.zipIdx.map fun (p, i) =>
      ⟨Raster.Geom.Box.ofRect p.cropBox, rotationToNat p.rotate, labels[i]?.getD "",
        annotsCount limits dw i⟩
    openSettings := .ofSettings (Doc.OpenSettings.read doc limits)
    layers := (layersOf limits doc).map .ofConfig
    attachments := Doc.Attachments.list doc limits
    protection := protectionOf (App.Save.protection doc limits)
    saved := es.map savedOf
    marks := App.Save.marksOf es }

/-- The facts' marks are `Save.readMarks`. -/
theorem factsOf_marks (limits : Limits) (doc : Doc.Doc) :
    (factsOf limits doc).marks = App.Save.readMarks doc limits := rfl

/-- The facts list one page per page of the document. -/
theorem factsOf_pages_length (limits : Limits) (doc : Doc.Doc) :
    (factsOf limits doc).pages.length = doc.pages.size := by
  simp [factsOf]

/-- **The facts' `/Annots` count of each page is the writer's** (task 13.59): page `i` of the
facts carries `annotsCount limits doc i` (the call window changes nothing,
`Doc.Doc.withWindow_eq`). -/
theorem factsOf_annots (limits : Limits) (doc : Doc.Doc) (i : Nat) (pf : Protocol.PageFacts)
    (h : (factsOf limits doc).pages[i]? = some pf) : pf.annots = annotsCount limits doc i := by
  simp only [factsOf, Doc.Doc.withWindow_eq, List.getElem?_map, List.getElem?_zipIdx] at h
  cases hp : doc.pages.toList[i]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.map_some, Option.some.injEq, Nat.zero_add] at h
    subst h
    rfl

/-- **The answer to `attachment i`** (task 13.13a): the decoded bytes of entry `i` of the
attachments list (`Core.Doc.Attachments.decode`, as the shells' save and probe do), or a
`pageFailed` error with the shells' text. -/
def attachmentOf (limits : Limits) (doc : Doc.Doc) (i : Nat) : Response :=
  let l := Doc.Attachments.list doc limits
  match l.entries[i]? with
  | none => .error .pageFailed s!"no attachment {i} (the document lists {l.entries.length})"
  | some a =>
    match Doc.Attachments.decode doc limits a with
    | .ok b => .attachment b
    | .error e => .error .pageFailed (Shell.renderError e)

/-- **An attachment answer is within the attachments cap** (`Attachments.decode_size_le`), so it
fits the response cap (`Protocol.attachment_fits`). -/
theorem attachmentOf_size (limits : Limits) (doc : Doc.Doc) (i : Nat) (b : ByteArray)
    (h : attachmentOf limits doc i = .attachment b) : b.size ≤ limits.maxDecodedStreamBytes := by
  unfold attachmentOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i b' hd
      cases h
      exact Doc.Attachments.decode_size_le doc limits _ _ hd
    · cases h


/-! ## Task 13.13b: save, strict check and preview -/

/-- **The C7 assembly**: when `pre` is a prefix of `bs` (`App.Save.isPrefix`, the check
`Save.build` makes), `pre` followed by the rest of `bs` is `bs`. So the GUI's
`bytes ++ update` is exactly the bytes `Save.build` checked. -/
theorem append_extract_of_isPrefix {pre bs : ByteArray} (h : App.Save.isPrefix pre bs = true) :
    pre ++ bs.extract pre.size bs.size = bs := by
  simp only [App.Save.isPrefix, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have he : bs.extract 0 pre.size = pre := ByteArray.ext h2
  calc pre ++ bs.extract pre.size bs.size
      = bs.extract 0 pre.size ++ bs.extract pre.size bs.size := by rw [he]
    _ = bs := by
      rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right h1]
      exact ByteArray.extract_zero_size

/-- **Is the IV seed acceptable?** (task 13.13b): an encrypted document needs at least
`App.Save.seedSize` bytes (what `Save.seedFor` delivers from one source); the worker never
chooses or completes a seed, and does not fall back to the empty seed's fixed IVs. -/
def seedOk (doc : Doc.Doc) (ivSeed : ByteArray) : Bool :=
  doc.file.crypt.isNone || decide (App.Save.seedSize ≤ ivSeed.size)

/-- The refusal of a seed that is too short for an encrypted document. -/
def seedRefusal (ivSeed : ByteArray) : String :=
  s!"cannot save an encrypted document without at least {App.Save.seedSize} fresh random bytes \
    for its IVs (the request carries {ivSeed.size})"

/-- **The answer to `saveBuild`** (task 13.13b): `App.Save.buildPlan` (that is `Save.build`:
plan, protection policy, writer with the GUI's IV seed, C7 prefix check, strict reopen,
read-back) on the open document, answered with the **update only** (the bytes after the
original ones) and the plan's written and deleted ids; a refusal is `error .pageFailed` with
`Save.build`'s message (`saveBuildOf_error`). Before that, an encrypted document with a seed
shorter than `App.Save.seedSize` is refused (`seedOk`). -/
def saveBuildOf (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store) (date : String)
    (ivSeed : ByteArray) : Response :=
  if !seedOk doc ivSeed then .error .pageFailed (seedRefusal ivSeed)
  else
    match App.Save.buildPlan limits doc store date ivSeed with
    | .error e => .error .pageFailed e
    | .ok (out, _, plan) =>
      if App.Save.isPrefix doc.file.bytes out then
        .saveUpdate (out.extract doc.file.bytes.size out.size) plan.written plan.gone
      else .error .pageFailed "internal: the original bytes are not a prefix of the result"

/-- **`saveBuild` is `Save.build`** (task 13.13b): an update answer means that `Save.build`
succeeds with exactly the original bytes followed by the update, and with the number of marks
written or deleted that the ids count. -/
theorem saveBuildOf_update (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store)
    (date : String) (ivSeed u : ByteArray) (w g : List Nat)
    (h : saveBuildOf limits doc store date ivSeed = .saveUpdate u w g) :
    ∃ got, App.Save.build limits doc store date ivSeed =
      .ok (doc.file.bytes ++ u, got, w.length + g.length) := by
  unfold saveBuildOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i out got plan hb
      split at h
      · rename_i hp
        cases h
        refine ⟨got, ?_⟩
        rw [append_extract_of_isPrefix hp]
        simp [App.Save.build, hb, bind, Except.bind, pure, Except.pure]
      · cases h

/-- **A refusal is `Save.build`'s** (task 13.13b): with an acceptable seed, when `Save.build`
refuses, `saveBuild` answers its message. -/
theorem saveBuildOf_error (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store)
    (date : String) (ivSeed : ByteArray) (e : String) (hs : seedOk doc ivSeed = true)
    (h : App.Save.build limits doc store date ivSeed = .error e) :
    saveBuildOf limits doc store date ivSeed = .error .pageFailed e := by
  have hb : App.Save.buildPlan limits doc store date ivSeed = .error e := by
    simp only [App.Save.build, bind, Except.bind] at h
    split at h
    · rename_i e' he; cases h; exact he
    · cases h
  simp [saveBuildOf, hs, hb]

/-- **The answer to `strictCheck`** (task 13.13b): `App.Save.checkOutput` — the strict reopen
of `bytes` and the read-back of the marks against `store`, `written` and `gone` — exactly the
check that ends `Save.build` (`buildPlan` calls it on its output); `checked` with the marks
read back, or `error .pageFailed` with the refusal message. Needs no open document. -/
def strictCheckOf (limits : Limits) (bytes : ByteArray) (store : App.Marks.Store)
    (written gone : List Nat) : Response :=
  match App.Save.checkOutput limits bytes store written gone with
  | .ok got => .checked got
  | .error e => .error .pageFailed e

/-- **`strictCheck` is `Save.checkOutput`** (task 13.13b), in both outcomes. -/
theorem strictCheckOf_eq (limits : Limits) (bytes : ByteArray) (store : App.Marks.Store)
    (written gone : List Nat) :
    strictCheckOf limits bytes store written gone =
      match App.Save.checkOutput limits bytes store written gone with
      | .ok got => .checked got
      | .error e => .error .pageFailed e := rfl

/-- **The answer to `preview`** (task 13.13b): `App.Save.preview` on the open document,
answered with the **update only** (the preview document is the original bytes followed by it,
`previewOf_update`), `none` when no saved mark is changed or deleted, or `error .pageFailed`
with its message. -/
def previewOf (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store) (date : String) :
    Response :=
  match App.Save.preview limits doc store date with
  | .error e => .error .pageFailed e
  | .ok none => .preview none
  | .ok (some d) =>
    if App.Save.isPrefix doc.file.bytes d.file.bytes then
      .preview (some (d.file.bytes.extract doc.file.bytes.size d.file.bytes.size))
    else .error .pageFailed "internal: the original bytes are not a prefix of the preview"

/-- **`preview` is `Save.preview`** (task 13.13b): an update answer means that `Save.preview`
gives a document whose bytes are the original bytes followed by the update. -/
theorem previewOf_update (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store)
    (date : String) (u : ByteArray) (h : previewOf limits doc store date = .preview (some u)) :
    ∃ d, App.Save.preview limits doc store date = .ok (some d) ∧ doc.file.bytes ++ u = d.file.bytes := by
  unfold previewOf at h
  split at h
  · cases h
  · cases h
  · rename_i d hd
    split at h
    · rename_i hp
      cases h
      exact ⟨d, hd, append_extract_of_isPrefix hp⟩
    · cases h

/-- **No preview means none** (task 13.13b): `preview none` exactly when `Save.preview` has no
changes to show. -/
theorem previewOf_none (limits : Limits) (doc : Doc.Doc) (store : App.Marks.Store)
    (date : String) :
    previewOf limits doc store date = .preview none ↔
      App.Save.preview limits doc store date = .ok none := by
  unfold previewOf
  split
  · simp_all
  · simp_all
  · split <;> simp_all

/-- **Answer one request on the open document `d`** with the request's decode budget `b`
(pure; `subst` are the fonts): every decode of the request draws on `b`. -/
def answerDocB (d : Api.Document) (subst : Raster.Subst.SubstFonts) (b : Filter.Budget) :
    Request → Response
  | .info => .docInfo d.pageCount d.repaired d.encrypted
  | .pageInfo i =>
    match Api.pageInfo d i with
    | .ok pi => .pageInfo pi.label pi.size.1 pi.size.2 (rotationToNat pi.rotation)
    | .error e => pageError e
  | .render i zoom rot oc =>
    match rotationOfNat? rot with
    | none => .error .pageFailed s!"rotation must be 0–3 quarter turns (got {rot})"
    | some r =>
      match d.page i with
      | .error e => pageError e
      | .ok p =>
        if zoom ≤ 0 then pageError (.badZoom zoom)
        else
          match (Raster.Glyph.renderDocPagePartial d.limits d.doc p zoom r b (subst := subst)
              (oc := oc)).1 with
          | .ok r => .image r.image.w r.image.h r.image.data (!r.exceeded)
          | .error e => pageError (.pdf e)
  | .text i withAnnots =>
    match (pageTextB d i { withAnnots } b).map (Api.PageText.ofCore {}) with
    | .ok t => .text t.text (t.glyphs.toList.map glyph)
    | .error e => pageError e
  | .outline => .outline ((Api.outline d).map fun it =>
      { title := it.title, depth := it.depth, target := target it.target, count := it.count })
  | .links i =>
    match Api.pageLinks d i with
    | .ok ls => .links (ls.map fun l => { rect := l.rect, target := target l.target })
    | .error e => pageError e
  | .pageIndex i oc =>
    match d.page i with
    | .error e => pageError e
    | .ok p =>
      match pageIndexB d.limits d.doc p oc b with
      | .ok ix => .pageIndex (ix.cells.toList.map cell) ix.lineDirs.toList ix.hidden.toList
      | .error m => .error .pageFailed m
  | .viewLinks i =>
    match d.page i with
    | .error e => pageError e
    | .ok _ => .viewLinks ((App.Links.pageLinks d.doc d.limits i).toList.map fun l =>
        { box := l.box, action := action l.action })
  | .renderRegion i zoom rot oc x y w h =>
    (answerRegion d subst b none ⟨i, zoom, rot, oc⟩ x y w h).2.1
  | .docFacts => .docFacts (factsOf d.limits d.doc)
  | .attachment i => attachmentOf d.limits d.doc i
  | .saveBuild s date seed => saveBuildOf d.limits d.doc s date seed
  | .strictCheck b s w g => strictCheckOf d.limits b s w g
  | .preview s date => previewOf d.limits d.doc s date
  | .openDoc .. | .quit => .error .malformed "unreachable"

/-- Answer one request on the open document `d` (pure; `subst` are the fonts). Before task
12.3b; kept as the reference `answerDocB_init` compares with. -/
def answerDoc (d : Api.Document) (subst : Raster.Subst.SubstFonts) : Request → Response
  | .info => .docInfo d.pageCount d.repaired d.encrypted
  | .pageInfo i =>
    match Api.pageInfo d i with
    | .ok pi => .pageInfo pi.label pi.size.1 pi.size.2 (rotationToNat pi.rotation)
    | .error e => pageError e
  | .render i zoom rot oc =>
    match rotationOfNat? rot with
    | none => .error .pageFailed s!"rotation must be 0–3 quarter turns (got {rot})"
    | some r =>
      match d.page i with
      | .error e => pageError e
      | .ok p =>
        if zoom ≤ 0 then pageError (.badZoom zoom)
        else
          match (Raster.Glyph.renderDocPagePartial d.limits d.doc p zoom r
              (Filter.Budget.init d.limits) (subst := subst) (oc := oc)).1 with
          | .ok r => .image r.image.w r.image.h r.image.data (!r.exceeded)
          | .error e => pageError (.pdf e)
  | .text i withAnnots =>
    match Api.pageText d i { withAnnots } with
    | .ok t => .text t.text (t.glyphs.toList.map glyph)
    | .error e => pageError e
  | .outline => .outline ((Api.outline d).map fun it =>
      { title := it.title, depth := it.depth, target := target it.target, count := it.count })
  | .links i =>
    match Api.pageLinks d i with
    | .ok ls => .links (ls.map fun l => { rect := l.rect, target := target l.target })
    | .error e => pageError e
  | .pageIndex i oc =>
    match d.page i with
    | .error e => pageError e
    | .ok p =>
      match pageIndexOf d.limits d.doc p oc with
      | .ok ix => .pageIndex (ix.cells.toList.map cell) ix.lineDirs.toList ix.hidden.toList
      | .error m => .error .pageFailed m
  | .viewLinks i =>
    match d.page i with
    | .error e => pageError e
    | .ok _ => .viewLinks ((App.Links.pageLinks d.doc d.limits i).toList.map fun l =>
        { box := l.box, action := action l.action })
  | .renderRegion i zoom rot oc x y w h =>
    (answerRegion d subst (Filter.Budget.init d.limits) none ⟨i, zoom, rot, oc⟩ x y w h).2.1
  | .docFacts => .docFacts (factsOf d.limits d.doc)
  | .attachment i => attachmentOf d.limits d.doc i
  | .saveBuild s date seed => saveBuildOf d.limits d.doc s date seed
  | .strictCheck b s w g => strictCheckOf d.limits b s w g
  | .preview s date => previewOf d.limits d.doc s date
  | .openDoc .. | .quit => .error .malformed "unreachable"

/-- **Threading the request's budget changes no answer**: from `requestBudget` the worker
answers exactly as before task 12.3b (a fresh budget per call), so the `worker` suite's byte
equality with the in-process calls still holds. -/
theorem answerDocB_init (d : Api.Document) (subst : Raster.Subst.SubstFonts) (req : Request) :
    answerDocB d subst (requestBudget d.limits) req = answerDoc d subst req := by
  cases req <;> rfl

/-- Answer one request, updating the state (pure: no file, network or environment access).
Documents open under `limits` (the startup configuration's). Task 13.13b: `strictCheck` needs
no open document (it checks the bytes it carries under `limits`) and leaves the state as it
is. Task 12.3b: the request's one decode budget (`requestBudget`) is made here and threaded
through it (`answerDocB`). Task 16.11: a region request goes through the prepared-page cache
(`answerRegion`, with the same request budget); `openDoc` drops the cache. -/
def answer (st : State) (req : Request) (limits : Limits := {}) : State × Response :=
  match req with
  | .openDoc bytes allowRepair =>
    match Api.openBytes bytes { allowRepair, limits } with
    | .error e => ({ st with doc := none, prepared := none }, .error .openFailed e.message)
    | .ok d => ({ st with doc := some d, prepared := none },
        .docInfo d.pageCount d.repaired d.encrypted)
  | .quit => (st, .bye)
  | .renderRegion i zoom rot oc x y w h =>
    match st.doc with
    | none => (st, .error .noDocument "no document is open")
    | some d =>
      let a := answerRegion d st.subst (requestBudget d.limits) st.prepared ⟨i, zoom, rot, oc⟩
        x y w h
      ({ st with prepared := a.1, prepares := st.prepares + a.2.2 }, a.2.1)
  | .strictCheck b s w g => (st, strictCheckOf limits b s w g)
  | _ =>
    match st.doc with
    | none => (st, .error .noDocument "no document is open")
    | some d => (st, answerDocB d st.subst (requestBudget d.limits) req)

/-! ## The prepared-page cache changes no answer (task 16.11) -/

/-- The fresh preparation of key `k` on document `d` (from a full request budget), if it
succeeds. -/
def prepareKey (d : Api.Document) (subst : Raster.Subst.SubstFonts) (k : RegionKey) :
    Option Raster.Region.PreparedPage :=
  match rotationOfNat? k.rot, d.page k.page with
  | some r, .ok p =>
    (Raster.Region.prepareDocPage d.limits d.doc.withWindow p k.zoom r (requestBudget d.limits)
      (subst := subst) (oc := k.oc)).1.toOption
  | _, _ => none

/-- **The cache invariant**: a kept preparation belongs to the open document and is exactly the
fresh preparation of its key. -/
def CacheOk (st : State) : Prop :=
  ∀ c, st.prepared = some c → ∃ d, st.doc = some d ∧ prepareKey d st.subst c.key = some c.pp

/-- The worker starts with no prepared page. -/
theorem cacheOk_init (subst : Raster.Subst.SubstFonts) : CacheOk { subst } := by
  intro c h; cases h

/-- Filtering keeps valid entries valid. -/
private theorem filter_valid {d : Api.Document} {subst : Raster.Subst.SubstFonts}
    {cache : Option Prepared} {k : RegionKey}
    (hc : ∀ c, cache = some c → prepareKey d subst c.key = some c.pp) :
    ∀ c, cache.filter (·.key == k) = some c →
      c.key = k ∧ prepareKey d subst c.key = some c.pp := by
  intro c h
  cases cache with
  | none => cases h
  | some c0 =>
    simp only [Option.filter] at h
    split at h
    · rename_i hk; cases h; exact ⟨beq_iff_eq.mp hk, hc _ rfl⟩
    · cases h

/-- A cache entry valid for `d` answers as the fresh preparation (the core of the theorems
below). -/
theorem answerRegion_cache (d : Api.Document) (subst : Raster.Subst.SubstFonts)
    (cache : Option Prepared) (k : RegionKey) (x y w h : Nat)
    (hc : ∀ c, cache = some c → prepareKey d subst c.key = some c.pp) :
    (answerRegion d subst (requestBudget d.limits) cache k x y w h).2.1 =
      (answerRegion d subst (requestBudget d.limits) none k x y w h).2.1 := by
  have hf := filter_valid (k := k) hc
  unfold answerRegion
  generalize cache.filter (·.key == k) = cf at hf
  rcases hr : rotationOfNat? k.rot with _ | r
  · rfl
  · rcases hp : d.page k.page with e | p
    · rfl
    · dsimp only
      split
      · rfl
      · split
        · rfl
        · cases cf with
          | none => rfl
          | some c =>
            obtain ⟨hk, hc'⟩ := hf c rfl
            rw [hk] at hc'
            simp only [prepareKey, hr, hp] at hc'
            dsimp only [Option.filter]
            revert hc'
            cases (Raster.Region.prepareDocPage d.limits d.doc.withWindow p k.zoom r (requestBudget d.limits)
                (subst := subst) (oc := k.oc)).1 with
            | error e => intro h; cases h
            | ok pp => intro h; cases h; rfl

/-- What `answerRegion` keeps is a valid entry for `d`. -/
theorem answerRegion_keeps (d : Api.Document) (subst : Raster.Subst.SubstFonts)
    (cache : Option Prepared) (k : RegionKey) (x y w h : Nat)
    (hc : ∀ c, cache = some c → prepareKey d subst c.key = some c.pp) :
    ∀ c, (answerRegion d subst (requestBudget d.limits) cache k x y w h).1 = some c →
      prepareKey d subst c.key = some c.pp := by
  have hf := filter_valid (k := k) hc
  intro c
  unfold answerRegion
  generalize cache.filter (·.key == k) = cf at hf
  have hf' : cf = some c → prepareKey d subst c.key = some c.pp := fun h => (hf c h).2
  rcases hr : rotationOfNat? k.rot with _ | r
  · exact hf'
  · rcases hp : d.page k.page with e | p
    · exact hf'
    · dsimp only
      split
      · exact hf'
      · split
        · exact hf'
        · cases cf with
          | some c' => exact hf'
          | none =>
            dsimp only
            cases hpr : (Raster.Region.prepareDocPage d.limits d.doc.withWindow p k.zoom r
                (requestBudget d.limits) (subst := subst) (oc := k.oc)).1 with
            | error e => intro h; cases h
            | ok pp =>
              intro h; cases h
              simp only [prepareKey, hr, hp, hpr, Except.toOption]

/-- The cache entries of a state with the invariant, for its open document `d`. -/
private theorem cacheOk_for {st : State} {d : Api.Document} (h : CacheOk st)
    (hd : st.doc = some d) :
    ∀ c, st.prepared = some c → prepareKey d st.subst c.key = some c.pp := by
  intro c hc
  obtain ⟨d', hd', hk⟩ := h c hc
  rw [hd] at hd'; cases hd'; exact hk

/-- **Every request keeps the cache invariant** (`openDoc` drops the entry; a region request
keeps a valid one or its own fresh preparation; the others leave the state alone). -/
theorem answer_cacheOk (st : State) (req : Request) (limits : Limits) (h : CacheOk st) :
    CacheOk (answer st req limits).1 := by
  cases req with
  | openDoc bytes allowRepair =>
    simp only [answer]
    split <;> (intro c hc; cases hc)
  | quit => exact h
  | renderRegion i zoom rot oc x y w h' =>
    simp only [answer]
    split
    · exact h
    · rename_i d hd
      intro c hc
      exact ⟨d, hd, answerRegion_keeps d st.subst st.prepared ⟨i, zoom, rot, oc⟩ x y w h'
        (cacheOk_for h hd) c hc⟩
  | _ => simp only [answer]; first | exact h | (split <;> exact h)

/-- **The cache changes no answer**: under the invariant, every request gets the response it
would get with no prepared page kept. -/
theorem answer_cache_transparent (st : State) (req : Request) (limits : Limits) (h : CacheOk st) :
    (answer st req limits).2 = (answer { st with prepared := none } req limits).2 := by
  cases req with
  | renderRegion i zoom rot oc x y w h' =>
    simp only [answer]
    split
    · rfl
    · rename_i d hd
      exact answerRegion_cache d st.subst st.prepared ⟨i, zoom, rot, oc⟩ x y w h'
        (cacheOk_for h hd)
  | _ => simp only [answer]; try (split <;> rfl)

/-- **A region answer is the fresh one**: with no prepared page kept, the worker answers a
region request as `answerDocB` from the request's budget — the window check, then
`Region.prepareDocPage` and `Region.renderRegion`. With `answer_cache_transparent`, the same
holds in every state reached from startup (`cacheOk_init`, `answer_cacheOk`). -/
theorem answer_region_fresh (st : State) (d : Api.Document) (hd : st.doc = some d)
    (i : Nat) (zoom : Rat) (rot : Nat) (oc : Option Doc.OptionalContent.State) (x y w h : Nat)
    (limits : Limits) :
    (answer { st with prepared := none } (.renderRegion i zoom rot oc x y w h) limits).2 =
      answerDocB d st.subst (requestBudget d.limits) (.renderRegion i zoom rot oc x y w h) := by
  simp only [answer, hd, answerDocB]

/-! ## The serve loop as an `App` program (task 17.2) -/

/-- What one round of the serve loop leaves: go on with a state, or stop with an exit status. -/
inductive Next where
  /-- Serve the next request with this state. -/
  | cont (st : State)
  /-- Stop with this exit status. -/
  | stop (code : UInt8)

/-- **One round of the serve loop**: read a frame (`Wire.stdinFrame`, cap
`Protocol.requestCap`), and either stop (end of input: 0, end of input inside a frame: 1, an
oversized header: answer `error .tooLong`, then 2) or answer it on stdout: a payload that does
not decode gets `error .malformed`; a decoded request first re-arms the CPU-time fence
(`Op.selfArmCpu`, task 12.3), runs the test hooks (`TestHooks.beforeRequest`), then is
answered purely (`answer`); `quit` stops with 0 after its answer. -/
def serveStep (limits : Limits) (stallMs spinMs : Nat) (st : State) : App Next :=
  App.bind (stdinFrame (Protocol.requestCap limits)) fun
  | .eof => pure (.stop 0)
  | .truncated _ => pure (.stop 1)
  | .tooLong len =>
    App.bind (stdoutWrite (Protocol.frameResponse limits (.error .tooLong
        s!"request of {len} bytes exceeds the cap of {Protocol.requestCap limits} bytes")))
      fun _ => pure (.stop 2)
  | .frame payload =>
    match Protocol.decodeBody Protocol.request payload with
    | .error e =>
      App.bind (stdoutWrite (Protocol.frameResponse limits (.error .malformed (reprStr e))))
        fun _ => pure (.cont st)
    | .ok req =>
      App.bind (App.op .selfArmCpu) fun _ =>
      App.bind (TestHooks.beforeRequest stallMs req spinMs st.stallOn) fun _ =>
      App.bind (App.lazy fun _ => answer st req limits) fun r =>
      App.bind (stdoutWrite (Protocol.frameResponse limits r.2)) fun _ =>
        match req with
        | .quit => pure (.stop 0)
        | _ => pure (.cont r.1)

/-- **The serve loop** for at most `fuel` requests, then the exit status (0 when the fuel runs
out, as at end of input). The fuel only makes the loop a finite-depth value that theorems can
unfold; the shipped worker runs `serveFuel` rounds. -/
def serveLoop (limits : Limits) (stallMs spinMs : Nat) : Nat → State → App UInt8
  | 0, _ => pure 0
  | fuel + 1, st => App.bind (serveStep limits stallMs spinMs st) fun
    | .cont st' => serveLoop limits stallMs spinMs fuel st'
    | .stop code => pure code

/-- The shipped worker's fuel: 2⁶⁴ requests (more than a worker can be sent; at one request
per nanosecond it lasts five centuries). -/
def serveFuel : Nat := 2 ^ 64

/-- **The worker after startup**: the serve loop from state `st`, then `exit` with its status.
The shipped worker runs `serve limits stallMs spinMs serveFuel { subst }`. -/
def serve (limits : Limits) (stallMs spinMs fuel : Nat) (st : State) : App Empty :=
  App.bind (serveLoop limits stallMs spinMs fuel st) fun code => App.exit code

/-! ## `worker_ops_stdio_only` -/

/-- **The operations the serve loop may issue**: one read of stdin, a write to stdout or stderr,
the monotonic clock, a sleep, exit, re-arming the CPU-time fence. -/
def Op.serveOp : {β : Type} → Op β → Bool
  | _, .readStdin _ | _, .writeStdout .. | _, .writeStderr .. | _, .monoNanos | _, .sleep _
  | _, .exit _ | _, .selfArmCpu => true
  | _, _ => false

/-- `Op.serveOp` as an operation predicate. -/
def ServeOp : OpPred := fun _ o => Op.serveOp o = true

/-- A serve-loop operation starts no thread and installs no handler. -/
theorem serveOp_closed : ServeOp.Closed := by
  intro β o h
  cases o <;> simp_all [ServeOp, Op.serveOp, Op.spawned, Op.handlers]

/-- A serve-loop operation has capability `stdio`, `clock` or `lifecycle`. -/
theorem serveOp_cap (β : Type) (o : Op β) (h : ServeOp β o) :
    o.cap ∈ [.stdio, .clock, .lifecycle] := by
  cases o <;> simp_all [ServeOp, Op.serveOp, Op.cap]

/-- The reads of `Wire.stdinExact` are serve-loop operations. -/
theorem stdinExactGo_allOps (n fuel : Nat) (buf : ByteArray) :
    App.AllOps ServeOp (stdinExactGo n fuel buf) := by
  induction fuel generalizing buf with
  | zero => exact trivial
  | succ fuel ih =>
    simp only [stdinExactGo]
    split
    · refine ⟨rfl, fun chunk => ?_⟩
      try dsimp only
      split
      · trivial
      · exact ih _
    · trivial

/-- `Wire.stdinFrame` issues only serve-loop operations. -/
theorem stdinFrame_allOps (cap : Nat) : App.AllOps ServeOp (stdinFrame cap) := by
  simp only [stdinFrame, App.AllOps]
  refine ⟨stdinExactGo_allOps _ _ _, fun hdr => ?_⟩
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · exact ⟨stdinExactGo_allOps _ _ _, fun body => by (try dsimp only); split <;> exact trivial⟩

/-- The test hooks issue only serve-loop operations (`sleep`, `monoNanos`). -/
theorem beforeRequest_allOps (stallMs : Nat) (req : Request) (spinMs : Nat)
    (stallOn : List String) :
    App.AllOps ServeOp (TestHooks.beforeRequest stallMs req spinMs stallOn) := by
  have spinGo : ∀ d fuel, App.AllOps ServeOp (TestHooks.spinGo d fuel) := by
    intro d fuel
    induction fuel with
    | zero => exact trivial
    | succ fuel ih =>
      simp only [TestHooks.spinGo, App.AllOps]
      exact ⟨rfl, fun now => by (try dsimp only); split; exact ih; exact trivial⟩
  unfold TestHooks.beforeRequest
  refine ⟨?_, fun _ => ?_⟩
  · split
    · show Op.serveOp (Op.sleep _) = true; simp [Op.serveOp]
    · exact trivial
  · split
    all_goals first
      | exact trivial
      | (split
         · exact ⟨rfl, fun _ => spinGo _ _⟩
         · exact trivial)

/-- One round issues only serve-loop operations. -/
theorem serveStep_allOps (limits : Limits) (stallMs spinMs : Nat) (st : State) :
    App.AllOps ServeOp (serveStep limits stallMs spinMs st) := by
  simp only [serveStep, App.AllOps]
  refine ⟨stdinFrame_allOps _, fun inc => ?_⟩
  cases inc with
  | eof | truncated => trivial
  | tooLong len => exact ⟨rfl, fun _ => trivial⟩
  | frame payload =>
    simp only
    split
    · exact ⟨rfl, fun _ => trivial⟩
    · refine ⟨rfl, fun _ => ⟨beforeRequest_allOps _ _ _ _, fun _ =>
        ⟨⟨trivial, fun _ => trivial⟩, fun _ => ⟨rfl, fun _ => ?_⟩⟩⟩⟩
      split <;> trivial

/-- The serve loop, for any fuel and state, issues only serve-loop operations. -/
theorem serveLoop_allOps (limits : Limits) (stallMs spinMs fuel : Nat) (st : State) :
    App.AllOps ServeOp (serveLoop limits stallMs spinMs fuel st) := by
  induction fuel generalizing st with
  | zero => exact trivial
  | succ fuel ih =>
    simp only [serveLoop, App.AllOps]
    refine ⟨serveStep_allOps _ _ _ _, fun nx => ?_⟩
    cases nx with
    | cont st' => exact ih st'
    | stop => trivial

/-- **`worker_ops_stdio_only`** (Decisions 17.1 §5): the worker after startup, `serve`, for
every startup configuration (`limits`, the test hooks' `stallMs`/`spinMs`), every fuel and
every state (the open document, the substitute fonts):
1. as a program tree, every operation node, for every result of every operation before it
   (so for every input on stdin), is a serve-loop operation (`Op.serveOp`: `readStdin`,
   `writeStdout`, `writeStderr`, `monoNanos`, `sleep`, `exit`, `selfArmCpu`);
2. in the model semantics, under any monitor configuration and for every oracle (every input),
   every event of every reachable trace is an operation with capability `stdio`, `clock` or
   `lifecycle` (no callback, no file, worker, UI, environment or randomness operation). -/
theorem worker_ops_stdio_only (limits : Limits) (stallMs spinMs fuel : Nat) (st : State) :
    App.AllOps ServeOp (serve limits stallMs spinMs fuel st) ∧
    ∀ (mc : MonitorConfig) (c : Effect.Config),
      App.Reach mc (serve limits stallMs spinMs fuel st) c →
      ∀ e ∈ c.trace, e.cap = .stdio ∨ e.cap = .clock ∨ e.cap = .lifecycle := by
  have hp : App.AllOps ServeOp (serve limits stallMs spinMs fuel st) := by
    simp only [serve, App.AllOps]
    exact ⟨serveLoop_allOps _ _ _ _ _, fun code => (App.allOps_exit code).2 rfl⟩
  refine ⟨hp, fun mc c hr e he => ?_⟩
  have := App.reach_caps serveOp_closed _ serveOp_cap hp hr e he
  simpa using this

end SafePdf.Shell.Worker.Serve
