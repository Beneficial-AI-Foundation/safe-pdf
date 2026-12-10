import SafePdf.Api
import SafePdf.Core.Raster.Region
import SafePdf.Shell.Worker.Wire
import SafePdf.Shell.Worker.TestHooks
import SafePdf.Core.Annot
import SafePdf.Shell.App.Select
import SafePdf.Shell.App.Links
import SafePdf.Shell.Views.Common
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
* **The same calls as the viewer.** Rendering is `Core.Raster.Glyph.renderDocPage` with the
  substitute fonts (as `App.Viewer.renderPage` and the FFI's test-only `Shell.Ffi.V2.testRender`); text is
  `SafePdf.Api.pageText` (with or without annotation text); page info, outline and links are
  `SafePdf.Api.pageInfo`, `outline`, `pageLinks`. Limits are the startup configuration's
  (`Protocol.StartConfig`, flag `--limits=`; task 12.2d), `Limits.default` without the flag.
* **The viewer's text and links** (task 12.2d). `pageIndex` answers with exactly what the
  viewer's selection, copy and search index (`App.Select.PageIndex.ofText` of
  `Core.Annot.extractDocPageAnnots`: page and annotation text, glyphs outside the CropBox and
  clipped glyphs left out) holds, computed here with the same calls under the requested layers
  state; `viewLinks` answers with `App.Links.pageLinks`. Renders take a layers state too.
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

/-- The worker's state: the open document and the substitute fonts (loaded at startup); since
task 16.11 also the last prepared page and a count of preparations (pure loop state). -/
structure State where
  /-- The open document. -/
  doc : Option Api.Document := none
  /-- Substitute fonts for non-embedded standard-14 faces. -/
  subst : Raster.Subst.SubstFonts := {}
  /-- Task 16.11: the last prepared page (at most one; see the module doc). -/
  prepared : Option Prepared := none
  /-- Task 16.11, test hook: preparations made by region requests so far. -/
  prepares : Nat := 0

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

/-- The answer for a window of a prepared page. -/
def regionResponse (pp : Raster.Region.PreparedPage) (x y w h : Nat) : Response :=
  match Raster.Region.renderRegion pp x y w h with
  | .ok img => .image img.w img.h img.data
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
            match (Raster.Region.prepareDocPage d.limits d.doc p k.zoom r b (subst := subst)
                (oc := k.oc)).1 with
            | .ok pp => (some ⟨k, pp⟩, regionResponse pp x y w h, 1)
            | .error e => (none, pageError (.pdf e), 1)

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
          match (Raster.Glyph.renderDocPage d.limits d.doc p zoom r b (subst := subst)
              (oc := oc)).1 with
          | .ok img => .image img.w img.h img.data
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
          match (Raster.Glyph.renderDocPage d.limits d.doc p zoom r
              (Filter.Budget.init d.limits) (subst := subst) (oc := oc)).1 with
          | .ok img => .image img.w img.h img.data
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
  | .openDoc .. | .quit => .error .malformed "unreachable"

/-- **Threading the request's budget changes no answer**: from `requestBudget` the worker
answers exactly as before task 12.3b (a fresh budget per call), so the `worker` suite's byte
equality with the in-process calls still holds. -/
theorem answerDocB_init (d : Api.Document) (subst : Raster.Subst.SubstFonts) (req : Request) :
    answerDocB d subst (requestBudget d.limits) req = answerDoc d subst req := by
  cases req <;> rfl

/-- Answer one request, updating the state (pure: no file, network or environment access).
Documents open under `limits` (the startup configuration's). Task 12.3b: the request's one
decode budget (`requestBudget`) is made here and threaded through it (`answerDocB`). Task
16.11: a region request goes through the prepared-page cache (`answerRegion`, with the same
request budget); `openDoc` drops the cache. -/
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
    (Raster.Region.prepareDocPage d.limits d.doc p k.zoom r (requestBudget d.limits)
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
            cases (Raster.Region.prepareDocPage d.limits d.doc p k.zoom r (requestBudget d.limits)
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
            cases hpr : (Raster.Region.prepareDocPage d.limits d.doc p k.zoom r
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
  | _ => simp only [answer]; split <;> exact h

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
      App.bind (TestHooks.beforeRequest stallMs req spinMs) fun _ =>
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
theorem beforeRequest_allOps (stallMs : Nat) (req : Request) (spinMs : Nat) :
    App.AllOps ServeOp (TestHooks.beforeRequest stallMs req spinMs) := by
  have spinGo : ∀ d fuel, App.AllOps ServeOp (TestHooks.spinGo d fuel) := by
    intro d fuel
    induction fuel with
    | zero => exact trivial
    | succ fuel ih =>
      simp only [TestHooks.spinGo, App.AllOps]
      exact ⟨rfl, fun now => by (try dsimp only); split; exact ih; exact trivial⟩
  -- The hooked requests (`render`, and `renderRegion` since task 16.11) share one body.
  have body : App.AllOps ServeOp (App.bind
      (if stallMs > 0 then App.op (.sleep stallMs.toUInt32) else pure ()) fun _ =>
        if spinMs > 0 then TestHooks.spin (min spinMs TestHooks.maxStallMs) else pure ()) := by
    refine ⟨?_, fun _ => ?_⟩
    · split
      · show Op.serveOp (Op.sleep _) = true; simp [Op.serveOp]
      · exact trivial
    · split
      · exact ⟨rfl, fun _ => spinGo _ _⟩
      · exact trivial
  unfold TestHooks.beforeRequest
  split <;> first | exact body | exact trivial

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
    · refine ⟨rfl, fun _ => ⟨beforeRequest_allOps _ _ _, fun _ =>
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
