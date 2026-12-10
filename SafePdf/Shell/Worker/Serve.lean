import SafePdf.Api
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

/-- The worker's state: the open document and the substitute fonts (loaded at startup). -/
structure State where
  /-- The open document. -/
  doc : Option Api.Document := none
  /-- Substitute fonts for non-embedded standard-14 faces. -/
  subst : Raster.Subst.SubstFonts := {}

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
  | .openDoc .. | .quit => .error .malformed "unreachable"

/-- **Threading the request's budget changes no answer**: from `requestBudget` the worker
answers exactly as before task 12.3b (a fresh budget per call), so the `worker` suite's byte
equality with the in-process calls still holds. -/
theorem answerDocB_init (d : Api.Document) (subst : Raster.Subst.SubstFonts) (req : Request) :
    answerDocB d subst (requestBudget d.limits) req = answerDoc d subst req := by
  cases req <;> rfl

/-- Answer one request, updating the state (pure: no file, network or environment access).
Documents open under `limits` (the startup configuration's). Task 12.3b: the request's one
decode budget (`requestBudget`) is made here and threaded through it (`answerDocB`). -/
def answer (st : State) (req : Request) (limits : Limits := {}) : State × Response :=
  match req with
  | .openDoc bytes allowRepair =>
    match Api.openBytes bytes { allowRepair, limits } with
    | .error e => ({ st with doc := none }, .error .openFailed e.message)
    | .ok d => ({ st with doc := some d }, .docInfo d.pageCount d.repaired d.encrypted)
  | .quit => (st, .bye)
  | _ =>
    match st.doc with
    | none => (st, .error .noDocument "no document is open")
    | some d => (st, answerDocB d st.subst (requestBudget d.limits) req)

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
  unfold TestHooks.beforeRequest
  split
  · refine ⟨?_, fun _ => ?_⟩
    · split
      · show Op.serveOp (Op.sleep _) = true; simp [Op.serveOp]
      · exact trivial
    · split
      · exact ⟨rfl, fun _ => spinGo _ _⟩
      · exact trivial
  · exact trivial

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
