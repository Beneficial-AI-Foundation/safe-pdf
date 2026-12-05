import SafePdf.Api
import SafePdf.Shell.Worker.Wire
import SafePdf.Shell.Worker.TestHooks
import SafePdf.Core.Annot
import SafePdf.Shell.App.Select
import SafePdf.Shell.App.Links
import SafePdf.Shell.Views.Common
import SafePdf.Shell.App.Save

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

Nothing but frames is written to stdout. The executable's `main` is in
`SafePdf.Shell.Worker.Main`; this module holds everything else, so tests can import it.
-/

namespace SafePdf.Shell.Worker.Serve

open SafePdf SafePdf.Core
open SafePdf.Shell.Worker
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

/-! ## Task 13.13a: document facts and attachments -/

/-- The wire form of one scanned annotation of ours (`App.Save.Entry`). -/
def savedOf (e : App.Save.Entry) : Protocol.SavedMark :=
  ⟨e.mark, e.ref, e.popup, e.comment, e.commentId, e.created⟩

/-- The scan entry of its wire form. -/
def entryOfSaved (s : Protocol.SavedMark) : App.Save.Entry :=
  { mark := s.mark, ref := s.ref, popup := s.popup, comment := s.comment,
    commentId := s.commentId, created := s.created }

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
      generalize Write.Incremental.annotItems doc.file limits pd = q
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
is. Task 12.3b: the request's one
decode budget (`requestBudget`) is made here and threaded through it (`answerDocB`). -/
def answer (st : State) (req : Request) (limits : Limits := {}) : State × Response :=
  match req with
  | .openDoc bytes allowRepair =>
    match Api.openBytes bytes { allowRepair, limits } with
    | .error e => ({ st with doc := none }, .error .openFailed e.message)
    | .ok d => ({ st with doc := some d }, .docInfo d.pageCount d.repaired d.encrypted)
  | .quit => (st, .bye)
  | .strictCheck b s w g => (st, strictCheckOf limits b s w g)
  | _ =>
    match st.doc with
    | none => (st, .error .noDocument "no document is open")
    | some d => (st, answerDocB d st.subst (requestBudget d.limits) req)

/-- The request loop, starting with the substitute fonts `subst`. Its only effects are reading
stdin and writing stdout, and `beforeEach`, run before every decoded request (task 12.3: the
worker re-arms its CPU-time fence there, `Sandbox.armCpu`). Returns the exit status. -/
def loop (limits : Limits) (subst : Raster.Subst.SubstFonts) (stallMs : Nat := 0)
    (beforeEach : IO Unit := pure ()) (spinMs : Nat := 0) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : State := { subst }
  repeat
    match ← readFrame stdin (Protocol.requestCap limits) with
    | .eof => return 0
    | .truncated _ => return 1
    | .tooLong len =>
      writeAll stdout (Protocol.frameResponse limits (.error .tooLong
        s!"request of {len} bytes exceeds the cap of {Protocol.requestCap limits} bytes"))
      return 2
    | .frame payload =>
      match Protocol.decodeBody Protocol.request payload with
      | .error e =>
        writeAll stdout (Protocol.frameResponse limits (.error .malformed (reprStr e)))
      | .ok req =>
        beforeEach
        TestHooks.beforeRequest stallMs req spinMs
        let (st', resp) := answer st req limits
        st := st'
        writeAll stdout (Protocol.frameResponse limits resp)
        if let .quit := req then return 0
  return 0

end SafePdf.Shell.Worker.Serve
