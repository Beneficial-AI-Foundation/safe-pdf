import SafePdf.Api
import SafePdf.Shell.Read
import SafePdf.Shell.Fonts
import SafePdf.Shell.Worker.Client
import SafePdf.Shell.Ffi.Flat
import SafePdf.Shell.Views.Common
import SafePdf.Shell.App.Toolbar

/-!
# C API v2, document layer over the worker (tasks 11.3a1, 13.15)

Plan.md §6 Phase 11; `docs/macos-design.md` §3 decisions 2 and 4: the native shell reads the
file through the capped read (task 12.1), keeps the bytes it read, and hands them to a
**confined document worker** (`Worker.Session`, tasks 12.2a–d) that renders pages and answers
the text index, link and outline requests with priorities, cancellation, a deadline kill and
respawn. Completion is reported to C through one `@[extern]` callback (`deliver`);
`macos/safepdf_core.c` copies the result into flat C structs and enqueues the caller's callback
on its dispatch queue.

**One parse per open, in the worker** (task 13.15; the 13.12 Decision "Document work leaves the
GUI processes"). This module never parses the document in the app process: `openBytes` starts
the session, asks the worker for `info` (page count, repaired, encrypted) and `docFacts` (per
page the CropBox and `/Rotate` as the shells lay them out and the label; the open settings; the
layers configuration; the attachments list; the protection state; the saved-marks scan) and
waits for both — bounded by the request deadline, so a stalled worker fails the open with
`timeoutText` instead of hanging. Every synchronous accessor of the C API (page count, sizes,
geometry, flags, open settings, layers toggle, thumbnails) is answered from these open-time
facts; the labels, attachments list and layers panel are delivered asynchronously from them (the
C API keeps its shape); an attachment's bytes come from the worker's `attachment i`. The only
in-process parse left is the **test-only** `testRender` (`safepdf_test_render_sync`, called by
`macos/tests/core_test.c` alone), which compares the worker's pixels with the same renderer in
this process.

Unverified shell code (`IO`). The exports here are **not** the public C API: they take and
return Lean objects and are wrapped by `macos/safepdf_core.c` (`macos/safepdf_core.h`). Every
object parameter is owned (Lean v4.36 rejects `@&` on `@[export]`), so the C side `lean_inc`s
the handle before each call.

* **Where each request runs.** Renders, the selection/search index (`pageIndex`), links
  (`viewLinks`), the outline and an attachment's bytes (`attachment`) go to the worker, as in
  the Tk viewer. Page labels, the attachments list and the layers panel are answered from the
  open-time facts on a dedicated Lean task and delivered the same way; their priority is ignored.
* **Regions** (task 16.11, issue #38). `submitRegion` (`safepdf_doc_render_region`) queues a
  `renderRegion` request — the window `(x, y, w, h)` of a page in page-image pixels, the
  tiles of `safepdf_view_tiles` — with the render's priorities, cancellation, deadline and
  image delivery (kind `region`). An empty window or one above `maxRegionPixels` is delivered
  as an error without being queued; the worker refuses a window past the page.
* **Delivery.** Every accepted request is delivered **exactly once** (`deliver`): OK with its
  blob, an error with its text, or cancelled; a render also carries whether the page is
  **partial** (task 13.32: the worker spent the render work allowance, `Response.image …
  complete`). Worker requests are delivered from a task mapped over the session's reply
  (`IO.mapTask`); fact requests from their own task. The tasks are kept in `Doc.tasks` until they
  finish so that none is dropped unreferenced.
* **Save and preview** (`ask`, `fresh`): `Shell.FfiMarks` sends `saveBuild` and `preview` to the
  document's session (`ask`, waiting on the calling thread) and `strictCheck` to a **fresh**
  worker spawned for that one request (`fresh`) with the same executable, limits and test
  settings.
* **Close.** `shutdown` closes the session (queued requests are dropped as cancelled, a request
  in flight is killed) and marks fact requests that have not started as cancelled; the C side
  then waits until every outstanding request has been delivered.
* **Worker crash or deadline.** A request without an answer within the deadline kills the
  worker (`failed .timeout`), a crashed worker gives `failed (.exited …)`; both are delivered as
  errors with the Tk viewer's text, and the next request spawns a fresh worker and sends the
  bytes again (`Session.ensureClient`).
* **Test settings** (`TestCfg`, tests only): a stall of the worker (`stallMs`, the worker's
  `--test-stall-ms` hook through `SAFEPDF_WORKER_TEST_STALL_MS`), the request kinds it applies to
  (`stallOn`, comma-separated request names such as `openDoc,docFacts,saveBuild,strictCheck`,
  passed as `SAFEPDF_WORKER_TEST_STALL_ON`; empty: the hook's default, `render`), and a render
  work allowance of zero (`zeroRenderWork`: every page with content stops, task 13.32's test).
-/

namespace SafePdf.Shell.Ffi.V2

open SafePdf SafePdf.Core
open SafePdf.Shell.Worker (Session SessionConfig Reply ClientError)

/-- The limits of every document the C API opens (the Tk viewer's `Viewer.limits`). -/
def limits : Limits := Limits.default

/-- The deadline of a worker request when the caller gives none (the Tk viewer's
`workerDeadlineMs`). -/
def defaultDeadlineMs : Nat := 20000

/-- A request in flight: its C id, its worker request id (`none`: answered from the facts) and
whether the C side cancelled it. -/
structure Pending where
  /-- The C request id. -/
  cid : UInt64
  /-- The session's request id, for worker requests. -/
  sid : Option Nat
  /-- Cancelled by the C side (fact requests check it before they start). -/
  cancelled : Bool := false

/-- **Test settings** of an open (`safepdf_open_options`' test fields; all off in an
application). -/
structure TestCfg where
  /-- The worker sleeps this many ms before the requests named by `stallOn` (0: off). -/
  stallMs : Nat := 0
  /-- The request names the stall applies to, comma-separated (`""`: the hook's default). -/
  stallOn : String := ""
  /-- Start the worker with a render work allowance of zero (`renderStepFactor = 0`,
  `renderStepFloor = 0`): every page with content is drawn partly (task 13.32's test). -/
  zeroRenderWork : Bool := false

/-- The environment entries a session passes to the workers it spawns for `t` (test hooks only;
`Worker.spawn` maps the known ones to command-line flags). -/
def TestCfg.env (t : TestCfg) : Array (String × Option String) :=
  (if t.stallMs != 0 then #[("SAFEPDF_WORKER_TEST_STALL_MS", some (toString t.stallMs))] else #[]) ++
  (if t.stallMs != 0 && !t.stallOn.isEmpty then #[("SAFEPDF_WORKER_TEST_STALL_ON", some t.stallOn)]
   else #[])

#guard (TestCfg.env {}).isEmpty
#guard (TestCfg.env { stallMs := 5, stallOn := "docFacts" }).size == 2
#guard (TestCfg.env { stallOn := "docFacts" }).isEmpty

/-- The limits the worker runs with for test settings `t` (the viewer's, or a zero render work
allowance). -/
def TestCfg.limits (t : TestCfg) : Limits :=
  if t.zeroRenderWork then { V2.limits with renderStepFactor := 0, renderStepFloor := 0 }
  else V2.limits

/-- One page as the C API answers it: the facts' CropBox, the rotation (`none`: the worker sent
a rotation above 3 quarter turns, the page has no geometry) and the label. -/
structure PageOut where
  /-- The effective CropBox (page space). -/
  crop : Raster.Geom.Box
  /-- The effective `/Rotate`. -/
  rotate : Option Doc.Rotation
  /-- The label (`""`: none). -/
  label : String

/-- A page of the facts as the C API answers it. -/
def PageOut.ofFacts (p : Worker.Protocol.PageFacts) : PageOut :=
  ⟨p.crop, Worker.rotationOfNat? p.rotation, p.label⟩

/-- An open document as the C side sees it: an opaque `lean_object *`. -/
structure Handle where
  /-- The bytes the document was opened from (the capped read's, or the caller's buffer): the
  worker gets them, Save appends its update to them, the disk-state check compares them. -/
  bytes : ByteArray
  /-- Whether the repair path is allowed (not strict). -/
  allowRepair : Bool
  /-- The worker session of this document (one worker process per document). -/
  session : Session
  /-- How the session starts its workers (`fresh` starts one more the same way). -/
  cfg : SessionConfig
  /-- The test settings (environment of the spawned workers). -/
  test : TestCfg
  /-- The deadline the session runs with (for the error text). -/
  deadlineMs : Nat
  /-- The open-time facts (the worker's `docFacts` answer). -/
  facts : Worker.Protocol.DocFacts
  /-- The pages of `facts`, indexed. -/
  pages : Array PageOut
  /-- Opened by the repair path (the worker's `info`). -/
  repaired : Bool
  /-- Encrypted (the worker's `info`). -/
  encrypted : Bool
  /-- The optional content configuration (`facts.layers`, decoded on first use). -/
  ocCfg : Thunk (Option Core.Doc.OptionalContent.Config)
  /-- Requests not delivered yet. -/
  pending : IO.Ref (List Pending)
  /-- Delivery tasks not finished yet (kept referenced). -/
  tasks : IO.Ref (Array (Task (Except IO.Error Unit)))
  /-- `shutdown` was called. -/
  closed : IO.Ref Bool

/-- The session's document id (one document per session). -/
def docId : Nat := 1

/-- **The C callback** (`macos/safepdf_core.c`): delivers the outcome of the request whose C
record is `token` — `status` 0 OK (`blob`, and `w`·`h` for an image), 1 error (`msg`),
2 cancelled; `part` 1 for a render whose page is partial (task 13.32), else 0. It copies what it
needs before it returns and never calls back into Lean. -/
@[extern "safepdf_c_deliver"]
opaque deliver (token : USize) (status : UInt8) (msg : @& String) (blob : @& ByteArray)
  (w h : USize) (part : UInt8) : IO Unit

/-- The kinds of request (`safepdf_core.c` passes the number). -/
inductive Kind where
  | render | pageIndex | links | outline | labels | attachments | attachmentBytes | layers
  /-- Task 16.11: a window of a page (`safepdf_doc_render_region`), answered by an image. -/
  | region
  deriving DecidableEq, Repr

/-- The kind of a C kind number. -/
def Kind.ofNat? : Nat → Option Kind
  | 0 => some .render | 1 => some .pageIndex | 2 => some .links | 3 => some .outline
  | 4 => some .labels | 5 => some .attachments | 6 => some .attachmentBytes | 7 => some .layers
  | 8 => some .region
  | _ => none

#guard (List.range 10).map (fun n => (Kind.ofNat? n).isSome) ==
  [true, true, true, true, true, true, true, true, true, false]

/-- What is delivered: status (0 OK, 1 error, 2 cancelled), message, blob, image size. -/
structure Out where
  /-- 0 OK, 1 error, 2 cancelled. -/
  status : UInt8
  /-- The error text (status 1). -/
  msg : String := ""
  /-- The result: the flat tables (`Flat`), the RGBA bytes or the attachment's bytes. -/
  blob : ByteArray := .empty
  /-- Image width (renders). -/
  w : Nat := 0
  /-- Image height (renders). -/
  h : Nat := 0
  /-- Renders (tasks 13.4d, 13.32): the page is **partial** — the worker spent the render work
  allowance and the RGBA bytes are the pixels painted until then. Delivered to C as `deliver`'s
  `part` (`safepdf_image.partial`). -/
  partialPage : Bool := false

/-- An error outcome. -/
def Out.err (m : String) : Out := { status := 1, msg := m }

/-- A cancelled outcome. -/
def Out.cancelled : Out := { status := 2 }

/-- An OK outcome. -/
def Out.ok (b : ByteArray) : Out := { status := 0, blob := b }

/-- What went wrong with a worker request (the Tk viewer's `failText`). -/
def failText : ClientError → String
  | .notEncodable => "the request does not fit the protocol"
  | .timeout => "no answer in time"
  | .exited d => d
  | .tooLong n => s!"its answer of {n} bytes is above the cap"
  | .badFrame _ => "its answer does not decode"

/-- The error text of a request that hit the deadline (the Tk viewer's `timeoutText`). -/
def timeoutText (deadlineMs : Nat) : String :=
  let t := if deadlineMs % 1000 == 0 then s!"{deadlineMs / 1000} s" else s!"{deadlineMs} ms"
  s!"the document took too long (no answer within {t}; its worker was stopped)"

/-- **The error text of a reply that is not the expected answer** (pure): cancelled, the
deadline, a stopped worker, the worker's own error message, or another message. -/
def replyText (deadlineMs : Nat) : Reply → String
  | .cancelled => "the request was cancelled (the document was closed)"
  | .failed .timeout => timeoutText deadlineMs
  | .failed e => s!"the document worker stopped: {failText e}"
  | .response (.error _ msg) _ => msg
  | .response _ _ => "the document worker answered with another message"

#guard replyText 700 (.failed .timeout) ==
  "the document took too long (no answer within 700 ms; its worker was stopped)"
#guard replyText 700 (.response (.error .pageFailed "no") 0) == "no"

/-- The prefix `Session.ensureClient` puts before the worker's message when the document does
not open. -/
def openFailPrefix : String := "the document worker could not open the document: "

/-- **The error text of an open whose `info` failed** (pure): the worker's own message when the
document does not open (the core's text, as the in-process open gave it), else `replyText`. -/
def openFailText (deadlineMs : Nat) : Reply → String
  | .failed (.exited d) =>
    match d.dropPrefix? openFailPrefix with
    | some rest => rest.toString
    | none => s!"the document worker stopped: {d}"
  | r => replyText deadlineMs r

#guard openFailText 20000 (.failed (.exited (openFailPrefix ++ "not a PDF"))) == "not a PDF"
#guard openFailText 20000 (.failed .timeout) ==
  "the document took too long (no answer within 20 s; its worker was stopped)"

/-- **The outcome of a worker reply** for a request of kind `k` (pure). An image is checked
against its size before C copies it. -/
def outOfReply (k : Kind) (deadlineMs : Nat) : Reply → Out
  | .cancelled => .cancelled
  | .failed .timeout => .err (timeoutText deadlineMs)
  | .failed e => .err s!"the document worker stopped: {failText e}"
  | .response (.error _ msg) _ => .err msg
  | .response r _ =>
    match k, r with
    | .render, .image w h data complete | .region, .image w h data complete =>
      if data.size == 4 * w * h then { status := 0, blob := data, w, h, partialPage := !complete }
      else .err s!"the document worker sent a malformed image ({w}x{h}, {data.size} bytes)"
    | .pageIndex, .pageIndex cs ds hs => .ok (Flat.pageIndex cs ds hs)
    | .links, .viewLinks ls => .ok (Flat.links ls)
    | .outline, .outline items => .ok (Flat.outline items)
    | .attachmentBytes, .attachment b => .ok b
    | _, _ => .err "the document worker answered with another message"

#guard (outOfReply .render 20000 .cancelled).status == 2
#guard (outOfReply .render 20000 (.failed .timeout)).msg ==
  "the document took too long (no answer within 20 s; its worker was stopped)"
#guard (outOfReply .render 500 (.response (.image 1 1 (ByteArray.mk #[1, 2, 3, 4]) true) 0)).status == 0
#guard (outOfReply .render 500 (.response (.image 2 1 (ByteArray.mk #[1, 2, 3, 4]) true) 0)).status == 1
-- Task 13.4d: a partial page is a successful render with the flag set.
#guard (outOfReply .render 500 (.response (.image 1 1 (ByteArray.mk #[1, 2, 3, 4]) false) 0)).status == 0
#guard (outOfReply .render 500 (.response (.image 1 1 (ByteArray.mk #[1, 2, 3, 4]) false) 0)).partialPage
#guard !(outOfReply .render 500 (.response (.image 1 1 (ByteArray.mk #[1, 2, 3, 4]) true) 0)).partialPage
#guard (outOfReply .region 500 (.response (.image 1 1 (ByteArray.mk #[1, 2, 3, 4]) true) 0)).status == 0
#guard (outOfReply .region 500 (.response (.error .pageFailed "region outside the page") 0)).msg ==
  "region outside the page"
#guard (outOfReply .links 500 (.response (.outline []) 0)).msg ==
  "the document worker answered with another message"
-- Task 13.15: an attachment's bytes come from the worker.
#guard (outOfReply .attachmentBytes 500 (.response (.attachment (ByteArray.mk #[7])) 0)).blob ==
  ByteArray.mk #[7]
#guard (outOfReply .attachmentBytes 500 (.response (.error .pageFailed "no attachment 3") 0)).msg ==
  "no attachment 3"

/-- The page labels of the facts, one per page. -/
def Handle.labels (d : Handle) : Array String := d.pages.map (·.label)

/-- **The answer of a fact request** (labels, attachments, the layers panel) on the document
`d`, from its open-time facts (pure). -/
def answerHere (d : Handle) (k : Kind) : Out :=
  match k with
  | .labels => .ok (Flat.labels d.labels)
  | .attachments => .ok (Flat.attachments d.facts.attachments)
  | .layers => .ok (Flat.layers d.ocCfg.get)
  | _ => .err "not a fact request"

/-- Calls the C callback with `o`; never throws (a failure of the call itself is ignored: the
C side has nothing else to deliver). -/
def deliverOut (token : USize) (o : Out) : IO Unit :=
  try deliver token o.status o.msg o.blob o.w.toUSize o.h.toUSize (if o.partialPage then 1 else 0)
  catch _ => pure ()

/-- Forgets request `cid` (delivered). -/
def Handle.forget (d : Handle) (cid : UInt64) : IO Unit :=
  d.pending.modify (·.filter (·.cid != cid))

/-- Keeps the delivery task `t`, dropping the finished ones. -/
def Handle.keep (d : Handle) (t : Task (Except IO.Error Unit)) : IO Unit := do
  let ts ← d.tasks.get
  let mut live := #[t]
  for x in ts do
    if !(← IO.hasFinished x) then live := live.push x
  d.tasks.set live

/-- The worker request of kind `k` (`none`: answered from the facts, or a bad argument with
its message). `win` is the window `(x, y, w, h)` of a region (task 16.11; page-image pixels):
an empty one or one above `Protocol.maxRegionPixels` is refused here, before it is queued
(`Protocol.Request.region?`); one past the page is the worker's error. -/
def workerRequest (k : Kind) (page num den rot : Nat) (layers : ByteArray)
    (win : Nat × Nat × Nat × Nat := (0, 0, 0, 0)) :
    Except String (Option Worker.Protocol.Request) := do
  let oc ← if layers.isEmpty then pure none else
    match Flat.decodeState layers with
    | some st => pure (some st)
    | none => throw "malformed layers state"
  match k with
  | .render =>
    if num == 0 || den == 0 then throw "zoom must be positive"
    if rot > 3 then throw s!"rotation must be 0–3 quarter turns (got {rot})"
    return some (.render page ((num : Rat) / (den : Rat)) rot oc)
  | .region =>
    if num == 0 || den == 0 then throw "zoom must be positive"
    if rot > 3 then throw s!"rotation must be 0–3 quarter turns (got {rot})"
    let (x, y, w, h) := win
    match Worker.Protocol.Request.region? page ((num : Rat) / (den : Rat)) rot oc x y w h with
    | some req => return some req
    | none =>
      throw s!"the window must hold 1 to {Worker.Protocol.maxRegionPixels} pixels (got {w}x{h})"
  | .pageIndex => return some (.pageIndex page oc)
  | .links => return some (.viewLinks page)
  | .outline => return some .outline
  | .attachmentBytes => return some (.attachment page)
  | _ => return none

/-- The body of `submit` and `submitRegion` for kind `k` (window `win` for a region). -/
def submitKind (d : Handle) (token : USize) (cid : UInt64) (k : Kind) (page : USize)
    (num den : USize) (rot : UInt8) (layers : ByteArray) (prio : UInt8)
    (win : Nat × Nat × Nat × Nat) : IO Unit := do
  if ← d.closed.get then
    deliverOut token .cancelled
    return
  match workerRequest k page.toNat num.toNat den.toNat rot.toNat layers win with
  | .error m => deliverOut token (.err m)
  | .ok (some req) =>
    try
      let (sid, t) ← d.session.submit docId req prio.toNat
      d.pending.modify (⟨cid, some sid, false⟩ :: ·)
      let dl := d.deadlineMs
      let t2 ← IO.mapTask (fun r => do
        d.forget cid
        deliverOut token (outOfReply k dl r)) t
      d.keep t2
    catch e => deliverOut token (.err s!"cannot submit the request: {e}")
  | .ok none =>
    d.pending.modify (⟨cid, none, false⟩ :: ·)
    try
      let t ← IO.asTask (prio := .dedicated) do
        let cancelled := ((← d.pending.get).find? (·.cid == cid)).any (·.cancelled)
        let out ← if cancelled || (← d.closed.get) then pure Out.cancelled
          else IO.lazyPure fun _ => answerHere d k
        d.forget cid
        deliverOut token out
      d.keep t
    catch e =>
      d.forget cid
      deliverOut token (.err s!"cannot start the request: {e}")

/-- **Submits a request** of kind number `kind` for document `d`, delivered to the C record
`token` (C id `cid`). `page` is the page (or the attachment index), `num/den` the zoom and
`rot` the extra rotation of a render, `layers` an encoded layers state (`Flat.encodeState`;
empty: the document's default), `prio` the worker priority (0 most urgent). Never throws: every
call delivers exactly once (a bad argument is delivered as an error). -/
@[export safepdf_lean_doc_submit]
def submit (d : Handle) (token : USize) (cid : UInt64) (kind : UInt8) (page : USize)
    (num den : USize) (rot : UInt8) (layers : ByteArray) (prio : UInt8) : IO Unit := do
  let some k := Kind.ofNat? kind.toNat
    | deliverOut token (.err s!"unknown request kind {kind}")
  submitKind d token cid k page num den rot layers prio (0, 0, 0, 0)

/-- **Submits a region request** (task 16.11, `safepdf_doc_render_region`): as `submit` of a
render (same queue, priorities, cancellation, deadline and delivery: an image, `w × h`), for
the window `(x, y, w, h)` of page `page` in page-image pixels. Never throws. -/
@[export safepdf_lean_doc_submit_region]
def submitRegion (d : Handle) (token : USize) (cid : UInt64) (page : USize) (num den : USize)
    (rot : UInt8) (x y w h : USize) (layers : ByteArray) (prio : UInt8) : IO Unit :=
  submitKind d token cid .region page num den rot layers prio (x.toNat, y.toNat, w.toNat, h.toNat)

/-- **Cancels** request `cid`: a worker request is dropped while queued and its worker killed
after `SessionConfig.preemptMs` when in flight; a fact request that has not started is
delivered as cancelled. A delivered (or unknown) id changes nothing. -/
@[export safepdf_lean_doc_cancel]
def cancel (d : Handle) (cid : UInt64) : IO Unit := do
  let ps ← d.pending.modifyGet fun ps =>
    (ps, ps.map fun p => if p.cid == cid then { p with cancelled := true } else p)
  if let some p := ps.find? (·.cid == cid) then
    if let some sid := p.sid then d.session.cancel sid

/-- **Raises** queued worker request `cid` to priority `prio` when that is more urgent
(`Session.raise`). -/
@[export safepdf_lean_doc_raise]
def raise (d : Handle) (cid : UInt64) (prio : UInt8) : IO Unit := do
  if let some p := (← d.pending.get).find? (·.cid == cid) then
    if let some sid := p.sid then d.session.raise sid prio.toNat

/-- **Closes** the document's session: queued requests are delivered as cancelled, a request in
flight is killed, the worker stops; fact requests not started yet are delivered as cancelled.
The C side waits for every delivery afterwards. -/
@[export safepdf_lean_doc_shutdown]
def shutdown (d : Handle) : IO Unit := do
  d.closed.set true
  d.session.shutdown

/-! ## Save, preview and the strict check (task 13.15) -/

/-- **Asks the document's worker** `req` (priority `prio`) and waits for the reply on the
calling thread (bounded by the session's deadline; `cancelled` once the document is closed). -/
def Handle.ask (d : Handle) (req : Worker.Protocol.Request) (prio : Nat := 0) : IO Reply := do
  if ← d.closed.get then return .cancelled
  let (_, t) ← d.session.submit docId req prio
  IO.wait t

/-- **Asks a fresh worker** `req` (no document: the `strictCheck` of a Save's output): spawned
with the session's executable, limits, font search and test settings, killed after the
deadline, closed afterwards. -/
def Handle.fresh (d : Handle) (req : Worker.Protocol.Request) : IO Reply := do
  let c ← try
      let c ← Worker.spawn d.cfg.exe d.cfg.limits d.test.env d.cfg.start
      pure (Except.ok c)
    catch e => pure (Except.error s!"cannot start the document worker: {e}")
  match c with
  | .error m => return .failed (.exited m)
  | .ok c =>
    let t0 ← IO.monoNanosNow
    match ← c.request req (some d.deadlineMs) with
    | .ok r =>
      let ns := (← IO.monoNanosNow) - t0
      c.close
      return .response r ns
    | .error e =>
      discard c.kill
      return .failed e

/-! ## Opening -/

/-- The worker's font search and resource ceilings, as the Tk viewer starts it
(`Viewer.workerStart`): `SAFEPDF_SUBST_FONTS=0`, `$HOME`, `$SAFEPDF_FONT_DIR`, the viewer's
memory and CPU ceilings. -/
def workerStart : IO Worker.Protocol.StartConfig := do
  let noSubst := (← IO.getEnv "SAFEPDF_SUBST_FONTS") == some "0"
  let home := (← IO.getEnv "HOME").filter (!·.isEmpty)
  return { limits, noSubst, home, fontDirs := ← Fonts.userDirs,
           memLimitMiB := App.Budget.ceilings.workerMemMiB,
           cpuLimitS := App.Budget.ceilings.workerCpuS }

/-- Closes the session of an open that failed and throws `m`. -/
def failOpen {α : Type} (s : Session) (m : String) : IO α := do
  s.shutdown
  throw (IO.userError m)

/-- **Opens a document from its bytes** (the GUI's capped read or the caller's buffer) **in a
worker** (task 13.15: no parse in this process): starts the document's session with the bytes
(`strict`: no repair path), asks the worker for `info` and then `docFacts`, and waits for both
on the calling thread — each bounded by the deadline, so a stalled worker fails the open with
`timeoutText`. `worker` is the worker executable (`""`: `worker` next to this process's
executable; a relative path is resolved against the current directory), `deadlineMs` the request
deadline (0: `defaultDeadlineMs`), `stallMs`, `stallOn` and `zeroWork` test settings
(`TestCfg`). Throws an `IO.userError` with the English error text when there is no worker
executable, the document does not open (the worker's message), or the worker does not answer. -/
@[export safepdf_lean_doc_open_bytes]
def openBytes (bytes : ByteArray) (worker : String) (deadlineMs : USize) (strict : UInt8)
    (stallMs : USize) (stallOn : String) (zeroWork : UInt8) : IO Handle := do
  let allowRepair := strict == 0
  let exe : System.FilePath ← if worker.isEmpty then pure ((← IO.appDir) / "worker")
    else pure worker
  -- The session starts the worker with `/` as working directory: a relative path would name
  -- another file there (and exec would fail), so it is made absolute here.
  let exe ← if exe.isAbsolute then pure exe else pure ((← IO.currentDir) / exe)
  if !(← exe.pathExists) then throw (IO.userError s!"no document worker at {exe}")
  let deadlineMs := if deadlineMs == 0 then defaultDeadlineMs else deadlineMs.toNat
  let test : TestCfg := { stallMs := stallMs.toNat, stallOn, zeroRenderWork := zeroWork != 0 }
  let cfg : SessionConfig := { exe, limits := test.limits, deadlineMs, start := ← workerStart }
  let session ← Session.start cfg
  let env := test.env
  if !env.isEmpty then session.setEnv env
  session.setDoc (some (docId, bytes, allowRepair))
  let (_, ti) ← session.submit docId .info 0
  let (repaired, encrypted) ← match ← IO.wait ti with
    | .response (.docInfo _ r e) _ => pure (r, e)
    | r => failOpen session (openFailText deadlineMs r)
  let (_, tf) ← session.submit docId .docFacts 0
  let facts ← match ← IO.wait tf with
    | .response (.docFacts f) _ => pure f
    | r => failOpen session s!"cannot read the document's facts: {replyText deadlineMs r}"
  let layers := facts.layers
  return { bytes, allowRepair, session, cfg, test, deadlineMs, facts,
           pages := facts.pages.toArray.map PageOut.ofFacts, repaired, encrypted,
           ocCfg := Thunk.mk fun _ => layers.map (·.toConfig)
           pending := ← IO.mkRef [], tasks := ← IO.mkRef #[], closed := ← IO.mkRef false }

/-- **Opens the file `path`** through the capped read (`Shell.Read.readFile`, task 12.1: at
most `maxInputBytes + 1` bytes through a handle), then `openBytes`. -/
@[export safepdf_lean_doc_open_file]
def openFile (path : String) (worker : String) (deadlineMs : USize) (strict : UInt8)
    (stallMs : USize) (stallOn : String) (zeroWork : UInt8) : IO Handle := do
  let bytes ← match ← Read.readFile path limits.maxInputBytes .inputBytes with
    | .ok b => pure b
    | .error e => throw (IO.userError (Api.Error.pdf e).message)
  openBytes bytes worker deadlineMs strict stallMs stallOn zeroWork

/-- Number of pages (the facts'). -/
@[export safepdf_lean_doc_page_count]
def pageCount (d : Handle) : USize := d.pages.size.toUSize

/-- The displayed size of a page (CropBox with `/Rotate` applied, `Raster.Geom.screenSize 1`,
as `Api.pageInfo`); `none` without a valid rotation. -/
def PageOut.size (p : PageOut) : Option (Rat × Rat) :=
  p.rotate.map fun r => Raster.Geom.screenSize 1 r p.crop

#guard (PageOut.size ⟨⟨0, 0, 612, 792⟩, some .r90, ""⟩) == some (792, 612)
#guard (PageOut.size ⟨⟨0, 0, 612, 792⟩, none, ""⟩) == none

/-- Displayed width and height in points of page `i` (CropBox, `/Rotate` applied), as a
two-element `FloatArray`; empty when `i` is out of range. -/
@[export safepdf_lean_doc_page_size]
def pageSize (d : Handle) (i : USize) : FloatArray :=
  match d.pages[i.toNat]?.bind PageOut.size with
  | some (w, h) => ⟨#[Flat.ratToFloat w, Flat.ratToFloat h]⟩
  | none => FloatArray.empty

/-- **The bytes the document was opened from** (the capped read's, or the caller's buffer;
task 11.3e1). -/
@[export safepdf_lean_doc_bytes]
def docBytes (d : Handle) : ByteArray := d.bytes

/-- The number of bytes the document was opened from (task 13.15: the changed-on-disk check's
read cap, without copying the bytes). -/
@[export safepdf_lean_doc_byte_count]
def byteCount (d : Handle) : USize := d.bytes.size.toUSize

/-- Bit 0: the file was opened by the repair path; bit 1: it is encrypted. -/
@[export safepdf_lean_doc_flags]
def flags (d : Handle) : UInt8 :=
  (if d.repaired then 1 else 0) + (if d.encrypted then 2 else 0)

/-- **Toggles layer row `row`** of the layers panel in state `state` (encoded,
`Flat.encodeState`; empty: the document's default) with `Sidebar.layerToggle` (radio-button
groups, locked groups unchanged; a heading changes nothing). Returns the new state as a blob
(`Flat.state`); throws for a malformed state. The configuration comes from the open-time facts. -/
@[export safepdf_lean_doc_layers_toggle]
def layersToggle (d : Handle) (state : ByteArray) (row : USize) : IO ByteArray := do
  match d.ocCfg.get with
  | none => return Flat.state {}
  | some c =>
    let st ← if state.isEmpty then pure c.initial else
      match Flat.decodeState state with
      | some s => pure s
      | none => throw (IO.userError "malformed layers state")
    return Flat.state (App.Sidebar.layerToggle c st (App.Sidebar.layerRows c) row.toNat)

/-! ## Page geometry (task 11.3c1) -/

/-- Whether `v` fits a 64-bit signed integer. -/
def fitsI64 (v : Int) : Bool := decide (-(2 ^ 63) ≤ v) && decide (v < 2 ^ 63)

/-- Appends `v` as eight little-endian bytes in two's complement (callers check `fitsI64`). -/
def putI64 (b : ByteArray) (v : Int) : ByteArray := Flat.putU64 b (v % 2 ^ 64).toNat

/-- Degrees of a rotation (0, 90, 180, 270). -/
def rotDeg : Doc.Rotation → Nat
  | .r0 => 0 | .r90 => 90 | .r180 => 180 | .r270 => 270

/-- The integers of a page's geometry, as `safepdf_page_geom` (`macos/safepdf_view.h`) holds
it: the CropBox's `llx lly urx ury`, each as numerator and (positive) denominator of the exact
rational, then `/Rotate` in degrees — what `FfiView.layoutW` reads per page. -/
def geomInts (b : Raster.Geom.Box) (r : Doc.Rotation) : List Int :=
  [b.llx.num, b.llx.den, b.lly.num, b.lly.den, b.urx.num, b.urx.den, b.ury.num, b.ury.den,
    rotDeg r]

#guard geomInts ⟨0, 0, 601 / 2, 400⟩ .r180 == [0, 1, 0, 1, 601, 2, 400, 1, 180]
#guard geomInts ⟨-10, 0, 148819 / 250, 84189 / 100⟩ .r270 ==
  [-10, 1, 0, 1, 148819, 250, 84189, 100, 270]
#guard (geomInts ⟨(2 : Rat) ^ 64, 0, 1, 1⟩ .r0).all fitsI64 == false

/-- **The geometry of page `i`** for layout (`safepdf_doc_page_geom`): its effective CropBox
(the facts' `Box.ofRect` of the page's crop rectangle, exactly the box `Api.pageInfo`, the
renderer and the Tk viewer's layout use) and its effective `/Rotate`, as `geomInts` in the wire
format (nine 64-bit little-endian integers). Empty when `i` is out of range, the rotation is not
0–3 quarter turns, or a coordinate does not fit 64 bits. -/
@[export safepdf_lean_doc_page_geom]
def pageGeom (d : Handle) (i : USize) : ByteArray :=
  match d.pages[i.toNat]? with
  | some ⟨crop, some r, _⟩ =>
    let xs := geomInts crop r
    if xs.all fitsI64 then xs.foldl putI64 .empty else .empty
  | _ => .empty

/-! ## Open settings (task 11.3c2) -/

/-- Index of a page mode (the C enum `safepdf_page_mode`). -/
def pageModeIdx : Core.Doc.OpenSettings.PageMode → Nat
  | .useNone => 0 | .useOutlines => 1 | .useThumbs => 2 | .fullScreen => 3 | .useOC => 4
  | .useAttachments => 5

/-- An optional rational on the wire: flag, numerator, denominator (absent, or not fitting 64
bits: `0, 0, 1`). -/
def optRatInts (q : Option Rat) : List Int :=
  match q with
  | some r => if fitsI64 r.num && fitsI64 r.den then [1, r.num, r.den] else [0, 0, 1]
  | none => [0, 0, 1]

/-- The open settings as they cross to C: 22 integers and the strings (the window title, `""`
unless shown, then the notes). -/
structure OpenOut where
  /-- The integers (see `openSettingsOf`). -/
  ints : ByteArray
  /-- The title, then one note per issue. -/
  strs : Array String

/-- **The open settings `o`** (`Core.Doc.OpenSettings.Settings`, here from the worker's facts)
as the Tk viewer applies them (`Viewer.applyOpenSettings`): `/PageLayout` → view modes
(`View.modesOf`), `/Direction /R2L`, the page mode, the open destination (a destination or a
GoTo only: `Links.jumpOf`; its zoom through `Toolbar.zoomChoiceOf` from Automatic Zoom, where
every open starts), the viewer preferences, and the window title (`/DisplayDocTitle`: the
`/Title` as text when not blank). Integers: layout flag, scroll mode (0 page, 1 vertical),
spread mode (0 none, 1 odd, 2 even), right to left, page mode (−1 none, else `pageModeIdx`),
destination flag, page, left (`optRatInts`), top (`optRatInts`), zoom kind and percent
(`safepdf_zoom_choice`), hide toolbar, hide menubar, hide window UI, fit window, centre window,
display doc title, `/NonFullScreenPageMode`. Strings: the title (`""` when not shown), then
`Issue.message` of every issue (what was not honoured). -/
def openSettingsOf {n : Nat} (o : Core.Doc.OpenSettings.Settings n) : OpenOut :=
  let pr := o.prefs
  let b (x : Bool) : Int := if x then 1 else 0
  let lay : List Int := match o.layout with
    | some l =>
      let (sc, sp) := App.View.modesOf l
      [1, if sc == .vertical then 1 else 0,
       match sp with | .none => 0 | .odd => 1 | .even => 2]
    | none => [0, 1, 0]
  let mode : Int := match o.mode with
    | some m => pageModeIdx m
    | none => -1
  let dj := o.dest.bind fun d => (App.Links.jumpOf d).map (d, ·)
  let dest : List Int := match dj with
    | some (_, j) => [1, (j.page : Int)] ++ optRatInts j.left ++ optRatInts j.top
    | none => [0, 0, 0, 0, 1, 0, 0, 1]
  let zoom : App.Toolbar.ZoomChoice := match dj with
    | some (d, _) => App.Toolbar.zoomChoiceOf (Core.Doc.OpenSettings.zoomOf d.fit) .auto
    | none => .auto
  let zw : List Int := match zoom with
    | .auto => [0, 0] | .actual => [1, 0] | .pageFit => [2, 0] | .pageWidth => [3, 0]
    | .pct p => [4, p]
  let ints := lay ++ [b (pr.direction == .r2l), mode] ++ dest ++ zw ++
    [b pr.hideToolbar, b pr.hideMenubar, b pr.hideWindowUI, b pr.fitWindow, b pr.centerWindow,
     b pr.displayDocTitle, pageModeIdx pr.nonFullScreen]
  let title := if pr.displayDocTitle then
      ((o.title.map App.Links.textString).filter (·.any (· != ' '))).getD "" else ""
  { ints := ints.foldl putI64 .empty, strs := #[title] ++ (o.issues.map (·.message)).toArray }

#guard (openSettingsOf (n := 1) {}).ints.size == 22 * 8
#guard (openSettingsOf (n := 1) {}).strs == #[""]

/-- **The open settings of the document** (`safepdf_doc_open_settings`): `openSettingsOf` on the
worker's facts (`OpenFacts.toSettings` for the facts' page count). -/
@[export safepdf_lean_doc_open_settings]
def openSettings (d : Handle) : OpenOut :=
  openSettingsOf (d.facts.openSettings.toSettings d.pages.size)

/-- The rotation of `q` quarter turns clockwise (`none` above 3). -/
def rotOfQuarters : Nat → Option Doc.Rotation
  | 0 => some .r0 | 1 => some .r90 | 2 => some .r180 | 3 => some .r270 | _ => none

/-- **TESTS ONLY** (`safepdf_test_render_sync`, `macos/tests/core_test.c`): renders page `i` in
this process, on the calling thread, with the call the worker answers a render with
(`Raster.Glyph.renderDocPagePartial` at `num / den` with `rot` extra quarter turns, a fresh decode
budget, the substitute fonts found on this system, the default layers state). The one parse of
the document in the app process that is left (task 13.15): it opens the document's bytes here,
for this comparison alone; the application never calls it. Returns the width and height (eight
bytes each, `Flat.putU64`) followed by the RGBA bytes; throws an `IO.userError` for a bad page,
zoom or rotation, or a core error. The C test compares it with the worker's answer to
`safepdf_doc_render` byte for byte. -/
@[export safepdf_lean_doc_test_render]
def testRender (d : Handle) (i : USize) (num den : USize) (rot : UInt8) : IO ByteArray := do
  if num == 0 || den == 0 then throw (IO.userError "zoom must be positive")
  let some r := rotOfQuarters rot.toNat
    | throw (IO.userError s!"rotation must be 0–3 quarter turns (got {rot})")
  let zoom : Rat := (num.toNat : Rat) / (den.toNat : Rat)
  let a ← match Api.openBytes d.bytes { limits, allowRepair := d.allowRepair } with
    | .ok a => pure a
    | .error e => throw (IO.userError e.message)
  match a.page i.toNat with
  | .error e => throw (IO.userError e.message)
  | .ok p =>
    let subst ← Fonts.loadSubstFonts a.limits
    let res ← IO.lazyPure fun _ =>
      (Raster.Glyph.renderDocPagePartial a.limits a.doc p zoom r (Filter.Budget.init a.limits)
        (subst := subst)).1
    match res with
    | .ok pr => return Flat.putU64 (Flat.putU64 .empty pr.image.w) pr.image.h ++ pr.image.data
    | .error e => throw (IO.userError (Api.Error.pdf e).message)

end SafePdf.Shell.Ffi.V2
