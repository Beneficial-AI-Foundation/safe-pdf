import SafePdf.Shell.Worker.Client
import SafePdf.Shell.App.Ops

/-!
# Document worker client as an `App` program (task 17.4b)

Plan.md §6 Phase 12 ("Restricted, stoppable document worker") and §6 "Phase 17 — Capability
theorems". The Tk viewer's client of the `worker` executable, ported from the `IO` client
`SafePdf.Shell.Worker.Client` (which stays for the macOS FFI, `worker-probe` and the worker
tests) to the effect layer: the process is started by `Op.workerSpawn` (the interpreter fixes
the executable, an empty environment, `/` as working directory, piped stdin/stdout), frames
go out through `Op.workerSend` and come back through `Op.workerRecv`, the process is stopped
by `Op.workerKill` (which reaps it), and the dispatcher, its reading tasks, the clock and the
reply promises are `Op.fork`, `Op.poll`, `Op.await`, `Op.monoNanos`, `Op.sleep`,
`Op.newPromise` and `Op.resolve`. Behaviour, queueing, deadlines, cancellation and preemption
are exactly those of `Worker.Session` (see its section doc); the pure types (`ClientError`,
`Reply`, `Queued`, `SessionState`, `bestIndex`) are shared with it.

Task 16.11 (issue #38): `Session.submitRegion` queues a window of a page (a tile of
`App.View.tilesFor`) as a `renderRegion` request with a render's priority, cancellation and
deadline; the viewer reserves it in its work pool as `regionOp w h` (`workBytes w h`, never
refused: `region_fits_pool`) before submitting, as it does for a page.

Phase 13 on this client (merged with Phase 17 on 2026-12-11): the test stall can be moved to
named requests (`--test-stall-on`, tasks 13.14a/13.15); the `openDoc` of a spawn is abandoned
as soon as the document changes (13.14b); a worker that misses its deadline is stopped by
`Op.workerStopOverdue` with a description of the request (13.c7: the test executable's backend
adds the `SIGABRT` diagnostics); and Save runs through the workers (13.14b: `saveBuild` in the
document's worker, `strictCheck` in a fresh one, `askFresh`).
-/

namespace SafePdf.Shell.Worker.ClientApp

open SafePdf SafePdf.Shell.Effect
open SafePdf.Shell.Worker (ClientError Reply Queued SessionState bestIndex Abort presizeMax
  describeRequest SaveUpdate)

/-- A running worker: the interpreter's handle and the limits that set the frame caps. -/
structure Client where
  /-- The worker process (`Op.workerSpawn`). -/
  w : WorkerId
  /-- Frame caps (the worker uses `Limits.default`). -/
  limits : Limits

/-- **Start a worker** with the startup configuration `start` (its `limits` replaced by
`limits`; `stallMs`: the worker's test stall, `SAFEPDF_WORKER_TEST_STALL_MS` of the test
hooks; `stallOn`: the requests it applies to, `SAFEPDF_WORKER_TEST_STALL_ON`, the worker's
`--test-stall-on=`, tasks 13.14a/13.15; empty: `render` only). -/
def spawn (limits : Limits) (start : Protocol.StartConfig) (stallMs : Nat)
    (stallOn : List String := []) : App Client := do
  let extra := if stallOn.isEmpty then #[] else #["--test-stall-on=" ++ ",".intercalate stallOn]
  let w ← App.perform (.workerSpawn ({ start with limits, stallMs }.toArgs ++ extra))
  return { w, limits }

/-- Whether the worker has exited (its status; reaps it). -/
def Client.exited? (c : Client) : App (Option UInt32) := App.perform (.workerPoll c.w)

/-- Kill the worker (unless it has exited) and reap it. -/
def Client.kill (c : Client) : App (Option UInt32) := App.perform (.workerKill c.w)

/-- **Stop a worker that missed its deadline** (task 13.c7) after `waitedMs` ms on `what` (a
description of the request, `describeRequest`): `Op.workerStopOverdue`, a plain kill in the
shipped viewer; the test executable may add diagnostics. -/
def Client.stopOverdue (c : Client) (what : String) (waitedMs : Nat) : App Unit :=
  discard <| App.perform (.workerStopOverdue c.w what waitedMs)

/-- Read exactly `n` bytes of the worker's output (fewer only at its end); `presize`: one
buffer allocated at once. -/
def Client.recv (c : Client) (n : Nat) (presize : Bool) : App ByteArray :=
  App.perform (.workerRecv c.w n presize)

/-- `Worker.readFrameSized` over `Op.workerRecv`: payloads up to `presizeMax` read into one
buffer, longer ones grown with the data. -/
def Client.readFrame (c : Client) (cap : Nat) : App Incoming := do
  let hdr ← c.recv 4 false
  if hdr.size == 0 then return .eof
  match Protocol.readHeader hdr 0 with
  | none => return .truncated hdr.size
  | some len =>
    if cap < len then return .tooLong len
    let body ← c.recv len (len ≤ presizeMax)
    if body.size < len then return .truncated (4 + body.size)
    return .frame body

/-- Read one response frame. -/
def Client.readResponse (c : Client) : App (Except ClientError Protocol.Response) := do
  match ← c.readFrame (Protocol.responseCap c.limits) with
  | .eof => return .error (.exited "end of output")
  | .truncated n => return .error (.exited s!"end of output inside a frame ({n} bytes)")
  | .tooLong len => return .error (.tooLong len)
  | .frame payload =>
    match Protocol.decodeBody Protocol.response payload with
    | .ok r => return .ok r
    | .error e => return .error (.badFrame e)

/-- Send raw bytes. -/
def Client.sendRaw (c : Client) (bytes : ByteArray) : App (Except ClientError Unit) :=
  App.tryCatch (do App.perform (.workerSend c.w bytes); return .ok ())
    fun e => return .error (.exited (toString e))

/-- Wait for a response, stopping the worker after `ms` milliseconds (`stop`: default the plain
kill; `askFresh` passes `Client.stopOverdue`, task 13.c7). -/
def Client.awaitResponse (c : Client) (ms : Nat)
    (stop : Client → App Unit := fun c => discard c.kill) :
    App (Except ClientError Protocol.Response) := do
  let task ← App.asTask c.readResponse (dedicated := true)
  let deadline := (← App.monoMsNow) + ms
  let mut timedOut := false
  repeat
    if ← App.hasFinished task then break
    if (← App.monoMsNow) ≥ deadline then
      timedOut := true
      break
    App.sleep 1
  if timedOut then
    stop c
    discard <| App.wait task
    return .error .timeout
  match ← App.wait task with
  | .ok r => return r
  | .error e => return .error (.exited (toString e))

/-- Send a request and read its response within `ms` milliseconds (else the worker is
stopped: `stop`, see `Client.awaitResponse`). -/
def Client.request (c : Client) (req : Protocol.Request) (ms : Nat)
    (stop : Client → App Unit := fun c => discard c.kill) :
    App (Except ClientError Protocol.Response) := do
  match Protocol.frameRequest c.limits req with
  | none => return .error .notEncodable
  | some f =>
    match ← c.sendRaw f with
    | .error e => return .error e
    | .ok () => c.awaitResponse ms stop

/-- How a session runs its workers (`Worker.SessionConfig` without the executable, which the
interpreter fixes). -/
structure Config where
  /-- Frame caps, and the limits the worker parses and renders with (`--limits=`). -/
  limits : Limits := {}
  /-- The worker's font search (its `limits` field is ignored). -/
  start : Protocol.StartConfig := {}
  /-- A request (or the open of a spawned worker) not answered within this many ms kills the
  worker. -/
  deadlineMs : Nat := 20000
  /-- A request in flight is killed for a cancellation or a more urgent request only after it
  ran this many ms. -/
  preemptMs : Nat := 250
  /-- A `prio` 0 request preempts a `prio` 0 request in flight only when submitted this many ms
  after it. -/
  newerMs : Nat := 100

/-- A worker session (`Worker.Session` on the effect layer). -/
structure Session where
  /-- Configuration. -/
  cfg : Config
  /-- Shared state. -/
  state : IO.Ref SessionState
  /-- The running worker and its document id (dispatcher only). -/
  client : IO.Ref (Option (Client × Nat))
  /-- The test stall (ms) of the workers spawned next (test hooks only; 0 otherwise). -/
  stall : IO.Ref Nat
  /-- The requests that stall applies to (test hooks only; empty: `render`). -/
  stallOn : IO.Ref (List String)
  /-- The dispatcher task. -/
  task : IO.Ref (Option (Task (Except IO.Error Unit)))

/-- Takes the next request off the queue (`Worker.Session.next`). -/
def Session.next (s : Session) (w : IO.Promise Unit) :
    App (Option (Queued × (Nat × ByteArray × Bool))) := do
  let (dropped, pick) ← App.modifyGetRef s.state fun st =>
    let cur := st.doc.map (·.1)
    let (dead, live) := st.queue.partition fun q =>
      st.closed || st.cancelled.contains q.id || cur != some q.doc
    match (bestIndex live).bind (fun i => (live[i]?).map (i, ·)), st.doc with
    | some (i, q), some d =>
      ((dead, some (q, d)), { st with queue := live.eraseIdxIfInBounds i, cancelled := [] })
    | _, _ => ((dead, none), { st with queue := live, cancelled := [], wake := some w })
  for q in dropped do App.resolve q.promise .cancelled
  return pick

/-- Whether the request `q`, in flight for `elapsed` ms, must be stopped
(`Worker.Session.abortCheck`). -/
def Session.abortCheck (s : Session) (q : Queued) (elapsed : Nat) : App (Option Abort) := do
  let st ← App.getRef s.state
  let cur := st.doc.map (·.1)
  if st.closed || cur != some q.doc then return some .stop
  if elapsed < s.cfg.preemptMs then return none
  if st.cancelled.contains q.id then return some .cancel
  let urgent (o : Queued) : Bool :=
    !st.cancelled.contains o.id && cur == some o.doc &&
      (o.prio < q.prio || (o.prio == 0 && q.prio == 0 && o.submitted ≥ q.submitted + s.cfg.newerMs))
  if st.queue.any urgent then return some .preempt
  return none

/-- Drops the running worker (killed and reaped). -/
def Session.dropClient (s : Session) : App Unit := do
  if let some (c, _) ← App.getRef s.client then discard c.kill
  App.setRef s.client none

/-- The worker for document `d` (`Worker.Session.ensureClient`). Task 13.14b: the wait for
the `openDoc` answer ends as soon as `d` is no longer the session's document (another `setDoc`,
or `shutdown`): the half-opened worker is killed at once (`exited "superseded"`). Task 13.c7: an
open past the deadline is stopped by `Client.stopOverdue`, described with `forWhat`. -/
def Session.ensureClient (s : Session) (d : Nat × ByteArray × Bool) (forWhat : String := "") :
    App (Except ClientError Client) := do
  if let some (c, id) ← App.getRef s.client then
    if id == d.1 && (← c.exited?).isNone then return .ok c
    s.dropClient
  let stall ← App.getRef s.stall
  let stallOn ← App.getRef s.stallOn
  let r ← App.tryCatch (do
      let c ← spawn s.cfg.limits s.cfg.start stall stallOn
      pure (Except.ok c))
    fun e => pure (Except.error s!"cannot start the document worker: {e}")
  match r with
  | .error m => return .error (.exited m)
  | .ok c =>
    App.modifyRef s.state fun st => { st with spawns := st.spawns + 1 }
    let some f := Protocol.frameRequest c.limits (.openDoc d.2.1 d.2.2)
      | discard c.kill; return .error .notEncodable
    if let .error e ← c.sendRaw f then
      discard c.kill
      return .error e
    let task ← App.asTask c.readResponse (dedicated := true)
    let start ← App.monoMsNow
    let mut stop : Option ClientError := none
    repeat
      if ← App.hasFinished task then break
      if (← App.monoMsNow) - start ≥ s.cfg.deadlineMs then
        stop := some .timeout
        break
      let st ← App.getRef s.state
      if st.closed || st.doc.map (·.1) != some d.1 then
        stop := some (.exited "superseded")
        break
      App.sleep 1
    if let some e := stop then
      if let .timeout := e then
        let st ← App.getRef s.state
        c.stopOverdue s!"the openDoc ({d.2.1.size} bytes) of document {d.1} in a newly spawned \
          worker{forWhat} (session: {st.spawns} spawns, {st.timeouts} timeouts, {st.kills} \
          kills, {st.queue.size} queued)" ((← App.monoMsNow) - start)
        App.modifyRef s.state fun st => { st with timeouts := st.timeouts + 1 }
      else discard c.kill
      discard <| App.wait task
      return .error e
    let reply ← match ← App.wait task with
      | .ok r => pure r
      | .error e => pure (.error (.exited (toString e)))
    match reply with
    | .ok (.docInfo ..) =>
      App.setRef s.client (some (c, d.1))
      return .ok c
    | .ok (.error _ msg) =>
      discard c.kill
      return .error (.exited s!"the document worker could not open the document: {msg}")
    | .ok _ =>
      discard c.kill
      return .error (.exited "the document worker answered the open with another message")
    | .error e =>
      discard c.kill
      return .error e

/-- Answers `q` for document `d` (`Worker.Session.serve`). -/
def Session.serve (s : Session) (q : Queued) (d : Nat × ByteArray × Bool) : App Unit := do
  match ← s.ensureClient d s!", for {describeRequest q.req} (request {q.id})" with
  | .error e =>
    -- Task 13.14b: an open abandoned for another document answers nothing.
    let st ← App.getRef s.state
    if st.closed || st.doc.map (·.1) != some q.doc then App.resolve q.promise .cancelled
    else App.resolve q.promise (.failed e)
  | .ok c =>
    match Protocol.frameRequest c.limits q.req with
    | none => App.resolve q.promise (.failed .notEncodable)
    | some f =>
      let t0 ← App.monoNanosNow
      match ← c.sendRaw f with
      | .error e =>
        s.dropClient
        App.resolve q.promise (.failed e)
      | .ok () =>
        let task ← App.asTask c.readResponse (dedicated := true)
        let start ← App.monoMsNow
        let mut abort : Option Abort := none
        let mut timedOut := false
        repeat
          if ← App.hasFinished task then break
          let el := (← App.monoMsNow) - start
          if el ≥ s.cfg.deadlineMs then
            timedOut := true
            break
          if let some a ← s.abortCheck q el then
            abort := some a
            break
          App.sleep 1
        if timedOut || abort.isSome then
          if timedOut then
            -- Task 13.c7: the overdue request is described to `Op.workerStopOverdue`.
            let st ← App.getRef s.state
            c.stopOverdue s!"{describeRequest q.req} (request {q.id}, document {q.doc}, \
              priority {q.prio}, queued {start - q.submitted} ms before it was sent; session: \
              {st.spawns} spawns, {st.timeouts} timeouts, {st.kills} kills, {st.queue.size} \
              queued)" ((← App.monoMsNow) - start)
            App.setRef s.client none
          else s.dropClient
          discard <| App.wait task
          if timedOut then
            App.modifyRef s.state fun st => { st with timeouts := st.timeouts + 1 }
            App.resolve q.promise (.failed .timeout)
          else
            App.modifyRef s.state fun st => { st with kills := st.kills + 1 }
            match abort with
            | some .preempt =>
              App.modifyRef s.state fun st =>
                { st with queue := st.queue.push { q with prio := max 1 q.prio } }
            | _ => App.resolve q.promise .cancelled
        else
          let ns := (← App.monoNanosNow) - t0
          match ← App.wait task with
          | .ok (.ok r) => App.resolve q.promise (.response r ns)
          | .ok (.error e) =>
            s.dropClient
            App.resolve q.promise (.failed e)
          | .error e =>
            s.dropClient
            App.resolve q.promise (.failed (.exited (toString e)))

/-- The dispatcher loop (a dedicated task per session, started by `Session.start`). -/
def Session.run (s : Session) : App Unit := do
  repeat
    let w ← App.newPromise
    match ← s.next w with
    | some (q, d) =>
      App.tryCatch (s.serve q d) fun e => do
        s.dropClient
        App.resolve q.promise (.failed (.exited s!"client error: {e}"))
    | none =>
      let st ← App.getRef s.state
      if let some (_, id) ← App.getRef s.client then
        if st.closed || st.doc.map (·.1) != some id then s.dropClient
      if st.closed then break
      discard <| App.wait w.result?

/-- **Starts a session** (no worker yet: the first request spawns it). -/
def Session.start (cfg : Config) : App Session := do
  let s : Session := { cfg, state := ← App.mkRef {}, client := ← App.mkRef none,
                       stall := ← App.mkRef 0, stallOn := ← App.mkRef [],
                       task := ← App.mkRef none }
  let t ← App.asTask s.run (dedicated := true)
  App.setRef s.task (some t)
  return s

/-- Wakes the dispatcher if it is idle. -/
def Session.wakeUp (w : Option (IO.Promise Unit)) : App Unit := do
  if let some p := w then App.resolve p ()

/-- **Queues** `req` for document `doc` with priority `prio` (`Worker.Session.submit`). -/
def Session.submit (s : Session) (doc : Nat) (req : Protocol.Request) (prio : Nat) :
    App (Nat × Task Reply) := do
  let p ← App.newPromise
  let now ← App.monoMsNow
  let (id, closed, wake) ← App.modifyGetRef s.state fun st =>
    let q : Queued := { id := st.nextId, doc, req, prio, submitted := now, promise := p }
    if st.closed then ((st.nextId, true, none), { st with nextId := st.nextId + 1 })
    else ((st.nextId, false, st.wake),
      { st with queue := st.queue.push q, nextId := st.nextId + 1, wake := none })
  if closed then App.resolve p .cancelled
  Session.wakeUp wake
  return (id, p.resultD .cancelled)

/-! ### Region requests (task 16.11, issue #38) -/

/-- **The pool operation of a region** of `w × h` pixels: a page image of that size, so the
viewer's work pool reserves `App.Budget.workBytes w h` (its reply frame and decoded pixels)
before the request is submitted, as for a whole page. -/
def regionOp (w h : Nat) : App.Budget.Op := .page w h

/-- **A region is never refused by the work pool**: a window the client sends
(`Protocol.Request.region?`, at most `Protocol.maxRegionPixels` = 2²⁰ pixels, 8 MiB of work)
fits the images' room of an empty pool, so it is reserved or waits for a release. -/
theorem region_fits_pool (w h : Nat) (hp : w * h ≤ Protocol.maxRegionPixels) :
    App.Budget.workBytes w h ≤ App.Budget.ceilings.poolBytes - App.Budget.ceilings.textReserve :=
  App.Budget.page_fits_pool w h (Nat.le_trans hp (by decide))

/-- **Queues a region request** (`Worker.Session.submitRegion` on the effect layer): the window
`(x, y, w, h)` of page `page` (page-image pixels, `App.View.tilesFor`'s tiles) at `zoom`,
`rot`, `oc`, for document `doc` with priority `prio` — queued, prioritised, cancelled
(`Session.cancel`), raised (`Session.raise`) and killed at the deadline exactly as a render.
`none` without queueing when the window is empty or above `Protocol.maxRegionPixels`. Reserve
`regionOp w h` in the work pool first, as for a page. -/
def Session.submitRegion (s : Session) (doc page : Nat) (zoom : Rat) (rot : Nat)
    (oc : Option Core.Doc.OptionalContent.State) (x y w h prio : Nat) :
    App (Option (Nat × Task Reply)) :=
  match Protocol.Request.region? page zoom rot oc x y w h with
  | none => pure none
  | some req => some <$> s.submit doc req prio

/-- **Cancels** request `id` (`Worker.Session.cancel`). -/
def Session.cancel (s : Session) (id : Nat) : App Unit :=
  App.modifyRef s.state fun st =>
    if st.cancelled.contains id then st else { st with cancelled := id :: st.cancelled }

/-- **Raises** queued request `id` to priority `prio` (`Worker.Session.raise`). -/
def Session.raise (s : Session) (id prio : Nat) : App Unit := do
  let now ← App.monoMsNow
  App.modifyRef s.state fun st =>
    { st with queue := st.queue.map fun q =>
        if q.id == id && prio < q.prio then { q with prio, submitted := now } else q }

/-- **Sets the open document** (`Worker.Session.setDoc`). -/
def Session.setDoc (s : Session) (doc : Option (Nat × ByteArray × Bool)) : App Unit := do
  let wake ← App.modifyGetRef s.state fun st => (st.wake, { st with doc, wake := none })
  Session.wakeUp wake

/-- Sets the test stall of the workers spawned from now on (test hooks). -/
def Session.setStall (s : Session) (ms : Nat) : App Unit := App.setRef s.stall ms

/-- Sets the requests the test stall applies to, for the workers spawned from now on (test
hooks, `SAFEPDF_WORKER_TEST_STALL_ON`; empty: `render`). -/
def Session.setStallOn (s : Session) (names : List String) : App Unit :=
  App.setRef s.stallOn names

/-- **Closes** the session (`Worker.Session.shutdown`): every request dropped, the worker
killed, the dispatcher waited for at most `waitMs`. -/
def Session.shutdown (s : Session) (waitMs : Nat := 2000) : App Unit := do
  let wake ← App.modifyGetRef s.state fun st => (st.wake, { st with closed := true, wake := none })
  Session.wakeUp wake
  if let some t ← App.getRef s.task then
    let deadline := (← App.monoMsNow) + waitMs
    repeat
      if (← App.hasFinished t) || (← App.monoMsNow) ≥ deadline then break
      App.sleep 2

/-! ## Save through the workers (task 13.14b)

`saveBuild` in the **document's** worker answers the update only; the viewer appends it to the
bytes it read (`bytes ++ update`: the C7 prefix by construction); a **fresh** worker, spawned
for that one request with no document, runs `strictCheck` on the result (`askFresh`). The
caller chooses how a reply is waited for (`await`: the Tk viewer keeps its window running). -/

/-- **Asks a fresh worker** `req` (task 13.14b; no document: the `strictCheck` of a Save's
output): spawned with the session's limits, font search and test stall, stopped after the
deadline (`Client.stopOverdue`), closed afterwards. -/
def Session.askFresh (s : Session) (req : Protocol.Request) : App Reply := do
  let stall ← App.getRef s.stall
  let stallOn ← App.getRef s.stallOn
  let c ← App.tryCatch (do
      let c ← spawn s.cfg.limits s.cfg.start stall stallOn
      pure (Except.ok c))
    fun e => pure (Except.error s!"cannot start the document worker: {e}")
  match c with
  | .error m => return .failed (.exited m)
  | .ok c =>
    let t0 ← App.monoNanosNow
    let stop (c : Client) : App Unit :=
      c.stopOverdue s!"{describeRequest req} (a fresh worker)" s.cfg.deadlineMs
    match ← c.request req s.cfg.deadlineMs stop with
    | .ok r =>
      let ns := (← App.monoNanosNow) - t0
      discard c.kill
      return .response r ns
    | .error e =>
      discard c.kill
      return .failed e

/-- `askFresh` on a dedicated task: the task of the reply (never blocks). -/
def Session.freshTask (s : Session) (req : Protocol.Request) : App (Task Reply) := do
  let t ← App.asTask (s.askFresh req) (dedicated := true)
  return t.map (sync := true) fun
    | .ok r => r
    | .error e => .failed (.exited s!"client error: {e}")

/-- **Step 1 of a Save** (task 13.14b): `saveBuild store date ivSeed` to the session's worker
for document `doc` (priority 0), its reply waited for with `await`; the update, or the refusal
or failure as text (`Reply.text`). -/
def Session.saveBuild (s : Session) (doc : Nat) (store : App.Marks.Store) (date : String)
    (ivSeed : ByteArray) (await : Task Reply → Effect.App Reply := fun t => App.wait t) :
    Effect.App (Except String SaveUpdate) := do
  let (_, t) ← s.submit doc (.saveBuild store date ivSeed) 0
  match ← await t with
  | .response (.saveUpdate update written gone) _ => return .ok { update, written, gone }
  | r => return .error (r.text s.cfg.deadlineMs)

/-- **Step 2 of a Save** (task 13.14b): `strictCheck out store written gone` in a fresh worker
(`freshTask`), waited for with `await`: the marks read back from `out`, or the refusal or
failure as text. -/
def Session.strictCheck (s : Session) (out : ByteArray) (store : App.Marks.Store)
    (written gone : List Nat) (await : Task Reply → Effect.App Reply := fun t => App.wait t) :
    Effect.App (Except String (List App.Marks.Mark)) := do
  let t ← s.freshTask (.strictCheck out store written gone)
  match ← await t with
  | .response (.checked got) _ => return .ok got
  | r => return .error (r.text s.cfg.deadlineMs)

end SafePdf.Shell.Worker.ClientApp
