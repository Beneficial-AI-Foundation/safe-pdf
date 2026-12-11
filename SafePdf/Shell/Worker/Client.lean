import SafePdf.Shell.Worker.Wire
import SafePdf.Shell.App.Budget

/-!
# Document worker client (task 12.2a)

Plan.md §6 Phase 12, "Restricted, stoppable document worker". Unverified shell code (`IO`):
start the `worker` executable (`SafePdf.Shell.Worker.Main`), exchange frames with it
(`SafePdf.Shell.Worker.Protocol`), and stop it.

* **Spawn** (`spawn`): `IO.Process.spawn` with piped stdin/stdout, stderr discarded, an
  **empty environment** (`inheritEnv := false`) and `/` as working directory, so the worker
  sees neither the user's environment (12.2b adds the sandbox) nor a meaningful relative path.
* **Request** (`request`): frame the request (`Protocol.frameRequest`: valid and within
  `Protocol.requestCap`, else `notEncodable` without sending), write it, then read one
  response frame (cap `Protocol.responseCap`: a longer header is refused before its payload
  is read) on a dedicated task. With a timeout, the caller polls the task every millisecond;
  when the deadline passes the worker is **killed** (which closes its stdout, so the reading
  task ends) and `timeout` is returned. A killed or crashed worker gives `exited`; the client
  must spawn a new one.
* **Kill** (`kill`): `SIGKILL` (Lean's `Child.kill`) and reap. Waiting on the reading task after a kill keeps the
  rule that no dedicated task outlives the call (the Lean runtime joins them at exit).
* **Save** (task 13.14b, `Session.saveBuild`, `Session.strictCheck`, `Session.saveBytes`):
  `saveBuild` in the document's worker answers the update, the caller appends it to the bytes
  it read, and a fresh worker (`askFresh`, no document) runs `strictCheck` on the result.
* **Signatures** (task 14.9, `Session.verifySigs`): `verifySigs anchors now` in the document's
  worker, the anchors and the time supplied by the shell; the outcome (`SigOutcome`) is the
  projected verdicts, "not verified" (no strict open) or a failure. Anchors beyond the limits
  (`Protocol.anchorsOk`) are refused without sending.

Since task 17.4b (Plan.md §6 "Phase 17 — Capability theorems") the Tk viewer uses the same
client as an `App` program (`SafePdf.Shell.Worker.ClientApp`, over `Op.worker*`); this `IO`
form stays for the macOS FFI (`Ffi.V2`), `worker-probe` and the worker tests, none of which is
a scanned executable. Its pure types (`ClientError`, `Reply`, `Queued`, `SessionState`,
`bestIndex`) are shared.
-/

namespace SafePdf.Shell.Worker

open SafePdf

/-- The stdio configuration of a worker process. -/
abbrev workerStdio : IO.Process.StdioConfig :=
  { stdin := .piped, stdout := .piped, stderr := .null }

/-- A running worker. -/
structure Client where
  /-- The process. -/
  child : IO.Process.Child workerStdio
  /-- The limits that set the frame caps (the worker uses `Limits.default`). -/
  limits : Limits
  /-- The exit status once the process has been reaped (a reaped child must not be waited on
  or signalled again: `waitpid` fails with `ECHILD`, and its process id may be reused). -/
  status : IO.Ref (Option UInt32)

/-- Why a request got no response. -/
inductive ClientError where
  /-- The request is not encodable (a number out of range) or above `requestCap`. -/
  | notEncodable
  /-- No response within the timeout: the worker was killed. -/
  | timeout
  /-- The worker is gone (its stdout ended, or writing to it failed). -/
  | exited (detail : String)
  /-- The response frame is above `responseCap` (its payload was not read). -/
  | tooLong (len : Nat)
  /-- The response frame does not decode. -/
  | badFrame (e : Protocol.DecodeError)
  deriving Repr

instance : ToString ClientError := ⟨fun e => reprStr e⟩

/-- **Start a worker** from the executable `exe` (an absolute path), always with an empty
environment (the worker refuses anything else, task 12.2b). Its configuration goes on the
command line (task 12.2d, `Protocol.StartConfig.toArgs`): `limits` and the font search of
`start` (its own `limits` field is replaced by `limits`). `env` carries test settings only:
`SAFEPDF_WORKER_TEST_STALL_MS=N` becomes the worker's `--test-stall-ms=N` flag and (tasks
13.14a/13.15) `SAFEPDF_WORKER_TEST_STALL_ON=NAMES` its `--test-stall-on=NAMES` flag
(`SafePdf.Shell.Worker.TestHooks`); other entries are ignored. -/
def spawn (exe : System.FilePath) (limits : Limits := {})
    (env : Array (String × Option String) := #[]) (start : Protocol.StartConfig := {}) :
    IO Client := do
  let stall := (env.findSome? fun (k, v) =>
    if k == "SAFEPDF_WORKER_TEST_STALL_MS" then v.bind String.toNat? else none).getD 0
  let on := env.findSome? fun (k, v) => if k == "SAFEPDF_WORKER_TEST_STALL_ON" then v else none
  let args := { start with limits, stallMs := stall }.toArgs ++
    (match on with | some s => #["--test-stall-on=" ++ s] | none => #[])
  let child ← IO.Process.spawn
    { toStdioConfig := workerStdio, cmd := exe.toString, args, cwd := some "/", env := #[],
      inheritEnv := false }
  return { child, limits, status := ← IO.mkRef none }

/-- **Whether the worker has exited** (its status, if so; reaps it). Never throws. -/
def Client.exited? (c : Client) : IO (Option UInt32) := do
  if let some s ← c.status.get then return some s
  match ← (try c.child.tryWait catch _ => pure none) with
  | some s => c.status.set (some s); return some s
  | none => return none

/-- **Kill** the worker (`SIGKILL`: Lean's `Child.kill`) and reap it, unless it has already exited (then it is
only reaped, so a reused process id is never signalled). Returns the exit status (`none` if
it could not be reaped). Never throws. -/
def Client.kill (c : Client) : IO (Option UInt32) := do
  if let some s ← c.exited? then return some s
  try c.child.kill catch _ => pure ()
  match ← (try some <$> c.child.wait catch _ => pure none) with
  | some s => c.status.set (some s); return some s
  | none => return none

/-- **Wait for the worker to exit** for at most `timeoutMs` milliseconds, then kill it.
Returns the exit status. -/
def Client.waitExit (c : Client) (timeoutMs : Nat := 5000) : IO (Option UInt32) := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if let some s ← c.exited? then return some s
    if (← IO.monoMsNow) ≥ deadline then break
    IO.sleep 1
  c.kill

/-- Read exactly `n` bytes from `s`, in chunks of at most 1 MiB; fewer only at end of input.
The buffer grows with the data actually received (no up-front allocation of `n` bytes). (Was
`Worker.Stream`, deleted in task 17.4b: the viewer's client is `Worker.ClientApp` now; this
`IO` client serves the macOS FFI, `worker-probe` and the worker tests.) -/
def readExact (s : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity (min n (1 <<< 20))
  while buf.size < n do
    let chunk ← s.read (min (n - buf.size) (1 <<< 20)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

/-- The largest response payload read into a buffer allocated at once (task 12.3b): an honest
page image at the viewer's pixel cap (`Budget.Ceilings.pagePixels`, 4 bytes per pixel) plus
1 MiB. A longer frame (up to the cap) grows with the data actually received (`readExact`), so
a worker announcing a long frame without sending it never makes the viewer allocate more. -/
def presizeMax : Nat := 4 * App.Budget.ceilings.pagePixels + (1 <<< 20)

/-- Read exactly `n` bytes from `s` into one buffer of capacity `n` (in chunks of at most
1 MiB; fewer only at end of input). Growing a buffer by appending (`readExact`) briefly holds
the old and the doubled one, up to three times the frame; this holds it once. -/
def readExactSized (s : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity n
  while buf.size < n do
    let chunk ← s.read (min (n - buf.size) (1 <<< 20)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

/-- `readFrame` with payloads up to `presizeMax` read by `readExactSized` (task 12.3b). -/
def readFrameSized (s : IO.FS.Stream) (cap : Nat) : IO Incoming := do
  let hdr ← readExact s 4
  if hdr.size == 0 then return .eof
  match Protocol.readHeader hdr 0 with
  | none => return .truncated hdr.size
  | some len =>
    if cap < len then return .tooLong len
    let body ← if len ≤ presizeMax then readExactSized s len else readExact s len
    if body.size < len then return .truncated (4 + body.size)
    return .frame body

/-- Read one response frame. -/
def Client.readResponse (c : Client) : IO (Except ClientError Protocol.Response) := do
  let s := IO.FS.Stream.ofHandle c.child.stdout
  match ← readFrameSized s (Protocol.responseCap c.limits) with
  | .eof => return .error (.exited "end of output")
  | .truncated n => return .error (.exited s!"end of output inside a frame ({n} bytes)")
  | .tooLong len => return .error (.tooLong len)
  | .frame payload =>
    match Protocol.decodeBody Protocol.response payload with
    | .ok r => return .ok r
    | .error e => return .error (.badFrame e)

/-- Send raw bytes (tests: malformed and oversized frames). -/
def Client.sendRaw (c : Client) (bytes : ByteArray) : IO (Except ClientError Unit) := do
  try
    c.child.stdin.write bytes
    c.child.stdin.flush
    return .ok ()
  catch e => return .error (.exited (toString e))

/-- Wait for a response, killing the worker after `timeoutMs` milliseconds (`none`: wait).
Task 13.c7: `stop` is how an overdue worker is stopped (default: `Client.kill`; `askFresh`
passes `Client.stopOverdue`). -/
def Client.awaitResponse (c : Client) (timeoutMs : Option Nat)
    (stop : Client → IO Unit := fun c => discard c.kill) :
    IO (Except ClientError Protocol.Response) := do
  match timeoutMs with
  | none => c.readResponse
  | some ms =>
    let task ← IO.asTask c.readResponse .dedicated
    let deadline := (← IO.monoMsNow) + ms
    repeat
      if ← IO.hasFinished task then break
      if (← IO.monoMsNow) ≥ deadline then
        stop c
        discard <| IO.wait task
        return .error .timeout
      IO.sleep 1
    match ← IO.wait task with
    | .ok r => return r
    | .error e => return .error (.exited (toString e))

/-- **Send a request and read its response**, with an optional timeout in milliseconds after
which the worker is killed (`stop`, see `Client.awaitResponse`). -/
def Client.request (c : Client) (req : Protocol.Request) (timeoutMs : Option Nat := none)
    (stop : Client → IO Unit := fun c => discard c.kill) :
    IO (Except ClientError Protocol.Response) := do
  match Protocol.frameRequest c.limits req with
  | none => return .error .notEncodable
  | some f =>
    match ← c.sendRaw f with
    | .error e => return .error e
    | .ok () => c.awaitResponse timeoutMs stop

/-- Ask the worker to quit and reap it (killing it if it does not answer within
`timeoutMs`). -/
def Client.close (c : Client) (timeoutMs : Nat := 5000) : IO Unit := do
  match ← c.request .quit (some timeoutMs) with
  | .ok _ => discard (c.waitExit timeoutMs)
  | .error _ => discard c.kill

/-! ## Sessions: one worker per open document, requests queued (task 12.2c)

A `Session` serves the GUI's requests for the open document through one worker process at a
time. The GUI thread only queues requests (`submit`), cancels them (`cancel`) and changes the
document (`setDoc`); every request is answered by a promise, so the GUI polls tasks as it did
for the render threads of task 8.8 and never waits on the worker's pipes. A **dispatcher**
(one dedicated task per session, `run`) owns the `Client`:

* **Queue.** It answers one request at a time, the lowest `prio` first (the viewer: 0 the
  current page or spread and the outline, 1 other pages in view and the prefetch, 2
  thumbnails), oldest first among equals. Requests cancelled by the GUI or made for another
  document are dropped unanswered (`Reply.cancelled`) when they come up.
* **One process per document.** The worker is spawned for the document of the request
  (`setDoc` id), with the document's bytes in an `openDoc` request; a worker of another
  document is killed first. After a kill or a crash the next request spawns a fresh one and
  sends the bytes again.
* **Deadline.** A request (or the `openDoc` of a spawn) not answered within
  `SessionConfig.deadlineMs` kills the worker and gets `failed .timeout`. The `openDoc` of a
  spawn is abandoned at once when the document changes (task 13.14b): its worker is killed and
  the request answered `cancelled`, so the next document does not wait for a stalled open.
* **Cancellation and preemption by kill.** The renderer is pure and cannot be interrupted, but
  the worker can be killed: a request in flight whose document changed (or the session closed)
  is killed at once; after `preemptMs`, one the GUI cancelled is killed (`cancelled`), and so is
  one that blocks a more urgent request — a lower `prio`, or a newer `prio` 0 one submitted at
  least `newerMs` later (the user moved on) — which then goes back into the queue with `prio`
  at least 1 (answered later, from scratch).
* **Idle.** With nothing queued it waits on a promise that `submit`, `setDoc` and `shutdown`
  resolve; a worker whose document is no longer open is killed then.

The state shared by both threads is one `IO.Ref` changed only by atomic `modifyGet`/`modify`.
-/

/-- What a request submitted to a `Session` gets back. -/
inductive Reply where
  /-- The worker's response and the time from sending the request to reading it (ns). -/
  | response (r : Protocol.Response) (ns : Nat)
  /-- No response: `timeout` (the worker was killed after the deadline), the worker exited,
  sent a bad frame or could not open the document. -/
  | failed (e : ClientError)
  /-- Cancelled or superseded before it was answered (the GUI shows nothing for it). -/
  | cancelled

instance : Nonempty Reply := ⟨.cancelled⟩

/-- A request waiting in a session's queue (or being answered). -/
structure Queued where
  /-- Session-wide request number (`Session.cancel`). -/
  id : Nat
  /-- The document it is for (`Session.setDoc` id). -/
  doc : Nat
  /-- The request. -/
  req : Protocol.Request
  /-- Priority, 0 most urgent. -/
  prio : Nat
  /-- When it was submitted (`IO.monoMsNow`). -/
  submitted : Nat
  /-- Resolved with the reply. -/
  promise : IO.Promise Reply

/-- The state a session's GUI side and dispatcher share. -/
structure SessionState where
  /-- The open document: id, bytes and whether the repair path is allowed (`none`: none). -/
  doc : Option (Nat × ByteArray × Bool) := none
  /-- Requests not answered yet, besides the one in flight. -/
  queue : Array Queued := #[]
  /-- Ids the GUI cancelled (cleared when the dispatcher takes the next request). -/
  cancelled : List Nat := []
  /-- The next request id. -/
  nextId : Nat := 0
  /-- Resolved to wake the idle dispatcher. -/
  wake : Option (IO.Promise Unit) := none
  /-- `shutdown` was called. -/
  closed : Bool := false
  /-- Workers spawned so far. -/
  spawns : Nat := 0
  /-- Requests that hit the deadline. -/
  timeouts : Nat := 0
  /-- Requests stopped by a kill (cancelled or preempted). -/
  kills : Nat := 0

/-- How a session runs its workers. -/
structure SessionConfig where
  /-- The worker executable (absolute path). -/
  exe : System.FilePath
  /-- Frame caps, and the limits the worker parses and renders with (`--limits=`). -/
  limits : Limits := {}
  /-- The worker's font search (task 12.2d; its `limits` field is ignored). -/
  start : Protocol.StartConfig := {}
  /-- A request (or the open of a spawned worker) not answered within this many ms kills the
  worker. -/
  deadlineMs : Nat := 20000
  /-- A request in flight is killed for a cancellation or a more urgent request only after it
  ran this many ms (a respawn costs about as much as a short render). -/
  preemptMs : Nat := 250
  /-- A `prio` 0 request preempts a `prio` 0 request in flight only when submitted this many ms
  after it (pages of one spread are submitted together). -/
  newerMs : Nat := 100
  /-- Task 13.c7, diagnostics (the viewer's smoke mode under `scripts/sanitize.sh`; 0
  everywhere else): a worker stopped because it missed the deadline first gets `SIGABRT` and
  up to this many ms to end — the sanitizer build's handler writes the stuck thread's stack
  into the worker's sanitizer log — and only then `SIGKILL` (`Client.stopOverdue`). 0: the
  plain kill. -/
  abortFirstMs : Nat := 0
  /-- Task 13.c7, diagnostics (the viewer's smoke mode): one line on stderr for every worker
  stopped because it missed the deadline — the request outstanding, its document, priority and
  wait, the worker's process id and whether it was still running (`Client.stopOverdue`). -/
  logStops : Bool := false

/-- A short description of a request (task 13.c7, the diagnostics of `Client.stopOverdue`):
its kind and small arguments, never document content. -/
def describeRequest : Protocol.Request → String
  | .openDoc b r => s!"openDoc ({b.size} bytes, repair {r})"
  | .info => "info"
  | .pageInfo p => s!"pageInfo page {p}"
  | .render p z r oc =>
    s!"render page {p} zoom {z.num}/{z.den} rotation {r}{if oc.isSome then " with a layers state" else ""}"
  | .text p a => s!"text page {p} annotations {a}"
  | .outline => "outline"
  | .links p => s!"links page {p}"
  | .quit => "quit"
  | .pageIndex p _ => s!"pageIndex page {p}"
  | .viewLinks p => s!"viewLinks page {p}"
  | .docFacts => "docFacts"
  | .attachment i => s!"attachment {i}"
  | .saveBuild st _ _ => s!"saveBuild ({st.marks.size} marks)"
  | .strictCheck b _ w g => s!"strictCheck ({b.size} bytes, {w.length} written, {g.length} gone)"
  | .preview st _ => s!"preview ({st.marks.size} marks)"
  | .verifySigs as now => s!"verifySigs ({as.length} anchors, time {now})"

#guard describeRequest (.render 2 (3 / 2) 1 none) == "render page 2 zoom 3/2 rotation 1"
#guard describeRequest (.verifySigs [.empty] 5) == "verifySigs (1 anchors, time 5)"

/-- Sends signal `sig` (a name, e.g. `ABRT`) to the worker through the system's `kill` command
(task 13.c7: Lean's `Child.kill` sends only `SIGKILL`), unless it has exited (a reaped
process id is never signalled). Whether `kill` succeeded. Never throws. -/
def Client.signal (c : Client) (sig : String) : IO Bool := do
  if (← c.exited?).isSome then return false
  try
    let o ← IO.Process.output { cmd := "kill", args := #[s!"-{sig}", toString c.child.pid] }
    return o.exitCode == 0
  catch _ => return false

/-- What Linux's `/proc` shows of process `pid` (task 13.c7, the diagnostics of
`Client.stopOverdue`): its command name and state from `stat` (the name is the parent's until
the child runs `exec`, so a spawned child that never became the worker shows the viewer's), the
kernel function it sleeps in (`wchan`), its thread count (`status`) and its current system call
(`syscall`; only readable while the process is still dumpable, i.e. before the worker confines
itself). Fields that cannot be read are left out; empty without `/proc` (macOS). -/
def procInfo (pid : UInt32) : IO String := do
  let rd (f : String) : IO (Option String) := do
    try some <$> IO.FS.readFile s!"/proc/{pid}/{f}" catch _ => pure none
  let mut parts : Array String := #[]
  if let some st ← rd "stat" then
    match st.trimAscii.toString.splitOn " " with
    | _ :: comm :: state :: _ => parts := parts.push s!"name {comm} state {state}"
    | _ => pure ()
  if let some w ← rd "wchan" then parts := parts.push s!"wchan {w.trimAscii.toString}"
  if let some st ← rd "status" then
    if let some l := (st.splitOn "\n").find? (·.startsWith "Threads:") then
      parts := parts.push s!"threads {(l.drop 8).trimAscii.toString}"
  if let some sc ← rd "syscall" then
    parts := parts.push s!"syscall {" ".intercalate ((sc.trimAscii.toString.splitOn " ").take 3)}"
  return ", ".intercalate parts.toList

/-- **Stops a worker that missed its deadline** (task 13.c7) after `waitedMs` ms on `what`:
with `cfg.abortFirstMs > 0` (the sanitizer build's diagnostics) `SIGABRT` first, up to
`abortFirstMs` ms for the worker to end; then (and otherwise only) the plain kill (`SIGKILL`),
which reaps it. With `cfg.logStops`, one line on stderr: the worker's process id (its
sanitizer log is `worker.<pid>.log`), `what`, whether it was still running (a worker that had
already exited without its output ending would be a client-side fault) and how it ended. -/
def Client.stopOverdue (c : Client) (cfg : SessionConfig) (what : String) (waitedMs : Nat) :
    IO Unit := do
  let pid := c.child.pid
  let before ← c.exited?
  let proc ← if cfg.logStops && before.isNone then procInfo pid else pure ""
  let mut how := "killed"
  if before.isNone && cfg.abortFirstMs > 0 then
    if ← c.signal "ABRT" then
      let deadline := (← IO.monoMsNow) + cfg.abortFirstMs
      while (← c.exited?).isNone && (← IO.monoMsNow) < deadline do IO.sleep 5
      if (← c.exited?).isNone then
        how := s!"SIGABRT, still running after {cfg.abortFirstMs} ms, SIGKILL"
      else how := "SIGABRT"
    else how := "killed (kill -ABRT failed)"
  let status ← c.kill
  if cfg.logStops then
    let state := match before with
      | some s => s!"had already exited (status {s}) but its output had not ended"
      | none => "was running"
    let proc := if proc.isEmpty then "" else s!" (/proc: {proc})"
    IO.eprintln s!"safe-pdf worker client: worker {pid} missed the deadline: no answer within \
      {waitedMs} ms to {what}; it {state}{proc}; stopped: {how}; exit status {status}"

/-- A worker session (see the section doc). -/
structure Session where
  /-- Configuration. -/
  cfg : SessionConfig
  /-- Shared state. -/
  state : IO.Ref SessionState
  /-- The running worker and its document id (dispatcher only). -/
  client : IO.Ref (Option (Client × Nat))
  /-- Environment of the workers spawned next (test hooks only; empty otherwise). -/
  env : IO.Ref (Array (String × Option String))
  /-- The dispatcher task. -/
  task : IO.Ref (Option (Task (Except IO.Error Unit)))

/-- Index of the request to answer next: lowest `prio`, then lowest id. -/
def bestIndex (qs : Array Queued) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat × Nat) := none
  let mut i := 0
  for q in qs do
    match best with
    | some (p, d, _) => if q.prio < p || (q.prio == p && q.id < d) then best := some (q.prio, q.id, i)
    | none => best := some (q.prio, q.id, i)
    i := i + 1
  return best.map (·.2.2)

/-- Takes the next request off the queue (and the document), dropping cancelled ones and those
for another document; with none left, records `w` as the wake-up promise. -/
def Session.next (s : Session) (w : IO.Promise Unit) :
    IO (Option (Queued × (Nat × ByteArray × Bool))) := do
  let (dropped, pick) ← s.state.modifyGet fun st =>
    let cur := st.doc.map (·.1)
    let (dead, live) := st.queue.partition fun q =>
      st.closed || st.cancelled.contains q.id || cur != some q.doc
    match (bestIndex live).bind (fun i => (live[i]?).map (i, ·)), st.doc with
    | some (i, q), some d =>
      ((dead, some (q, d)), { st with queue := live.eraseIdxIfInBounds i, cancelled := [] })
    | _, _ => ((dead, none), { st with queue := live, cancelled := [], wake := some w })
  for q in dropped do q.promise.resolve .cancelled
  return pick

/-- Why a request in flight is stopped. -/
inductive Abort where
  /-- Its document is no longer open, or the session closed. -/
  | stop
  /-- The GUI cancelled it. -/
  | cancel
  /-- A more urgent request waits. -/
  | preempt

/-- Whether the request `q`, in flight for `elapsed` ms, must be stopped. -/
def Session.abortCheck (s : Session) (q : Queued) (elapsed : Nat) : IO (Option Abort) := do
  let st ← s.state.get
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
def Session.dropClient (s : Session) : IO Unit := do
  if let some (c, _) ← s.client.get then discard c.kill
  s.client.set none

/-- The worker for document `d`: the running one when it serves `d` and is alive, else a new
one (spawned with `env`, opened with `d`'s bytes within the deadline). Task 13.14b: the wait
for the `openDoc` answer ends as soon as `d` is no longer the session's document (another
`setDoc`, or `shutdown`): the half-opened worker is killed at once (`exited "superseded"`), so
opening another file while an open is stalled no longer waits up to the deadline. -/
def Session.ensureClient (s : Session) (d : Nat × ByteArray × Bool) (forWhat : String := "") :
    IO (Except ClientError Client) := do
  if let some (c, id) ← s.client.get then
    if id == d.1 && (← c.exited?).isNone then return .ok c
    s.dropClient
  let env ← s.env.get
  let r ← try
      let c ← spawn s.cfg.exe s.cfg.limits env s.cfg.start
      pure (Except.ok c)
    catch e => pure (Except.error s!"cannot start the document worker: {e}")
  match r with
  | .error m => return .error (.exited m)
  | .ok c =>
    s.state.modify fun st => { st with spawns := st.spawns + 1 }
    let some f := Protocol.frameRequest c.limits (.openDoc d.2.1 d.2.2)
      | discard c.kill; return .error .notEncodable
    if let .error e ← c.sendRaw f then
      discard c.kill
      return .error e
    let task ← IO.asTask c.readResponse .dedicated
    let start ← IO.monoMsNow
    let mut stop : Option ClientError := none
    repeat
      if ← IO.hasFinished task then break
      if (← IO.monoMsNow) - start ≥ s.cfg.deadlineMs then
        stop := some .timeout
        break
      let st ← s.state.get
      if st.closed || st.doc.map (·.1) != some d.1 then
        stop := some (.exited "superseded")
        break
      IO.sleep 1
    if let some e := stop then
      if let .timeout := e then
        -- Task 13.c7: the diagnostics of an overdue open.
        let st ← s.state.get
        c.stopOverdue s.cfg s!"the openDoc ({d.2.1.size} bytes) of document {d.1} in a newly \
          spawned worker{forWhat} (session: {st.spawns} spawns, {st.timeouts} timeouts, \
          {st.kills} kills, {st.queue.size} queued)" ((← IO.monoMsNow) - start)
      else discard c.kill
      discard <| IO.wait task
      if let .timeout := e then s.state.modify fun st => { st with timeouts := st.timeouts + 1 }
      return .error e
    let reply ← match ← IO.wait task with
      | .ok r => pure r
      | .error e => pure (.error (.exited (toString e)))
    match reply with
    | .ok (.docInfo ..) =>
      s.client.set (some (c, d.1))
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

/-- Answers `q` for document `d` (see the section doc: deadline, cancellation, preemption). -/
def Session.serve (s : Session) (q : Queued) (d : Nat × ByteArray × Bool) : IO Unit := do
  match ← s.ensureClient d s!", for {describeRequest q.req} (request {q.id})" with
  | .error e =>
    -- Task 13.14b: an open abandoned for another document answers nothing.
    let st ← s.state.get
    if st.closed || st.doc.map (·.1) != some q.doc then q.promise.resolve .cancelled
    else q.promise.resolve (.failed e)
  | .ok c =>
    match Protocol.frameRequest c.limits q.req with
    | none => q.promise.resolve (.failed .notEncodable)
    | some f =>
      let t0 ← IO.monoNanosNow
      match ← c.sendRaw f with
      | .error e =>
        s.dropClient
        q.promise.resolve (.failed e)
      | .ok () =>
        let task ← IO.asTask c.readResponse .dedicated
        let start ← IO.monoMsNow
        let mut abort : Option Abort := none
        let mut timedOut := false
        repeat
          if ← IO.hasFinished task then break
          let el := (← IO.monoMsNow) - start
          if el ≥ s.cfg.deadlineMs then
            timedOut := true
            break
          if let some a ← s.abortCheck q el then
            abort := some a
            break
          IO.sleep 1
        if timedOut || abort.isSome then
          if timedOut then
            -- Task 13.c7: the diagnostics of an overdue request.
            let st ← s.state.get
            c.stopOverdue s.cfg s!"{describeRequest q.req} (request {q.id}, document {q.doc}, \
              priority {q.prio}, queued {start - q.submitted} ms before it was sent; session: \
              {st.spawns} spawns, {st.timeouts} timeouts, {st.kills} kills, {st.queue.size} \
              queued)" ((← IO.monoMsNow) - start)
            s.client.set none
          else s.dropClient
          discard <| IO.wait task
          if timedOut then
            s.state.modify fun st => { st with timeouts := st.timeouts + 1 }
            q.promise.resolve (.failed .timeout)
          else
            s.state.modify fun st => { st with kills := st.kills + 1 }
            match abort with
            | some .preempt =>
              s.state.modify fun st => { st with queue := st.queue.push { q with prio := max 1 q.prio } }
            | _ => q.promise.resolve .cancelled
        else
          let ns := (← IO.monoNanosNow) - t0
          match ← IO.wait task with
          | .ok (.ok r) => q.promise.resolve (.response r ns)
          | .ok (.error e) =>
            s.dropClient
            q.promise.resolve (.failed e)
          | .error e =>
            s.dropClient
            q.promise.resolve (.failed (.exited (toString e)))

/-- The dispatcher loop (a dedicated task per session, started by `Session.start`). -/
def Session.run (s : Session) : IO Unit := do
  repeat
    let w ← IO.Promise.new
    match ← s.next w with
    | some (q, d) =>
      try s.serve q d
      catch e =>
        s.dropClient
        q.promise.resolve (.failed (.exited s!"client error: {e}"))
    | none =>
      let st ← s.state.get
      if let some (_, id) ← s.client.get then
        if st.closed || st.doc.map (·.1) != some id then s.dropClient
      if st.closed then return
      discard <| IO.wait w.result?

/-- **Starts a session** (no worker yet: the first request spawns it). -/
def Session.start (cfg : SessionConfig) : IO Session := do
  let s : Session := { cfg, state := ← IO.mkRef {}, client := ← IO.mkRef none,
                       env := ← IO.mkRef #[], task := ← IO.mkRef none }
  let t ← IO.asTask s.run .dedicated
  s.task.set (some t)
  return s

/-- Wakes the dispatcher if it is idle. -/
def Session.wakeUp (w : Option (IO.Promise Unit)) : IO Unit := do
  if let some p := w then p.resolve ()

/-- **Queues** `req` for document `doc` with priority `prio`; returns its id and the task of
its reply (never blocks; `cancelled` at once after `shutdown`). -/
def Session.submit (s : Session) (doc : Nat) (req : Protocol.Request) (prio : Nat) :
    IO (Nat × Task Reply) := do
  let p ← IO.Promise.new
  let now ← IO.monoMsNow
  let (id, closed, wake) ← s.state.modifyGet fun st =>
    let q : Queued := { id := st.nextId, doc, req, prio, submitted := now, promise := p }
    if st.closed then ((st.nextId, true, none), { st with nextId := st.nextId + 1 })
    else ((st.nextId, false, st.wake),
      { st with queue := st.queue.push q, nextId := st.nextId + 1, wake := none })
  if closed then p.resolve .cancelled
  Session.wakeUp wake
  return (id, p.resultD .cancelled)

/-- **Cancels** request `id`: dropped if still queued, killed after `preemptMs` if in flight. -/
def Session.cancel (s : Session) (id : Nat) : IO Unit :=
  s.state.modify fun st =>
    if st.cancelled.contains id then st else { st with cancelled := id :: st.cancelled }

/-- **Raises** queued request `id` to priority `prio` when that is more urgent, as if submitted
now (a page asked for as a neighbour becomes the current page: it may then preempt). -/
def Session.raise (s : Session) (id prio : Nat) : IO Unit := do
  let now ← IO.monoMsNow
  s.state.modify fun st =>
    { st with queue := st.queue.map fun q =>
        if q.id == id && prio < q.prio then { q with prio, submitted := now } else q }

/-- **Sets the open document** (`none`: no document): its id, bytes and whether the repair path
is allowed. Requests for the previous one are dropped; its worker is killed. -/
def Session.setDoc (s : Session) (doc : Option (Nat × ByteArray × Bool)) : IO Unit := do
  let wake ← s.state.modifyGet fun st => (st.wake, { st with doc, wake := none })
  Session.wakeUp wake

/-- Sets the environment of the workers spawned from now on (test hooks). -/
def Session.setEnv (s : Session) (env : Array (String × Option String)) : IO Unit :=
  s.env.set env

/-- **Closes** the session: every request is dropped, the worker killed, and the dispatcher
ends (waited for at most `waitMs`). -/
def Session.shutdown (s : Session) (waitMs : Nat := 2000) : IO Unit := do
  let wake ← s.state.modifyGet fun st => (st.wake, { st with closed := true, wake := none })
  Session.wakeUp wake
  if let some t ← s.task.get then
    let deadline := (← IO.monoMsNow) + waitMs
    while !(← IO.hasFinished t) && (← IO.monoMsNow) < deadline do IO.sleep 2

/-! ## Save through the workers (task 13.14b)

The GUI's Save (the Tk viewer, bib-lean's probe and self-test; the macOS shell has its own copy
in `Shell.FfiMarks`): `saveBuild` in the **document's** worker answers the update only; the GUI
appends it to the bytes it read (`bytes ++ update`: the C7 prefix by construction); a **fresh**
worker, spawned for that one request with no document, runs `strictCheck` on the result. The
caller chooses how a reply is waited for (`await`: the Tk viewer keeps its window running). -/

/-- The text of an error `e` of the client. -/
def ClientError.text : ClientError → String
  | .notEncodable => "the request does not fit the protocol"
  | .timeout => "no answer in time"
  | .exited d => d
  | .tooLong n => s!"its answer of {n} bytes is above the cap"
  | .badFrame _ => "its answer does not decode"

/-- **The text of a reply that is not the expected answer** (deadline `deadlineMs`): the
worker's own message for an error answer (`Save.build`'s refusal), the deadline, a stopped
worker, a cancellation. -/
def Reply.text (deadlineMs : Nat) : Reply → String
  | .cancelled => "the request was cancelled (the document was closed)"
  | .failed .timeout =>
    let d := if deadlineMs % 1000 == 0 then s!"{deadlineMs / 1000} s" else s!"{deadlineMs} ms"
    s!"the document took too long (no answer within {d}; its worker was stopped)"
  | .failed e => s!"the document worker stopped: {e.text}"
  | .response (.error _ msg) _ => msg
  | .response _ _ => "the document worker answered with another message"

#guard Reply.text 4000 (.failed .timeout) ==
  "the document took too long (no answer within 4 s; its worker was stopped)"
#guard Reply.text 700 (.response (.error .pageFailed "no") 0) == "no"

/-- **Asks a fresh worker** `req` (task 13.14b; no document: the `strictCheck` of a Save's
output): spawned with `cfg`'s executable, limits and font search and the test settings `env`,
killed after `cfg.deadlineMs`, closed afterwards. Blocks the calling thread. -/
def askFresh (cfg : SessionConfig) (env : Array (String × Option String))
    (req : Protocol.Request) : IO Reply := do
  let c ← try
      let c ← spawn cfg.exe cfg.limits env cfg.start
      pure (Except.ok c)
    catch e => pure (Except.error s!"cannot start the document worker: {e}")
  match c with
  | .error m => return .failed (.exited m)
  | .ok c =>
    let t0 ← IO.monoNanosNow
    let stop (c : Client) : IO Unit :=
      c.stopOverdue cfg s!"{describeRequest req} (a fresh worker)" cfg.deadlineMs
    match ← c.request req (some cfg.deadlineMs) stop with
    | .ok r =>
      let ns := (← IO.monoNanosNow) - t0
      c.close
      return .response r ns
    | .error e =>
      discard c.kill
      return .failed e

/-- `askFresh` with the session's configuration and test settings, on a dedicated thread: the
task of the reply (never blocks). -/
def Session.freshTask (s : Session) (req : Protocol.Request) : IO (Task Reply) := do
  let env ← s.env.get
  let t ← IO.asTask (askFresh s.cfg env req) .dedicated
  return t.map (sync := true) fun
    | .ok r => r
    | .error e => .failed (.exited s!"client error: {e}")

/-- What `saveBuild` answered (task 13.14b): the update to append to the document's bytes and
the ids the plan wrote and deleted (their count is the marks written or deleted). -/
structure SaveUpdate where
  /-- The bytes after the original ones (empty: nothing to write). -/
  update : ByteArray
  /-- The ids the plan wrote. -/
  written : List Nat
  /-- The saved ids the plan deleted. -/
  gone : List Nat

/-- **Step 1 of a Save** (task 13.14b): `saveBuild store date ivSeed` to the session's worker
for document `doc` (priority 0), its reply waited for with `await`; the update, or the refusal
or failure as text (`Reply.text`). -/
def Session.saveBuild (s : Session) (doc : Nat) (store : App.Marks.Store) (date : String)
    (ivSeed : ByteArray) (await : Task Reply → IO Reply := fun t => IO.wait t) :
    IO (Except String SaveUpdate) := do
  let (_, t) ← s.submit doc (.saveBuild store date ivSeed) 0
  match ← await t with
  | .response (.saveUpdate update written gone) _ => return .ok { update, written, gone }
  | r => return .error (r.text s.cfg.deadlineMs)

/-- **Step 2 of a Save** (task 13.14b): `strictCheck out store written gone` in a fresh worker
(`freshTask`), waited for with `await`: the marks read back from `out`, or the refusal or
failure as text. -/
def Session.strictCheck (s : Session) (out : ByteArray) (store : App.Marks.Store)
    (written gone : List Nat) (await : Task Reply → IO Reply := fun t => IO.wait t) :
    IO (Except String (List App.Marks.Mark)) := do
  let t ← s.freshTask (.strictCheck out store written gone)
  match ← await t with
  | .response (.checked got) _ => return .ok got
  | r => return .error (r.text s.cfg.deadlineMs)

/-- **A whole Save in memory** (task 13.14b; bib-lean's probe and self-test): `saveBuild` for
document `doc`, `bytes ++ update`, `strictCheck` of it in a fresh worker: the checked bytes, the
marks read back and the number of marks written or deleted — `Save.build`'s result, made by the
workers. -/
def Session.saveBytes (s : Session) (doc : Nat) (bytes : ByteArray) (store : App.Marks.Store)
    (date : String) (ivSeed : ByteArray) :
    IO (Except String (ByteArray × List App.Marks.Mark × Nat)) := do
  match ← s.saveBuild doc store date ivSeed with
  | .error e => return .error e
  | .ok u =>
    let out := bytes ++ u.update
    match ← s.strictCheck out store u.written u.gone with
    | .error e => return .error e
    | .ok got => return .ok (out, got, u.written.length + u.gone.length)

/-! ## Signature verification through the worker (task 14.9)

The shells verify the signatures of the open document in its worker (`verifySigs`): the anchors
(the user's anchor directory or Keychain export, read by the shell) and the time (the shell's
clock) go with the request, and the answer is the projected verdicts (`Protocol.WireVerdict`) or
"not verified". The release GUIs never call `Api.verifySignatures` themselves (the reach guard:
it opens the document). -/

/-- **What a signature verification gave the shell** (task 14.9). -/
inductive SigOutcome where
  /-- The verdict of each signature field (empty: the document has none). -/
  | verdicts (vs : List Protocol.WireVerdict)
  /-- **No verdict**: the document does not open strictly; the shells show "not verified"
  (`why`: the error's text). -/
  | notVerified (why : String)
  /-- The request failed (anchors beyond the limits, the worker stopped, a timeout, another
  answer): the shells show the text, and no verdict. -/
  | failed (why : String)
  deriving Inhabited

/-- The outcome of a `verifySigs` reply (deadline `deadlineMs` for the failure's text). -/
def SigOutcome.ofReply (deadlineMs : Nat) : Reply → SigOutcome
  | .response (.sigVerdicts vs) _ => .verdicts vs
  | .response (.sigNotVerified w) _ => .notVerified w
  | r => .failed (r.text deadlineMs)

#guard match SigOutcome.ofReply 1000 (.response (.sigNotVerified "x") 0) with
  | .notVerified "x" => true
  | _ => false
#guard match SigOutcome.ofReply 1000 (.response (.error .pageFailed "too many") 0) with
  | .failed "too many" => true
  | _ => false

/-- **Verify the signatures** of document `doc` in the session's worker (task 14.9) with the
trust anchors `anchors` (DER) at `now` (seconds since the Unix epoch), priority `prio`, its reply
waited for with `await`. Anchors beyond the session's limits (`Protocol.anchorsOk`) are refused
here, without sending. -/
def Session.verifySigs (s : Session) (doc : Nat) (anchors : List ByteArray) (now : Int)
    (prio : Nat := 1) (await : Task Reply → IO Reply := fun t => IO.wait t) : IO SigOutcome := do
  if !Protocol.anchorsOk s.cfg.limits anchors then
    return .failed (Protocol.anchorsRefusal s.cfg.limits anchors)
  let (_, t) ← s.submit doc (.verifySigs anchors now) prio
  return SigOutcome.ofReply s.cfg.deadlineMs (← await t)

end SafePdf.Shell.Worker
