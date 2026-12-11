import SafePdf.Shell.Effect
import SafePdf.Shell.Run.Read
import SafePdf.Shell.Run.Fonts
import SafePdf.Shell.App.Tcl
import Std.Time.DateTime.Timestamp

/-!
# The interpreter of `App` programs (task 17.3)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §1, §3, §4.

This is the **trusted residue** of the capability theorems: one `match` over `Op`
(`runPrim`), each case one `IO` primitive, and `Policy.check` (`SafePdf.Shell.Effect`)
applied before every case by `perform`. A refused operation never reaches `runPrim`: it raises
`Policy.refusalError` and is counted in the monitor (`Monitor.refusals`). The monitor state is
updated exactly as the model `App.Reach` updates it — `Monitor.after (.issue o)` atomically
with the check, `Monitor.after (.ret o r)` when the primitive returns — so the interpreter's
file log is the model's (`filesTouched_eq_fsOps`). Passive operations (`Op.passive`: refs,
tasks, clock, stdio, worker IPC, photos) skip the monitor unless the run records its trace
(`passive_transparent` shows the skip changes nothing).

The machine (`go`) runs a program with an explicit continuation stack (`Effect.Stack`, the
model's), so loops of any length run in constant native stack; it is a `partial def`, as Shell
code may be.

Toolkit and worker primitives that exist only in one executable (the Tk shim's externs, the
worker's sandbox externs) come in through `Backend`, which each executable's `main` fills in
(in a module named `SafePdf.Shell.Run.*`); `Backend.default` raises for them.
-/

namespace SafePdf.Shell.Run

open SafePdf SafePdf.Shell.Effect

/-- An error for a primitive this executable does not have. -/
def unavailable (what : String) : IO.Error :=
  .userError s!"{what} is not available in this executable"

/-- `IO.FS.Handle.mk path .readWrite` succeeds (it neither creates nor truncates): an existing
file this process may write; folders count as writable. The Tk backend uses Tcl's
`file writable` instead. -/
def defaultWritable (path : String) : IO Bool := do
  let fp : System.FilePath := path
  if ← fp.isDir then return true
  try
    discard <| IO.FS.Handle.mk fp .readWrite
    return true
  catch _ => return false

/-- The stdio configuration of a worker process (`Worker.workerStdio`). -/
abbrev workerStdio : IO.Process.StdioConfig :=
  { stdin := .piped, stdout := .piped, stderr := .null }

/-- A started worker. -/
structure WorkerProc where
  /-- The process. -/
  child : IO.Process.Child workerStdio
  /-- Its exit status once reaped. -/
  status : IO.Ref (Option UInt32)

/-- Whether the worker has exited (its status; reaps it). Never throws. -/
def WorkerProc.exited? (w : WorkerProc) : IO (Option UInt32) := do
  if let some s ← w.status.get then return some s
  match ← (try w.child.tryWait catch _ => pure none) with
  | some s => w.status.set (some s); return some s
  | none => return none

/-- Kill (unless exited) and reap (`Worker.Client.kill`). Never throws. -/
def WorkerProc.kill (w : WorkerProc) : IO (Option UInt32) := do
  if let some s ← w.exited? then return some s
  try w.child.kill catch _ => pure ()
  match ← (try some <$> w.child.wait catch _ => pure none) with
  | some s => w.status.set (some s); return some s
  | none => return none

/-- **The executable-specific primitives.** -/
structure Backend where
  /-- Load Tcl/Tk and register `::safepdf::emit` (`Shim.init`). -/
  uiInit : IO Unit := throw (unavailable "Tk")
  /-- Evaluate a Tcl script; throws on a Tcl error (`Shim.eval`). -/
  tclEval : String → IO String := fun _ => throw (unavailable "Tk")
  /-- `Shim.photoPut`. -/
  photoPut : String → UInt32 → UInt32 → ByteArray → IO Unit := fun _ _ _ _ =>
    throw (unavailable "Tk")
  /-- Install the `::safepdf::emit` handler (`Shim.setEmitHandler`). -/
  setEmitHandler : (Array String → IO Unit) → IO Unit := fun _ => throw (unavailable "Tk")
  /-- `Shim.mainLoop`. -/
  mainLoop : IO Unit := throw (unavailable "Tk")
  /-- `Shim.quit`. -/
  quit : IO Unit := throw (unavailable "Tk")
  /-- Run an open dialog; the chosen path, empty when cancelled. -/
  askOpen : DialogSpec → IO String := fun _ => throw (unavailable "a file dialog")
  /-- Run a save dialog; the chosen path, empty when cancelled. -/
  askSave : DialogSpec → IO String := fun _ => throw (unavailable "a file dialog")
  /-- Run a choice dialog; the chosen key. -/
  askChoice : ChoiceSpec → IO String := fun _ => throw (unavailable "a dialog")
  /-- Whether a path is writable. -/
  writable : String → IO Bool := defaultWritable
  /-- Copy the permissions of the first path onto the second (a temporary file) before an
  atomic write with `keepMode`. -/
  copyMode : String → System.FilePath → IO Unit := fun _ _ => pure ()
  /-- Our worker executable (`worker` next to this executable). -/
  workerExe : IO System.FilePath := do return (← IO.appDir) / "worker"
  /-- Stop a worker that missed its deadline after `waitedMs` ms on `what` (`Op.workerStopOverdue`,
  task 13.c7): the plain kill; the test executable's backend may send `SIGABRT` first and log
  the stop (`Smoke.stopOverdue`). -/
  stopOverdue : WorkerProc → String → Nat → IO (Option UInt32) := fun w _ _ => w.kill
  /-- The worker's environment size (`Sandbox.envCount`). -/
  envCount : IO Nat := throw (unavailable "the worker sandbox")
  /-- `Sandbox.fenceRaw`. -/
  fence : UInt64 → UInt32 → IO String := fun _ _ => throw (unavailable "the worker sandbox")
  /-- `Sandbox.confine`. -/
  confine : IO String := throw (unavailable "the worker sandbox")
  /-- `Sandbox.armCpu`. -/
  armCpu : IO Unit := throw (unavailable "the worker sandbox")
  /-- Standard input. -/
  stdin : IO IO.FS.Stream := IO.getStdin
  /-- Standard output. -/
  stdout : IO IO.FS.Stream := IO.getStdout
  /-- Standard error. -/
  stderr : IO IO.FS.Stream := IO.getStderr

/-- The backend without Tk and without the worker sandbox (the inspector). -/
def Backend.default : Backend := {}

/-- The interpreter's state: the monitor and, when recording, the trace (`Event.label`s). -/
structure RunState where
  /-- The monitor. -/
  mon : Monitor
  /-- The trace (only when recording). -/
  trace : Array String := #[]

/-- What a run carries. -/
structure Ctx where
  /-- The backend. -/
  backend : Backend
  /-- The monitor and trace. -/
  state : IO.Ref RunState
  /-- Whether every event is recorded (tests). -/
  record : Bool
  /-- The workers started. -/
  workers : IO.Ref (Array WorkerProc)

/-- Records `e` and applies it to the monitor. -/
def Ctx.commit (c : Ctx) (e : Event) : IO Unit :=
  c.state.modify fun s =>
    { mon := s.mon.after e, trace := if c.record then s.trace.push e.label else s.trace }

/-- The worker `w`. -/
def Ctx.worker (c : Ctx) (w : WorkerId) : IO WorkerProc := do
  match (← c.workers.get)[w.id]? with
  | some p => return p
  | none => throw (.userError s!"no worker {w.id}")

/-- The temporary name of an atomic write of `base` (`Save.tmpName`). -/
def tmpName (base : String) (stamp : Nat) : String :=
  s!".{String.ofList (cutBytes 100 base.toList)}.safepdf-{stamp}.tmp"
where
  /-- The longest prefix of `cs` of at most `n` UTF-8 bytes. -/
  cutBytes (n : Nat) : List Char → List Char
    | [] => []
    | c :: cs => if c.utf8Size ≤ n then c :: cutBytes (n - c.utf8Size) cs else []

#guard tmpName "a.pdf" 7 == ".a.pdf.safepdf-7.tmp"

/-- **Atomic write** (`Save.writeAtomic`): a new temporary file in the same folder, written,
closed, read back and compared, `prepare`d, renamed over `path`; removed on failure. -/
def writeAtomic (path : String) (bytes : ByteArray) (prepare : System.FilePath → IO Unit) :
    IO Unit := do
  let fp : System.FilePath := path
  let dir : System.FilePath := match fp.parent with
    | some d => if d.toString.isEmpty then "." else d
    | none => "."
  let base := fp.fileName.getD "document.pdf"
  let tmp := dir / tmpName base (← IO.monoNanosNow)
  try
    IO.FS.withFile tmp .writeNew fun h => do
      h.write bytes
      h.flush
    let back ← match ← Shell.Read.readFile tmp bytes.size .inputBytes with
      | .ok b => pure b
      | .error _ => pure ByteArray.empty
    if back.size != bytes.size || back.data != bytes.data then
      throw (IO.userError s!"the temporary file {tmp} does not read back as written")
    prepare tmp
    IO.FS.rename tmp fp
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

/-- Read exactly `n` bytes (fewer only at end of input); `presize`: one buffer of capacity `n`
(`Worker.readExactSized`), else grown with the data (`Worker.readExact`). -/
def readExact (s : IO.FS.Stream) (n : Nat) (presize : Bool) : IO ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity (if presize then n else min n (1 <<< 20))
  while buf.size < n do
    let chunk ← s.read (min (n - buf.size) (1 <<< 20)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

/-- `Save.freshSeed` with `n` bytes per source. -/
def freshBytes (n : Nat) : IO ByteArray := do
  let dev ← try
      some <$> IO.FS.withFile "/dev/urandom" .read fun h => h.read n.toUSize
    catch _ => pure none
  let rt ← try some <$> IO.getRandomBytes n.toUSize catch _ => pure none
  let parts := [dev, rt].filterMap fun o => o.filter (·.size == n)
  if parts.isEmpty then
    throw (IO.userError "no randomness from the operating system")
  return parts.foldl (· ++ ·) ByteArray.empty

mutual
/-- **The machine**: runs `p` with continuation `k` (the model's `Thread.Silent` steps and
`perform` for operations). -/
partial def go {α β : Type} (c : Ctx) (p : App α) (k : Stack α β) : IO β :=
  match p with
  | .bind m f => go c m (.bind f k)
  | .tryCatch m h => go c m (.handle h k)
  | .pure a => resume c a k
  | .throw e => unwind c e k
  | .op o => do
    match ← (try Except.ok <$> perform c o catch e => pure (Except.error e)) with
    | .ok a => resume c a k
    | .error e => unwind c e k

/-- A value meets the continuation. -/
partial def resume {α β : Type} (c : Ctx) (a : α) : Stack α β → IO β
  | .done => pure a
  | .bind f k => go c (f a) k
  | .handle _ k => resume c a k

/-- An error meets the continuation. -/
partial def unwind {α β : Type} (c : Ctx) (e : IO.Error) : Stack α β → IO β
  | .done => throw e
  | .bind _ k => unwind c e k
  | .handle h k => go c (h e) k

/-- **One operation through the monitor**: check (and `issue`) atomically, refuse without
running the primitive, else run it and record `ret`/`fail`. -/
partial def perform {α : Type} (c : Ctx) (o : Op α) : IO α := do
  if o.passive && !c.record then return ← runPrim c o
  let ok? ← c.state.modifyGet fun s =>
    match Policy.check s.mon o with
    | .allow =>
      let e := Event.issue o
      (none, { mon := s.mon.after e, trace := if c.record then s.trace.push e.label else s.trace })
    | .refuse why =>
      let e := Event.refuse o why
      (some why, { mon := s.mon.after e, trace := if c.record then s.trace.push e.label else s.trace })
  if let some why := ok? then throw (Policy.refusalError why)
  try
    let r ← runPrim c o
    c.commit (.ret o r)
    return r
  catch e =>
    c.commit (.fail o e)
    throw e

/-- **The primitives**: one `IO` primitive per operation. -/
partial def runPrim {α : Type} (c : Ctx) : Op α → IO α
  | .readFile g cap kind => Shell.Read.readFile g.path cap kind
  | .listDir g => do
    -- Task 14.22a: the regular files directly inside (`metadata` follows symbolic links; an
    -- entry whose metadata cannot be read is left out).
    let mut names : List String := []
    for e in ← System.FilePath.readDir g.path do
      let file ← try pure ((← e.path.metadata).type == .file) catch _ => pure false
      if file then names := e.fileName :: names
    return names.reverse
  | .readChild g name cap kind => Shell.Read.readFile (childPath g.path name) cap kind
  | .writeFile g b => IO.FS.writeBinFile g.path b
  | .writeFileAtomic g b keepMode resolve => do
    let path ← if resolve then
        try pure (← IO.FS.realPath g.path).toString catch _ => pure g.path
      else pure g.path
    writeAtomic path b fun tmp => if keepMode then c.backend.copyMode path tmp else pure ()
  | .createDirAll g => IO.FS.createDirAll g.path
  | .query .pathExists p => System.FilePath.pathExists p
  | .query .isDir p => System.FilePath.isDir p
  | .query .realPath p => return (← IO.FS.realPath p).toString
  | .query .writable p => c.backend.writable p
  | .query .size p => return (← System.FilePath.metadata p).byteSize.toNat
  | .startupFonts req => do
    if req.noSubst then return []
    let cfg ← Fonts.listVersions
      { home := req.home.map System.FilePath.mk, userDirs := req.userDirs }
    let fs ← Fonts.findFacesIn cfg
    return fs.map fun f => { face := f.face, path := f.path.toString, bytes := f.bytes,
                             index := f.index }
  | .cliGrant p out => return ⟨p, if out then .cliOutput else .cli⟩
  | .askOpen spec => do
    let p ← c.backend.askOpen spec
    return if p.isEmpty then none else some ⟨p, .openDialog⟩
  | .askSave spec => do
    let p ← c.backend.askSave spec
    return if p.isEmpty then none else some ⟨p, .saveDialog⟩
  | .askChoice spec _ => c.backend.askChoice spec
  | .uiInit => c.backend.uiInit
  | .tcl ws => c.backend.tclEval (App.Tcl.Script.render ⟨[App.Tcl.cmd ws]⟩)
  | .tclScript s => c.backend.tclEval s
  | .photoPut n w h rgba => c.backend.photoPut n w h rgba
  | .uiSetHandler h => c.backend.setEmitHandler fun args => do
    if c.record then c.commit (.callback args)
    go c (h args) .done
  | .uiMainLoop => c.backend.mainLoop
  | .uiQuit => c.backend.quit
  | .workerSpawn args => do
    let exe ← c.backend.workerExe
    let child ← IO.Process.spawn
      { toStdioConfig := workerStdio, cmd := exe.toString, args, cwd := some "/", env := #[],
        inheritEnv := false }
    let w : WorkerProc := { child, status := ← IO.mkRef none }
    c.workers.modifyGet fun ws => (⟨ws.size⟩, ws.push w)
  | .workerSend w b => do
    let p ← c.worker w
    p.child.stdin.write b
    p.child.stdin.flush
  | .workerRecv w n presize => do
    let p ← c.worker w
    readExact (IO.FS.Stream.ofHandle p.child.stdout) n presize
  | .workerPoll w => do (← c.worker w).exited?
  | .workerKill w => do (← c.worker w).kill
  | .workerStopOverdue w what ms => do c.backend.stopOverdue (← c.worker w) what ms
  | .workerFound => do
    let exe ← c.backend.workerExe
    return (exe.toString, ← exe.pathExists)
  | .readStdin n => do (← c.backend.stdin).read n.toUSize
  | .writeStdout b fl => do
    let s ← c.backend.stdout
    s.write b
    if fl then s.flush
  | .writeStderr b fl => do
    let s ← c.backend.stderr
    s.write b
    if fl then s.flush
  | .monoNanos => IO.monoNanosNow
  | .wallSeconds => return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  | .sleep ms => IO.sleep ms
  | .randomBytes n => freshBytes n
  | .getEnv k => IO.getEnv k.name
  | .exit code => do
    try (← c.backend.stdout).flush catch _ => pure ()
    try (← c.backend.stderr).flush catch _ => pure ()
    IO.Process.exit code
  | .endStartup => pure ()
  | .filesTouched => return (← c.state.get).mon.log
  | .selfEnvCount => c.backend.envCount
  | .selfFence m s => c.backend.fence m s
  | .selfConfine => c.backend.confine
  | .selfArmCpu => c.backend.armCpu
  | .newRef a => IO.mkRef a
  | .getRef r => r.get
  | .setRef r a => r.set a
  | .modifyGetRef r f => r.modifyGet f
  | .fork p dedicated =>
    IO.asTask (go c p .done) (if dedicated then .dedicated else .default)
  | .await t => IO.wait t
  | .awaitAny t ts => IO.waitAny (t :: ts) (by simp)
  | .poll t => IO.hasFinished t
  | .cancel t => IO.cancel t
  | @Op.newPromise _ _ => IO.Promise.new
  | .resolve p a => p.resolve a
end

/-- A fresh interpreter context. -/
def Ctx.new (backend : Backend) (cfg : MonitorConfig) (record : Bool := false) : IO Ctx := do
  return { backend, record, state := ← IO.mkRef { mon := Monitor.init cfg },
           workers := ← IO.mkRef #[] }

/-- Runs `p` in the context `c`. -/
def Ctx.run {α : Type} (c : Ctx) (p : App α) : IO α := go c p .done

/-- **Runs a program**: each executable's `main` is `Run.run backend cfg p`. -/
def run {α : Type} (backend : Backend) (cfg : MonitorConfig) (p : App α) : IO α := do
  (← Ctx.new backend cfg).run p

end SafePdf.Shell.Run
