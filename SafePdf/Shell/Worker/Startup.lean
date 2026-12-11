import SafePdf.Shell.Worker.Serve

/-!
# The document worker as an `App` program: startup, then the serve loop (task 17.2)

Plan.md §6 "Phase 17 — Capability theorems" (and §6 Phase 12, "Restricted, stoppable document
worker", tasks 12.2b, 12.2d, 12.3, 12.c1). The whole worker is the value `program args`; the
executable's `main` (`SafePdf.Shell.Worker.Main`) only hands it to the interpreter with the
worker's backend (`SafePdf.Shell.Run.Worker.backend`).

**The startup** (`startup`), before the first request is read, in this order:
1. `Op.selfEnvCount`: the environment must be empty (else exit 3);
2. `Op.startupFonts`: the substitute fonts, every file read in full — the **named exception**
   of Decisions 17.1 §9: the only file reads of the worker, allowed by the reference monitor
   only during startup, i.e. before `selfConfine` (`fs_ops_user_justified`);
3. `Op.selfFence`: the resource fences of the flags `--mem-limit-mib=` / `--cpu-limit-s=`;
4. `Op.selfConfine`: seatbelt / seccomp; it ends the startup phase in the monitor.
A fence or confinement failure exits 4; an argument the worker does not understand exits 5
before anything else. Then one line on stderr names the confinement and fences (task 12.c1),
and the serve loop (`Serve.serve`) runs; `Serve.worker_ops_stdio_only` proves that every
operation it can issue has capability `stdio`, `clock` or `lifecycle`.

`startup start false` is the test-only probe's unconfined control mode (no environment check,
fences or confinement).
-/

namespace SafePdf.Shell.Worker.Startup

open SafePdf SafePdf.Core SafePdf.Shell.Effect SafePdf.Shell.Worker

/-- What the worker holds after startup. -/
structure Prepared where
  /-- The substitute faces, read before confinement. -/
  faces : List Fonts.Found
  /-- The substitute-font table of `faces`. -/
  subst : Raster.Subst.SubstFonts
  /-- How the process is confined (`none`: not confined; only the probe's control mode). -/
  mechanism : Option String
  /-- The resource fences installed (task 12.3; `none` in the probe's control mode). -/
  fences : Option String := none

/-- Why startup failed, with the worker's exit status. -/
inductive Failure where
  /-- The environment has `n` entries (exit 3). -/
  | environment (n : Nat)
  /-- Confinement could not be installed (exit 4). -/
  | confinement (msg : String)

/-- The exit status of a startup failure. -/
def Failure.exitCode : Failure → UInt8
  | .environment _ => 3
  | .confinement _ => 4

/-- A one-line message for stderr. -/
def Failure.message : Failure → String
  | .environment n => s!"safe-pdf worker: refusing to serve: the environment has {n} \
      entries (start the worker with an empty environment)"
  | .confinement m => s!"safe-pdf worker: refusing to serve unconfined: {m}"

/-- The substitute-font search of a startup configuration (task 12.2d flags). -/
def fontReq (start : Protocol.StartConfig) : FontReq :=
  { home := start.home, userDirs := start.fontDirs, noSubst := start.noSubst }

/-- The fences of a startup configuration (task 12.3), capped to what the binding takes:
the memory ceiling in bytes and the CPU seconds per request. -/
def fenceArgs (start : Protocol.StartConfig) : UInt64 × UInt32 :=
  ((min (start.memLimitMiB * 1048576) (2 ^ 62)).toUInt64, (min start.cpuLimitS (2 ^ 31)).toUInt32)

/-- A face of `Op.startupFonts` as the font module's `Found`. -/
def found (f : FontFace) : Fonts.Found :=
  { face := f.face, path := f.path, bytes := f.bytes, index := f.index }

/-- **The worker's startup**: check that the environment is empty, read the substitute fonts
the startup configuration `start` asks for, install the resource fences of `start`, then
confine the process. `confined := false` (the probe's control mode only) skips the
environment check, the fences and the confinement. -/
def startup (start : Protocol.StartConfig) (confined : Bool := true) :
    App (Except Failure Prepared) :=
  App.bind (if confined then App.op .selfEnvCount else pure 0) fun n =>
  if n != 0 then pure (.error (.environment n)) else
  App.bind (App.op (.startupFonts (fontReq start))) fun fs =>
  let faces := fs.map found
  let subst := Fonts.tableOf start.limits faces
  if !confined then pure (.ok { faces, subst, mechanism := none }) else
  App.tryCatch
    (App.bind (App.op (.selfFence (fenceArgs start).1 (fenceArgs start).2)) fun fences =>
      App.bind (App.op .selfConfine) fun m =>
        pure (.ok { faces, subst, mechanism := some m, fences := some fences }))
    fun e => pure (.error (.confinement (toString e)))

/-- **The worker**: parse the flags (exit 5 on an unknown one), start up (`startup`; exit 3 or 4
on failure), report the confinement on stderr, then serve requests on stdin/stdout until end
of input, `quit` or an oversized frame, and exit with the loop's status. -/
def program (args : List String) : App Empty :=
  -- Tasks 13.14a/13.15, test hook: `--test-stall-on=NAMES` picks the requests the stall applies
  -- to (`TestHooks.stalls`, kept in `Serve.State.stallOn`); the startup configuration never
  -- sees the flag.
  match Protocol.StartConfig.ofArgs (TestHooks.withoutStallOn args) with
  | .error m => App.bind (stderrLine s!"safe-pdf worker: {m}") fun _ => App.exit 5
  | .ok start =>
    App.bind (startup start) fun
    | .error f => App.bind (stderrLine f.message) fun _ => App.exit f.exitCode
    | .ok p =>
      -- Task 12.c1: one diagnostic line (the client discards stderr; tests and the probe
      -- read it): how the worker is confined and fenced.
      App.bind (stderrLine s!"safe-pdf worker: confined ({p.mechanism.getD "none"}); \
          fences: {p.fences.getD "none"}") fun _ =>
        Serve.serve start.limits (min start.stallMs TestHooks.maxStallMs) start.spinMs
          Serve.serveFuel { subst := p.subst, stallOn := TestHooks.stallOnOfArgs args }

/-- The startup operations: the environment check, the font read, the fences, confinement. -/
def Op.startupOp : {β : Type} → Op β → Bool
  | _, .selfEnvCount | _, .startupFonts _ | _, .selfFence .. | _, .selfConfine => true
  | _, _ => false

/-- An operation of the whole worker: a startup operation or a serve-loop one. -/
def WorkerOp : OpPred := fun _ o => Op.startupOp o = true ∨ Serve.Op.serveOp o = true

/-- A predicate weaker than another keeps `App.AllOps`. -/
theorem allOps_mono {P Q : OpPred} (hPQ : ∀ β (o : Op β), P β o → Q β o) :
    ∀ {α : Type} (p : App α), App.AllOps P p → App.AllOps Q p
  | _, .pure _, _ => trivial
  | _, .throw _, _ => trivial
  | _, .op o, h => hPQ _ o h
  | _, .bind m f, h => ⟨allOps_mono hPQ m h.1, fun x => allOps_mono hPQ (f x) (h.2 x)⟩
  | _, .tryCatch m k, h => ⟨allOps_mono hPQ m h.1, fun e => allOps_mono hPQ (k e) (h.2 e)⟩

/-- The startup issues only startup operations. -/
theorem startup_allOps (start : Protocol.StartConfig) (confined : Bool) :
    App.AllOps WorkerOp (startup start confined) := by
  have st : ∀ {β : Type} (o : Op β), Op.startupOp o = true → App.AllOps WorkerOp (App.op o) :=
    fun _ h => Or.inl h
  cases confined
  · refine ⟨trivial, fun n => ?_⟩
    dsimp only
    split
    · exact trivial
    · exact ⟨st _ rfl, fun _ => trivial⟩
  · refine ⟨st _ rfl, fun n => ?_⟩
    dsimp only
    split
    · exact trivial
    · exact ⟨st _ rfl, fun _ => ⟨⟨st _ rfl, fun _ => ⟨st _ rfl, fun _ => trivial⟩⟩,
        fun _ => trivial⟩⟩

/-- A line on stderr is a serve-loop operation. -/
theorem stderrLine_allOps (s : String) : App.AllOps WorkerOp (stderrLine s) :=
  Or.inr (by simp [Serve.Op.serveOp])

/-- `exit` is a serve-loop operation. -/
theorem exit_allOps {α : Type} (code : UInt8) : App.AllOps WorkerOp (App.exit code : App α) :=
  (App.allOps_exit _).2 (Or.inr (by simp [Serve.Op.serveOp]))

/-- **The whole worker's operations**: for every command line and every result of every
operation, every operation node of `program args` is one of the four startup operations
(`selfEnvCount`, `startupFonts`, `selfFence`, `selfConfine`) or a serve-loop operation
(`Serve.Op.serveOp`, capability `stdio`, `clock` or `lifecycle`). With
`fs_ops_user_justified`, the font read happens only before confinement. -/
theorem worker_program_ops (args : List String) : App.AllOps WorkerOp (program args) := by
  unfold program
  split
  · exact ⟨stderrLine_allOps _, fun _ => exit_allOps _⟩
  · refine ⟨startup_allOps _ _, fun r => ?_⟩
    cases r with
    | error f => exact ⟨stderrLine_allOps _, fun _ => exit_allOps _⟩
    | ok p =>
      exact ⟨stderrLine_allOps _, fun _ =>
        allOps_mono (fun _ _ h => Or.inr h) _ (Serve.worker_ops_stdio_only _ _ _ _ _).1⟩

end SafePdf.Shell.Worker.Startup
