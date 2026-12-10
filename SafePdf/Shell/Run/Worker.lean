import SafePdf.Shell.Run
import SafePdf.Shell.Worker.Sandbox
import SafePdf.Shell.Worker.Startup

/-!
# The worker's interpreter backend (task 17.2)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §1. Part of
the interpreter (`SafePdf.Shell.Run.*`): the worker's `Run.Backend`, whose sandbox fields are
the raw bindings of `SafePdf.Shell.Worker.Sandbox` (`c/worker_sandbox.c`). This is the only
place those externs are called: by the interpreter's cases for `Op.selfEnvCount`,
`Op.selfFence`, `Op.selfConfine` and `Op.selfArmCpu`. Everything else (stdio, clock, the font
read, exit) is `Run.Backend.default`'s.

`prepare` runs the worker's startup program (`Worker.Startup.startup`) through the interpreter
for the test-only `worker-probe`. The externs exist only in the executables that link the
sandbox object (`worker`, `worker-probe`), so the tests must not import this module.
-/

namespace SafePdf.Shell.Run.Worker

open SafePdf.Shell SafePdf.Shell.Worker

/-- **The worker's backend**: the default one plus the sandbox bindings. -/
def backend : Run.Backend :=
  { envCount := do return (← Sandbox.envCount).toNat
    fence := Sandbox.fenceRaw
    confine := Sandbox.confine
    armCpu := Sandbox.armCpu }

/-- The worker's startup (`Startup.startup start confined`) run by the interpreter with the
worker's backend (the probe's entry; the worker runs it inside `Startup.program`). -/
def prepare (start : Protocol.StartConfig) (confined : Bool := true) :
    IO (Except Startup.Failure Startup.Prepared) :=
  Run.run backend {} (Startup.startup start confined)

end SafePdf.Shell.Run.Worker
