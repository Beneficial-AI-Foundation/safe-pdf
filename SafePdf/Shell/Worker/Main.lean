import SafePdf.Shell.Run.Worker

/-!
# The document worker executable (tasks 12.2a, 12.2b)

Plan.md §6 Phase 12, "Restricted, stoppable document worker"; §6 "Phase 17 — Capability
theorems" (task 17.2). The `worker` executable's entry point. Since task 17.2 the worker is
an `App` value (`SafePdf.Shell.Worker.Startup.program`) run by the interpreter
(`SafePdf.Shell.Run.run` with `SafePdf.Shell.Run.Worker.backend`); this module does no raw IO.
The program: startup and confinement (`Startup.startup`: empty environment required,
substitute fonts read, sandbox installed) **before** the first request is read, then the
request loop (`SafePdf.Shell.Worker.Serve.serve`, `worker_ops_stdio_only`). A worker that
cannot confine itself exits (status 3: non-empty environment, 4: no sandbox) without reading a request.

Task 12.2d: the startup configuration (limits, font search, test stall) comes as flags
(`Protocol.StartConfig.ofArgs`), parsed **before** startup, since the fonts are read before
confinement and the environment must stay empty. An argument the worker does not understand
ends it with status 5 before it reads anything.

Task 12.3: the flags `--mem-limit-mib=` and `--cpu-limit-s=` set the worker's memory ceiling
and CPU time per request, installed by the startup before confinement (`Op.selfFence`);
the CPU fence is re-armed before every request (`Op.selfArmCpu`). A worker above its memory
ceiling ends with status 6 (the watchdog, macOS and Linux) or by an allocation failure (the
Linux rlimit backstop); one above its CPU time by `SIGXCPU`.

Task 12.c1: once confined, the worker writes one line to stderr naming its confinement and
fences; a startup failure, the watchdog, `SIGXCPU` and `SIGABRT` each leave one line there too
(`c/worker_sandbox.c`). The client discards stderr; the tests and the probe print it.
-/

/-- The worker: the `App` program `Startup.program args` run by the interpreter with the worker's
backend (task 17.2): confine, then serve requests on stdin/stdout until end of input, `quit`
or an oversized frame; the program ends with `Op.exit`. The executable's `main`
(`apps/SafePdfWorker.lean`) calls it. -/
def SafePdf.Shell.Worker.main (args : List String) : IO UInt32 := do
  let e ← SafePdf.Shell.Run.run SafePdf.Shell.Run.Worker.backend {}
    (SafePdf.Shell.Worker.Startup.program args)
  nomatch e
