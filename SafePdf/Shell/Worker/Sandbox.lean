/-!
# Document worker confinement (task 12.2b)

Plan.md §6 Phase 12, "Restricted, stoppable document worker"; §6 "Phase 17 — Capability
theorems" (task 17.2). Lean side of `c/worker_sandbox.c` (trusted, unverified shell): the raw
bindings only. Since task 17.2 they are called **only** by the interpreter, through the worker's
`Run.Backend` (`SafePdf.Shell.Run.Worker.backend`: `envCount`, `fence`, `confine`, `armCpu`),
i.e. by the operations `Op.selfEnvCount`, `Op.selfFence`, `Op.selfConfine`, `Op.selfArmCpu`.
The worker's startup (`SafePdf.Shell.Worker.Startup.startup`, an `App` program) is, in this
order:

1. **Environment check**: the worker refuses to serve when its environment is not empty
   (the client spawns it with `env := #[]`, `inheritEnv := false`). A worker started by
   hand from a shell therefore exits with status 3 instead of carrying `$HOME`, tokens or
   credentials into the process that parses untrusted bytes.
2. **Fonts**: the substitute fonts are read from the fixed system font directories and the
   directories of the startup flags (`Op.startupFonts`, task 12.2d), every file in full.
3. **Resource fences** (task 12.3, `fenceRaw`, through `Op.selfFence`): the memory ceiling
   and the per-request CPU time
   of the startup flags `--mem-limit-mib=` / `--cpu-limit-s=`, outside Lean's cost model
   (a watchdog thread on the private resident memory: macOS `phys_footprint`, Linux
   `/proc/self/statm` through a descriptor opened before confinement, with `RLIMIT_DATA` /
   `RLIMIT_AS` relative to the startup mappings as a kernel backstop (task 12.c1);
   `RLIMIT_CPU` on both, re-armed before every request by `armCpu`). A fence that cannot be
   installed is a confinement failure (exit 4).
4. **Confinement** (`confine`): macOS seatbelt (`(deny default)`), Linux seccomp-bpf
   allowlist with `no_new_privs`, the process made non-dumpable with `RLIMIT_CORE` 0 (task
   12.c1); any failure (including an unsupported platform) is an
   error and the worker exits with status 4 — it never serves unconfined. There is no
   debug escape in the `worker` executable (no flag, no environment variable); the
   test-only `worker-probe` executable has an unconfined control mode.

Only after the startup succeeds does the worker read its first request. The externs exist only
in the executables that link the shim object (`worker`, `worker-probe`; see `lakefile.lean`),
so this module must not be imported by `SafePdf.lean`, the inspector or the tests.
-/

namespace SafePdf.Shell.Worker.Sandbox

/-- Raw binding: the number of entries in the process environment (`environ`). -/
@[extern "safepdf_worker_env_count"]
opaque envCount : IO UInt32

/-- Raw binding: **confine the process for good** (macOS `sandbox_init`, Linux seccomp with
`PR_SET_NO_NEW_PRIVS`). Returns a one-line description of the mechanism; throws when the
sandbox cannot be installed or the platform has none. Irreversible. -/
@[extern "safepdf_worker_confine"]
opaque confine : IO String

/-- Raw binding (task 12.3): install the memory ceiling `memBytes` (0: none) and the CPU time
per request `cpuS` (seconds, 0: none); see `c/worker_sandbox.c`. Returns a one-line
description; throws when a fence cannot be installed. -/
@[extern "safepdf_worker_fence"]
opaque fenceRaw (memBytes : UInt64) (cpuS : UInt32) : IO String

/-- Raw binding (task 12.3): re-arm the CPU fence (soft `RLIMIT_CPU` = CPU time used so far +
the per-request seconds + 1); does nothing without a CPU fence. -/
@[extern "safepdf_worker_arm_cpu"]
opaque armCpu : IO Unit

end SafePdf.Shell.Worker.Sandbox
