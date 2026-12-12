import SafePdf.Shell.Worker.Protocol
import SafePdf.Shell.Effect

/-!
# Document worker: test hooks (task 12.2c)

Plan.md §6 Phase 12, "Restricted, stoppable document worker"; §6 "Phase 17 — Capability
theorems" (task 17.2). Test behaviour of the `worker` executable, called by
`SafePdf.Shell.Worker.Serve.serveLoop` before it answers a request.

The hooks are reached from the shipped worker's `main` (the flags are parsed there), so they
are not test-only code in the capability sense. Task 17.2 therefore made them `App` programs:
their only operations are `Op.sleep` and `Op.monoNanos` (capability `clock`), covered by
`Serve.worker_ops_stdio_only` like the rest of the serve loop; no raw `IO` is left here.

* **Stall** (command-line flag `--test-stall-ms=N`): before answering a `render` request (and,
  since task 16.11, a `renderRegion` request: `macos/tests/core_test.c` cancels one) the worker
  sleeps `N` ms (at most ten minutes), so the viewer's smoke test
  (`scripts/viewer-smoke.sh`, case 12.2c) can check that the GUI keeps handling events while a
  render runs and that a request past the deadline kills the worker. Since tasks 13.14a/13.15
  the flag `--test-stall-on=NAMES` (comma-separated request names: `render`, `openDoc`,
  `docFacts`, `saveBuild`, `strictCheck`, `preview`; the client's test environment entry
  `SAFEPDF_WORKER_TEST_STALL_ON`) moves the stall to exactly the named requests (smoke case
  `13.14a open`: `openDoc,docFacts`; smoke case `13.14b save`: `saveBuild`, then
  `strictCheck` in the fresh worker of a save's check, then `openDoc,docFacts`; the macOS stall
  tests); without it, `render` only. The
  worker's startup (`Startup.program`) takes the flag off its arguments before
  `Protocol.StartConfig.ofArgs` and keeps the names in the serve state (`Serve.State.stallOn`). A flag, not an environment
  variable: the worker refuses a non-empty environment (task 12.2b). The flag can only slow the
  worker down; it changes nothing about its confinement or its answers.
* **Spin** (task 12.3, `--test-spin-ms=N`): before a `render` or a `renderRegion` the worker
  busy-loops `N` ms, so the `worker` suite can check the CPU-time fence (`Op.selfFence`,
  `RLIMIT_CPU`).
-/

namespace SafePdf.Shell.Worker.TestHooks

open SafePdf.Shell.Effect

/-- The longest stall the hook makes (ms). -/
def maxStallMs : Nat := 600000

/-- The stall requested on the command line (`--test-stall-ms=N`, capped at `maxStallMs`); 0
without the flag. -/
def stallOfArgs (args : List String) : Nat :=
  match args.findSome? (fun a => (a.dropPrefix? "--test-stall-ms=").bind (·.toString.toNat?)) with
  | some ms => min ms maxStallMs
  | none => 0

#guard stallOfArgs [] == 0
#guard stallOfArgs ["--test-stall-ms=1500"] == 1500
#guard stallOfArgs ["--test-stall-ms=99999999"] == maxStallMs

/-- The loop of `spin`: at most `fuel` clock reads, until the monotonic clock passes
`deadline` (ns). -/
def spinGo (deadline : Nat) : Nat → App Unit
  | 0 => pure ()
  | fuel + 1 => App.bind (App.op .monoNanos) fun now =>
    if now < deadline then spinGo deadline fuel else pure ()

/-- The clock reads `spin` makes at most: one per nanosecond of the longest spin, far more than
a spin can make (each read takes longer than a nanosecond). -/
def spinFuel : Nat := maxStallMs * 1000000

/-- Busy-loops (uses CPU time) for `ms` milliseconds (task 17.2: an `App` program over
`Op.monoNanos`). -/
def spin (ms : Nat) : App Unit :=
  App.bind (App.op .monoNanos) fun start => spinGo (start + ms * 1000000) spinFuel

/-- The name of a request for `--test-stall-on` (`other` for the requests that cannot be named). -/
def reqName : Protocol.Request → String
  | .openDoc .. => "openDoc" | .docFacts => "docFacts" | .saveBuild .. => "saveBuild"
  | .strictCheck .. => "strictCheck" | .preview .. => "preview" | .render .. => "render"
  | .renderRegion .. => "renderRegion"
  | _ => "other"

/-- The names of `--test-stall-on=NAMES` in `args` (the first such flag; empty names dropped). -/
def stallOnOfArgs (args : List String) : List String :=
  match args.findSome? (fun a => (a.dropPrefix? "--test-stall-on=").map (·.toString)) with
  | some v => (v.splitOn ",").filter (· != "")
  | none => []

/-- `args` without the `--test-stall-on=` flags (`Protocol.StartConfig.ofArgs` refuses them). -/
def withoutStallOn (args : List String) : List String :=
  args.filter fun a => !a.startsWith "--test-stall-on="

/-- Whether the stall applies to `req` under the names `on`: the named requests (never one
named `other`), `render` and (task 16.11) `renderRegion` without names. -/
def stalls (on : List String) (req : Protocol.Request) : Bool :=
  let n := reqName req
  if on.isEmpty then n == "render" || n == "renderRegion" else n != "other" && on.contains n

#guard stallOnOfArgs ["--limits=x", "--test-stall-on=openDoc,docFacts"] == ["openDoc", "docFacts"]
#guard stallOnOfArgs [] == [] && withoutStallOn ["--test-stall-on=render", "--no-subst"] == ["--no-subst"]
#guard stalls ["openDoc", "docFacts"] .docFacts && stalls ["openDoc"] (.openDoc .empty true) &&
  !stalls ["openDoc"] (.render 0 1 0 none) && stalls [] (.render 0 1 0 none) && !stalls [] .docFacts &&
  !stalls ["other"] .outline && stalls [] (.renderRegion 0 1 0 none 0 0 1 1)

/-- **Before answering `req`**: sleep `stallMs` ms when the stall applies to it (`stalls` under
`stallOn`, the names of `--test-stall-on=`, kept in `Serve.State.stallOn`: the named requests,
else a `render` or a `renderRegion`; see the module doc), then busy-loop `spinMs` ms before a
`render` or a `renderRegion` (task 12.3,
`--test-spin-ms=N`, capped at `maxStallMs`: exercises the worker's CPU-time fence); nothing
otherwise. Task 17.2: an `App` program whose only operations are `Op.sleep` and `Op.monoNanos`
(capability `clock`). -/
def beforeRequest (stallMs : Nat) (req : Protocol.Request) (spinMs : Nat := 0)
    (stallOn : List String := []) : App Unit :=
  App.bind (if stallMs > 0 && stalls stallOn req then App.op (.sleep stallMs.toUInt32) else pure ())
    fun _ => match req with
      | .render .. | .renderRegion .. => if spinMs > 0 then spin (min spinMs maxStallMs) else pure ()
      | _ => pure ()

end SafePdf.Shell.Worker.TestHooks
