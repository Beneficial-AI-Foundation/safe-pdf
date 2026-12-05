import SafePdf.Shell.Worker.Protocol

/-!
# Document worker: test hooks (task 12.2c)

Plan.md §6 Phase 12, "Restricted, stoppable document worker". Test-only behaviour of the
`worker` executable, called by `SafePdf.Shell.Worker.Serve.loop` before it answers a request.

* **Stall** (command-line flag `--test-stall-ms=N`): before answering a `render` request the
  worker sleeps `N` ms (at most ten minutes), so the viewer's smoke test
  (`scripts/viewer-smoke.sh`, case 12.2c) can check that the GUI keeps handling events while a
  render runs and that a request past the deadline kills the worker. Since tasks 13.14a/13.15
  the flag `--test-stall-on=NAMES` (comma-separated request names: `render`, `openDoc`,
  `docFacts`, `saveBuild`, `strictCheck`, `preview`; the client's test environment entry
  `SAFEPDF_WORKER_TEST_STALL_ON`) moves the stall to exactly the named requests (smoke case
  `13.14a open`: `openDoc,docFacts`; smoke case `13.14b save`: `saveBuild`, then
  `strictCheck` in the fresh worker of a save's check, then `openDoc,docFacts`; the macOS stall
  tests); without it, `render` only. The
  worker's `main` takes the flag off its arguments before `Protocol.StartConfig.ofArgs` and
  keeps the names in `stallOnRef`. A flag, not an environment
  variable: the worker refuses a non-empty environment (task 12.2b). The flag can only slow the
  worker down; it changes nothing about its confinement or its answers.
* **Spin** (task 12.3, `--test-spin-ms=N`): before a `render` the worker busy-loops `N` ms, so
  the `worker` suite can check the CPU-time fence (`Sandbox.fence`, `RLIMIT_CPU`).
-/

namespace SafePdf.Shell.Worker.TestHooks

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

/-- Busy-loops (uses CPU time) for `ms` milliseconds. -/
def spin (ms : Nat) : IO Unit := do
  let deadline := (← IO.monoMsNow) + ms
  while (← IO.monoMsNow) < deadline do pure ()

/-- The requests the stall applies to (`--test-stall-on=NAMES`, set by the worker's `main`
before it serves; empty: `render` only). -/
initialize stallOnRef : IO.Ref (List String) ← IO.mkRef []

/-- The name of a request for `--test-stall-on` (`other` for the requests that cannot be named). -/
def reqName : Protocol.Request → String
  | .openDoc .. => "openDoc" | .docFacts => "docFacts" | .saveBuild .. => "saveBuild"
  | .strictCheck .. => "strictCheck" | .preview .. => "preview" | .render .. => "render"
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
named `other`), `render` without names. -/
def stalls (on : List String) (req : Protocol.Request) : Bool :=
  let n := reqName req
  if on.isEmpty then n == "render" else n != "other" && on.contains n

#guard stallOnOfArgs ["--limits=x", "--test-stall-on=openDoc,docFacts"] == ["openDoc", "docFacts"]
#guard stallOnOfArgs [] == [] && withoutStallOn ["--test-stall-on=render", "--no-subst"] == ["--no-subst"]
#guard stalls ["openDoc", "docFacts"] .docFacts && stalls ["openDoc"] (.openDoc .empty true) &&
  !stalls ["openDoc"] (.render 0 1 0 none) && stalls [] (.render 0 1 0 none) && !stalls [] .docFacts &&
  !stalls ["other"] .outline

/-- **Before answering `req`**: sleep `stallMs` ms when the stall applies to it (`stalls` under
`stallOnRef`: the named requests, else a `render`; see the module doc), then busy-loop `spinMs`
ms before a `render` (task 12.3, `--test-spin-ms=N`, capped at `maxStallMs`: exercises the
worker's CPU-time fence); nothing otherwise. -/
def beforeRequest (stallMs : Nat) (req : Protocol.Request) (spinMs : Nat := 0) : IO Unit := do
  if stallMs > 0 && stalls (← stallOnRef.get) req then IO.sleep stallMs.toUInt32
  match req with
  | .render .. => if spinMs > 0 then spin (min spinMs maxStallMs)
  | _ => pure ()

end SafePdf.Shell.Worker.TestHooks
