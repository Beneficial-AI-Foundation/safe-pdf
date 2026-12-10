import Lean

/-!
# Capability scan (task 17.3b; Plan.md §6 "Phase 17 — Capability theorems")

Ledger Decisions "2026-12-10 (17.1)" §1, §6 and §7. Phase 17 makes the shell's effects Lean
values (`SafePdf.Shell.Effect`) run by one trusted interpreter (`SafePdf.Shell.Run`, plus any
`SafePdf.Shell.Run.*` submodule). This scan enforces, on every hygiene run, that the shipped
executables reach capability-bearing IO **only** through that interpreter. It stands in for
Phase 13's `scripts/envscan.lean` (PR #25, not on main); whichever lands second folds the two.

Run from the repository root after the executables' root modules are built:

    lake env lean --run scripts/capscan.lean              # scan viewer, worker, inspect
    lake env lean --run scripts/capscan.lean --selftest   # synthetic-graph unit cases

`scripts/check-hygiene.sh` builds the three root modules' `.olean`s (no Tk needed: only
linking `viewer` needs Tk), runs both commands above, then the planted-module fixtures
(`scripts/capscan-fixtures/run.sh`). Exit code 0 = clean, 1 = violation or stale allowlist
entry, 2 = usage or missing `.olean`.

## What is scanned

Coverage (Decisions §6): the shipped Lean executables `viewer` (root `SafePdfViewer`),
`worker` (`SafePdfWorker`) and `inspect` (`SafePdfInspect`). The test-only executables
`tests`, `fuzz`, `worker-probe` and the future `viewer-test` are **not** scanned: they are
never shipped and drive the shipped code from outside (the probe deliberately opens sockets).
`extract` is an example client of the library API, not a shipped executable, and is not
scanned either.

For each executable the scan imports its root module's environment and walks the constants
reachable from:
* `main`;
* every `initialize`/`[init]` function declared in a project module of that environment (they
  run at startup whether or not `main` reaches them);
* every project constant that references `unsafeBaseIO`/`unsafeEIO`/`unsafeIO` (a pure-typed
  closed term can run IO when the module is initialised).

Edges are the constants a definition's **value** mentions (types are erased at run time and
proofs never run), plus the `@[implemented_by]` target, plus `f._unsafe_rec` for an `f` that has
one. The latter matters: a `partial def f` is an `opaque` whose value is a dummy inhabitant; the
compiler takes its code from the unsafe definition `f._unsafe_rec`, linked by name only (no
attribute), so a scan that followed values alone would miss every partial def.
Compiler-generated auxiliary constants (`_private.*`, `match_*`, `_unsafe_rec`, `_spec*`,
`_cstage*`, `proof_*`, instances, `_lambda*`) are ordinary constants of the module that
declares them, so they are attributed to that module (`Environment.getModuleIdxFor?`).

## Capability primitives (Decisions §7)

A constant is a **primitive** when it is a `def`/`opaque` and either
1. its name starts with one of `capabilityPrefixes` (`IO.FS.*` incl. handles, streams and
   directories, `IO.Process.*`, the `System.FilePath` IO queries, `IO.getEnv`, stdio and
   `IO.print*`/`IO.eprint*`, `IO.getRandomBytes`, `IO.appPath`, `IO.currentDir`, `IO.sleep`,
   `IO.monoMsNow`/`IO.monoNanosNow`, `Std.Async.*`, `Std.Net.*`, `Std.Http.*`,
   `Std.Internal.UV.*`) **and** its type is effectful (mentions `IO`, `EIO`, `BaseIO` or
   `IO.RealWorld`; so `IO.FS.Mode` or a `Std.Net.SocketAddress` value is data, not a
   capability), or
2. it is `@[extern]` and either declared in a project module (whatever its type: our own C
   code can do anything) or effectful. Pure library externs (`Nat.add`, `ByteArray.push`) are
   arithmetic, not capabilities. Effectful library externs that are not capabilities
   (Decisions §7: "refs and tasks are not capabilities") are listed in `notCapabilities`:
   `ST`/`IO.Ref` cells, tasks and promises, mutexes/channels/cancel tokens, heartbeats.

A library constant (any module outside the project) that reaches a primitive through library
code is **tainted** (e.g. a `Std.Time` helper that reads the zone database through `IO.FS`).

A **violation** is a reachable project constant, in a module that is not `SafePdf.Shell.Run`
or below it, whose value directly references a primitive or a tainted library constant. Project
modules are `SafePdf.*` and the executables' root modules (`apps/*.lean`, so an `IO.println`
in `apps/*.lean`'s `main` counts as outside `Run`). The `@[extern]` declarations themselves
(`Shim`, `Sandbox`) are primitives, not violations; their callers outside `Run` are.

## The allowlist

`allowlist` names the modules still waiting to be ported to the effect layer, each with the
task that removes it. Violations in an allowlisted module are reported but do not fail.
An allowlisted module with no violation in any scanned executable is a **stale** entry and
fails the scan, so the list only shrinks honestly. **It must be empty at M17.**

## Fixtures

The decision procedure is the pure `check` over a `Graph` (constants → module, value
references, primitive reason) and the pure `judge` over its results and the allowlist. The
`--selftest` mode feeds them synthetic graphs (instant). `scripts/capscan-fixtures/run.sh`
compiles a few planted modules into a temporary directory with `lean -o` (seconds: they
import only `Init`/`Std`) and runs the real environment extraction on them through the
`--exe`/`--project`/`--run`/`--allow`/`--search` options below.

    --exe NAME=MODULE   scan this executable instead of the built-in three (repeatable)
    --project PREFIX    project module prefix (repeatable; replaces `SafePdf` + the roots)
    --run PREFIX        interpreter module prefix (repeatable; replaces `SafePdf.Shell.Run`)
    --allow MODULE      allowlist entry (repeatable; replaces the built-in allowlist, which
                        is also dropped whenever --exe is given)
    --search DIR        prepend DIR to the `.olean` search path
    --olean-dir DIR     where to look for the roots' `.olean`s (default `.lake/build/lib/lean`)
    --verbose           list every violation (default: only those outside the allowlist)

This file is outside the library and is never imported.
-/

open Lean

namespace Capscan

/-! ## Configuration -/

/-- A shipped executable: its Lake name and its root module. -/
structure Exe where
  /-- The `lean_exe` name in `lakefile.lean`. -/
  name : String
  /-- The root module, whose `main` is the entry point. -/
  root : Name
  deriving Inhabited

/-- The shipped executables (Decisions 17.1 §6). Test-only executables are not listed. -/
def shippedExes : List Exe :=
  [⟨"viewer", `SafePdfViewer⟩, ⟨"worker", `SafePdfWorker⟩, ⟨"inspect", `SafePdfInspect⟩]

/-- The interpreter modules: `SafePdf.Shell.Run` and its submodules (Decisions 17.1 §1). -/
def runPrefixes : List Name := [`SafePdf.Shell.Run]

/-- **The allowlist** (must be empty at M17): modules that still use raw capability IO
outside `SafePdf.Shell.Run`, one per line, with the task that ports them to the effect layer
(the module's violation count on 2026-12-10, all three executables together, in the comment).
An entry whose module no longer violates is reported as stale and fails the scan. -/
def allowlist : List (Name × String) := [
  -- ALLOWLIST-BEGIN (one module per line: module, task that removes it; -- count (executables))
  (`SafePdf.Shell.App.BibLean.Annots, "17.10"),     -- 4 (viewer)
  (`SafePdf.Shell.App.BibLean.Http, "17.10"),       -- 11 (viewer)
  (`SafePdf.Shell.App.BibLean.Launch, "17.10"),     -- 2 (viewer)
  (`SafePdf.Shell.App.BibLean.SelfTest, "17.10"),   -- 3 (viewer)
  (`SafePdf.Shell.App.Main, "17.4b"),               -- 11 (viewer)
  (`SafePdf.Shell.App.Save, "17.4b"),               -- 10 (viewer)
  (`SafePdf.Shell.App.Shim, "17.4b"),               -- 4 (viewer)
  (`SafePdf.Shell.App.Viewer, "17.4a/17.4b"),       -- 125 (viewer)
  (`SafePdf.Shell.App.Xfdf, "17.4b"),               -- 1 (viewer)
  (`SafePdf.Shell.Worker.Client, "17.4b"),          -- 17 (viewer)
  (`SafePdf.Shell.Fonts, "17.4c"),                  -- 8 (all three)
  (`SafePdf.Shell.Inspect, "17.4c"),                -- 6 (inspect, viewer)
  (`SafePdf.Shell.Read, "17.4c"),                   -- 3 (all three)
  (`SafePdf.Shell.Views.Objects, "17.4c"),          -- 1 (inspect)
  (`SafePdf.Shell.Views.Pages, "17.4c"),            -- 2 (inspect)
  (`SafePdf.Shell.Views.Raster, "17.4c"),           -- 9 (inspect)
  (`SafePdf.Shell.Views.Resolve, "17.4c"),          -- 2 (inspect)
  (`SafePdf.Shell.Views.Streams, "17.4c"),          -- 5 (inspect)
  (`SafePdf.Shell.Views.Summary, "17.4c"),          -- 1 (inspect)
  (`SafePdf.Shell.Views.Svg, "17.4c"),              -- 8 (inspect)
  (`SafePdf.Shell.Views.Text, "17.4c"),             -- 3 (inspect)
  (`SafePdf.Shell.Views.Xref, "17.4c"),             -- 4 (inspect)
  (`SafePdf.Shell.Worker.Main, "17.2"),             -- 3 (worker)
  (`SafePdf.Shell.Worker.Sandbox, "17.2"),          -- 3 (worker)
  (`SafePdf.Shell.Worker.Serve, "17.2"),            -- 2 (worker)
  (`SafePdf.Shell.Worker.TestHooks, "17.2"),        -- 2 (worker)
  (`SafePdf.Shell.Worker.Wire, "17.2")              -- 3 (viewer, worker)
  -- ALLOWLIST-END
]

/-- Name prefixes of capability-bearing primitives (Decisions 17.1 §7). A constant under one of
these prefixes is a primitive when its type is effectful (`effectfulType`). -/
def capabilityPrefixes : List Name := [
  `IO.FS, `IO.Process,
  `System.FilePath.pathExists, `System.FilePath.isDir, `System.FilePath.readDir,
  `System.FilePath.metadata, `System.FilePath.walkDir,
  `IO.getEnv,
  `IO.getStdin, `IO.getStdout, `IO.getStderr, `IO.setStdin, `IO.setStdout, `IO.setStderr,
  `IO.print, `IO.println, `IO.eprint, `IO.eprintln,
  `IO.getRandomBytes, `IO.appPath, `IO.appDir, `IO.currentDir, `IO.sleep,
  `IO.monoMsNow, `IO.monoNanosNow,
  `Std.Async, `Std.Net, `Std.Http, `Std.Internal.UV]

/-- Effectful library externs that are not capabilities (Decisions 17.1 §7: refs and tasks are
not capabilities): mutable cells, tasks, promises, synchronisation, heartbeats. A name here is
exempt together with everything below it. -/
def notCapabilities : List Name := [
  `ST.Prim, `IO.mkRef, `IO.Ref,
  `IO.asTask, `IO.mapTask, `IO.mapTasks, `IO.bindTask, `IO.bindTasks, `IO.wait, `IO.waitAny,
  `BaseIO.asTask, `BaseIO.mapTask, `BaseIO.mapTasks, `BaseIO.bindTask, `BaseIO.bindTasks,
  `EIO.asTask, `EIO.mapTask, `EIO.mapTasks, `EIO.bindTask, `EIO.bindTasks,
  `IO.cancel, `IO.checkCanceled, `IO.getTaskState, `IO.hasFinished, `IO.Promise,
  `IO.CancelToken, `IO.Mutex, `IO.BaseMutex, `IO.Condvar, `IO.Channel, `Std.Mutex,
  `Std.BaseMutex, `Std.Condvar, `Std.Channel, `Std.CloseableChannel,
  `IO.getNumHeartbeats, `IO.addHeartbeats]

/-- Constants whose use marks a closed term that can run IO at module initialisation. -/
def unsafeIOConsts : List Name := [`unsafeBaseIO, `unsafeEIO, `unsafeIO]

/-- Scan parameters: which modules are the project's, which are the interpreter, the
allowlist. -/
structure Config where
  /-- Module prefixes of the project (violations are only reported in these modules). -/
  project : List Name
  /-- Module prefixes of the interpreter (capability IO allowed). -/
  run : List Name
  /-- Allowlisted modules (with the task that removes each). -/
  allow : List (Name × String)
  deriving Inhabited

/-- `n` is `p` or lies below `p`, component-wise (`SafePdf.Shell.Runner` is not below
`SafePdf.Shell.Run`). -/
def under (ps : List Name) (n : Name) : Bool := ps.any (·.isPrefixOf n)

/-- Is module `m` a project module? -/
def Config.isProject (c : Config) (m : Name) : Bool := under c.project m

/-- Is module `m` an interpreter module? -/
def Config.isRun (c : Config) (m : Name) : Bool := under c.run m

/-! ## The pure core: constant graph, reachability, violations -/

/-- One constant of the graph. -/
structure Node where
  /-- The module that declares it. -/
  module : Name
  /-- Constants its value references, plus its `@[implemented_by]` target and `_unsafe_rec`
  body. -/
  refs : Array Name
  /-- Why it is a capability primitive, if it is one. -/
  prim? : Option String := none
  deriving Inhabited

/-- A constant graph. Names without a node are leaves (no value, nothing to follow). -/
abbrev Graph := Std.HashMap Name Node

/-- A project constant outside the interpreter that directly references a capability. -/
structure Violation where
  /-- The offending constant. -/
  const : Name
  /-- Its module. -/
  module : Name
  /-- The primitive or tainted library constant it references. -/
  target : Name
  /-- Why `target` is a capability (for a tainted constant: the primitive it reaches). -/
  why : String
  deriving Inhabited, BEq

/-- The result of scanning one executable. -/
structure Result where
  /-- Number of constants reachable from the roots. -/
  reached : Nat
  /-- The violations, in discovery order. -/
  violations : Array Violation
  deriving Inhabited

/-- Breadth-first closure of `roots` over `refs` (with a visited set; terminates because the
`fuel` bound is the graph size plus the roots, and each step marks a new name). -/
def reach (g : Graph) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  for r in roots do
    unless seen.contains r do
      seen := seen.insert r
      todo := todo.push r
  let mut i := 0
  -- every iteration consumes one queued name; each name is queued once
  for _ in [0:g.size + roots.size + 1] do
    if h : i < todo.size then
      let n := todo[i]
      i := i + 1
      if let some nd := g[n]? then
        for r in nd.refs do
          unless seen.contains r do
            seen := seen.insert r
            todo := todo.push r
    else break
  return seen

/-- The tainted constants among `seen`: the primitives, and every library (non-project)
constant that reaches a tainted one through its references. Maps each to the reason
(a primitive's reason, or `reaches <primitive>`). -/
def taint (cfg : Config) (g : Graph) (seen : Std.HashSet Name) : Std.HashMap Name String :=
  Id.run do
  -- reverse edges among reachable library constants
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut out : Std.HashMap Name String := {}
  let mut todo : Array Name := #[]
  for n in seen do
    let some nd := g[n]? | continue
    if let some w := nd.prim? then
      out := out.insert n w
      todo := todo.push n
    if !cfg.isProject nd.module then
      for r in nd.refs do
        rev := rev.insert r ((rev.getD r #[]).push n)
  let mut i := 0
  for _ in [0:seen.size + 1] do
    if h : i < todo.size then
      let n := todo[i]
      i := i + 1
      let why := match g[n]? with
        | some { prim? := some w, .. } => s!"reaches {n}, {w}"
        | _ => out.getD n ""
      for p in rev.getD n #[] do
        unless out.contains p do
          out := out.insert p why
          todo := todo.push p
    else break
  return out

/-- **The check.** Reach from `roots`, taint, then every reachable project constant outside
the interpreter that references a tainted constant is a violation. -/
def check (cfg : Config) (g : Graph) (roots : Array Name) : Result := Id.run do
  let seen := reach g roots
  let bad := taint cfg g seen
  let mut vs : Array Violation := #[]
  for n in seen do
    let some nd := g[n]? | continue
    unless cfg.isProject nd.module && !cfg.isRun nd.module do continue
    for r in nd.refs do
      if let some why := bad[r]? then
        vs := vs.push { const := n, module := nd.module, target := r, why }
  let sorted := vs.qsort fun a b =>
    a.module.toString < b.module.toString ||
      (a.module == b.module && a.const.toString < b.const.toString) ||
      (a.module == b.module && a.const == b.const && a.target.toString < b.target.toString)
  return { reached := seen.size, violations := sorted }

/-- The verdict over all scanned executables. -/
structure Verdict where
  /-- Violations in modules not on the allowlist (fail). -/
  unlisted : Array (String × Violation)
  /-- Allowlisted modules with their violation count (all executables together). -/
  listed : Array (Name × Nat)
  /-- Allowlisted modules that no longer violate anywhere (fail). -/
  stale : Array Name
  deriving Inhabited

/-- Did the scan pass? -/
def Verdict.ok (v : Verdict) : Bool := v.unlisted.isEmpty && v.stale.isEmpty

/-- Judge the per-executable results against the allowlist. `complete` is false when an
executable was skipped; staleness is then not judged (a skipped executable may hold the
module's only violations). -/
def judge (cfg : Config) (rs : Array (String × Result)) (complete : Bool) : Verdict := Id.run do
  let allowed := cfg.allow.map (·.1)
  let mut unlisted := #[]
  for (e, r) in rs do
    for v in r.violations do
      unless allowed.contains v.module do unlisted := unlisted.push (e, v)
  let mut listed := #[]
  let mut stale := #[]
  for m in allowed do
    -- count distinct (constant, target) pairs; the same constant is reached from several exes
    let mut pairs : Std.HashSet (Name × Name) := {}
    for (_, r) in rs do
      for v in r.violations do
        if v.module == m then pairs := pairs.insert (v.const, v.target)
    listed := listed.push (m, pairs.size)
    if pairs.size == 0 && complete then stale := stale.push m
  return { unlisted, listed, stale }

/-! ## From a Lean environment to a graph -/

/-- The constants `ty` mentions include `IO`, `EIO`, `BaseIO` or `IO.RealWorld`. -/
def effectfulType (ty : Expr) : Bool :=
  ty.getUsedConstants.any fun c => c == ``IO || c == ``EIO || c == ``BaseIO || c == ``IO.RealWorld

/-- The module that declares `n` (`.anonymous` for the main module). -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?.getD .anonymous
  | none => .anonymous

/-- Why `n` is a capability primitive in `env`, if it is (module doc, "Capability
primitives"). -/
def primitive? (cfg : Config) (env : Environment) (n : Name) (ci : ConstantInfo) :
    Option String :=
  let isCode := match ci with
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false
  if !isCode || under notCapabilities n then none
  else
    let eff := effectfulType ci.type
    if isExtern env n && (cfg.isProject (moduleOf env n) || eff) then some "@[extern]"
    else if under capabilityPrefixes n && eff then some "§7 name"
    else none

/-- The graph node of a constant: module, value references (+ `implemented_by`), primitive. -/
def nodeOf (cfg : Config) (env : Environment) (n : Name) (ci : ConstantInfo) : Node :=
  let vals : Array Name := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | _ => #[]
  let refs := match Compiler.getImplementedBy? env n with
    | some impl => vals.push impl
    | none => vals
  -- a `partial def f` is an `opaque f` compiled from `f._unsafe_rec` (by name, no attribute)
  let unsafeRec := Name.str n "_unsafe_rec"
  let refs := if env.contains unsafeRec then refs.push unsafeRec else refs
  { module := moduleOf env n, refs, prim? := primitive? cfg env n ci }

/-- The extra roots of an environment: `[init]` functions declared in project modules, and
project constants that reference `unsafeBaseIO`/`unsafeEIO`/`unsafeIO`. -/
def startupRoots (cfg : Config) (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless cfg.isProject m do continue
    let some md := env.header.moduleData[i]? | continue
    for n in md.constNames do
      if let some f := getInitFnNameFor? env n then out := out.push f
      if isIOUnitInitFn env n then out := out.push n
      if let some ci := env.find? n then
        let vals := match ci with
          | .defnInfo d => d.value.getUsedConstants
          | .opaqueInfo d => d.value.getUsedConstants
          | _ => #[]
        if vals.any (unsafeIOConsts.contains ·) then out := out.push n
  return out

/-- The graph of everything reachable from `roots` in `env` (only the reachable part is
materialised). -/
def graphOf (cfg : Config) (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut g : Graph := {}
  let mut todo := roots
  let mut i := 0
  let mut seen : Std.HashSet Name := Std.HashSet.ofArray roots
  -- each iteration consumes one queued name; each name is queued once
  while h : i < todo.size do
    let n := todo[i]
    i := i + 1
    let some ci := env.find? n | continue
    let nd := nodeOf cfg env n ci
    g := g.insert n nd
    for r in nd.refs do
      unless seen.contains r do
        seen := seen.insert r
        todo := todo.push r
  return g

/-! ## Synthetic self-test (the pure core on hand-made graphs) -/

/-- A fixture configuration: project `P`, interpreter `P.Run`. -/
def fxCfg (allow : List Name := []) : Config :=
  { project := [`P], run := [`P.Run], allow := allow.map (·, "fixture") }

/-- Build a graph from `(constant, module, refs, primitive?)` rows. -/
def mkGraph (rows : List (Name × Name × List Name × Option String)) : Graph :=
  rows.foldl (fun g (n, m, rs, p) => g.insert n { module := m, refs := rs.toArray, prim? := p }) {}

/-- The library half of every synthetic graph: a primitive `IO.FS.readFile`, a library helper
`Lib.slurp` that reaches it, and a harmless library function. -/
def libRows : List (Name × Name × List Name × Option String) := [
  (`IO.FS.readFile, `Init.System.IO, [], some "IO.FS.readFile"),
  (`Std.Net.connect, `Std.Net, [], some "Std.Net.connect"),
  (`Lib.slurp, `Lib, [`Lib.helper, `IO.FS.readFile], none),
  (`Lib.helper, `Lib, [], none),
  (`Lib.pure, `Lib, [`Lib.helper], none)]

/-- One synthetic case: its name, the graph, the roots, the allowlist, and the expected
`(violating constants, stale modules)`. -/
structure Case where
  /-- Shown in the output. -/
  name : String
  /-- The graph's project rows (library rows `libRows` are added). -/
  rows : List (Name × Name × List Name × Option String)
  /-- The allowlist. -/
  allow : List Name := []
  /-- Expected violating constants (sorted by module, then name). -/
  expectViol : List Name
  /-- Expected stale allowlist modules. -/
  expectStale : List Name := []

/-- The synthetic cases. -/
def cases : List Case := [
  { name := "clean: main → Run → IO.FS.readFile"
    rows := [(`main, `P.App, [`P.Run.read, `Lib.pure], none),
             (`P.Run.read, `P.Run, [`IO.FS.readFile], none)]
    expectViol := [] },
  { name := "planted: main → helper → IO.FS.readFile outside Run"
    rows := [(`main, `P.App, [`P.helper], none),
             (`P.helper, `P.Shell.Viewer, [`IO.FS.readFile], none)]
    expectViol := [`P.helper] },
  { name := "planted: tainted library helper (Lib.slurp reaches IO.FS.readFile)"
    rows := [(`main, `P.App, [`Lib.slurp], none)]
    expectViol := [`main] },
  { name := "planted: network primitive in a Run look-alike (P.Runner is not P.Run)"
    rows := [(`main, `P.App, [`P.Runner.go], none),
             (`P.Runner.go, `P.Runner, [`Std.Net.connect], none)]
    expectViol := [`P.Runner.go] },
  { name := "planted: own @[extern] called outside Run"
    rows := [(`main, `P.App, [`P.Shim.eval], none),
             (`P.Shim.eval, `P.Shim, [], some "@[extern] P.Shim.eval")]
    expectViol := [`main] },
  { name := "unreachable violation is ignored"
    rows := [(`main, `P.App, [`Lib.pure], none),
             (`P.dead, `P.App, [`IO.FS.readFile], none)]
    expectViol := [] },
  { name := "cycle through a partial def (implemented_by edge) terminates"
    rows := [(`main, `P.App, [`P.loop], none),
             (`P.loop, `P.App, [`P.loop._unsafe_rec], none),
             (`P.loop._unsafe_rec, `P.App, [`P.loop._unsafe_rec, `IO.FS.readFile], none)]
    expectViol := [`P.loop._unsafe_rec] },
  { name := "allowlisted module passes"
    rows := [(`main, `P.App, [`P.helper], none),
             (`P.helper, `P.Shell.Viewer, [`IO.FS.readFile], none)]
    allow := [`P.Shell.Viewer]
    expectViol := [] },
  { name := "stale allowlist entry fails"
    rows := [(`main, `P.App, [`P.Run.read], none),
             (`P.Run.read, `P.Run, [`IO.FS.readFile], none)]
    allow := [`P.Shell.Viewer]
    expectViol := []
    expectStale := [`P.Shell.Viewer] }]

/-- Run the synthetic cases; returns the number of failures. -/
def selftest : IO Nat := do
  let mut fails := 0
  for c in cases do
    let cfg := fxCfg c.allow
    let r := check cfg (mkGraph (libRows ++ c.rows)) #[`main]
    let v := judge cfg #[("fixture", r)] true
    let gotViol := (v.unlisted.map (·.2.const)).toList
    let gotStale := v.stale.toList
    let ok := gotViol == c.expectViol && gotStale == c.expectStale
    unless ok do fails := fails + 1
    let verdict := if v.ok then "scan passes" else "scan fails"
    IO.println s!"[{if ok then "ok" else "FAIL"}] {c.name}: {verdict}; violations {gotViol}, stale {gotStale}"
  IO.println s!"capscan selftest: {cases.length - fails}/{cases.length} cases as expected"
  return fails

/-! ## Driver -/

/-- Command-line options. -/
structure Opts where
  /-- Executables to scan. -/
  exes : List Exe := []
  /-- Project prefixes given with `--project`. -/
  project : List Name := []
  /-- Interpreter prefixes given with `--run`. -/
  run : List Name := []
  /-- Allowlist given with `--allow` (`none`: the built-in one). -/
  allow : Option (List Name) := none
  /-- Extra search-path directories. -/
  search : List System.FilePath := []
  /-- Directory of the roots' `.olean`s. -/
  oleanDir : System.FilePath := ".lake/build/lib/lean"
  /-- List every violation. -/
  verbose : Bool := false
  /-- Run the synthetic self-test. -/
  selftest : Bool := false

/-- Parse the command line. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--selftest" :: r, o => parseArgs r { o with selftest := true }
  | "--verbose" :: r, o => parseArgs r { o with verbose := true }
  | "--exe" :: a :: r, o =>
    match a.splitOn "=" with
    | [n, m] => parseArgs r { o with exes := o.exes ++ [⟨n, m.toName⟩] }
    | _ => .error s!"--exe expects NAME=MODULE, got {a}"
  | "--project" :: a :: r, o => parseArgs r { o with project := o.project ++ [a.toName] }
  | "--run" :: a :: r, o => parseArgs r { o with run := o.run ++ [a.toName] }
  | "--allow" :: a :: r, o => parseArgs r { o with allow := some ((o.allow.getD []) ++ [a.toName]) }
  | "--search" :: a :: r, o => parseArgs r { o with search := o.search ++ [(a : System.FilePath)] }
  | "--olean-dir" :: a :: r, o => parseArgs r { o with oleanDir := a }
  | a :: _, _ => .error s!"unknown argument {a}"

/-- The olean of module `m` under `dir`. -/
def oleanPath (dir : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (fun p c => p / c.toString) dir).addExtension "olean"

/-- Scan one executable: import its root, build the graph, check. -/
def scanExe (cfg : Config) (e : Exe) : IO Result := do
  let env ← importModules #[{ module := e.root }] {} (loadExts := false)
  let roots := #[`main] ++ startupRoots cfg env
  let r := check cfg (graphOf cfg env roots) roots
  return r

/-- Print one executable's result. -/
def report (cfg : Config) (verbose : Bool) (e : Exe) (r : Result) : IO Unit := do
  let allowed := cfg.allow.map (·.1)
  let mods := r.violations.foldl (fun (acc : Array Name) v =>
    if acc.contains v.module then acc else acc.push v.module) #[]
  let listedMods := mods.filter allowed.contains
  let unlisted := r.violations.filter (!allowed.contains ·.module)
  IO.println s!"capscan {e.name} ({e.root}): {r.reached} reachable constants, \
    {r.violations.size} violations ({unlisted.size} not allowlisted), \
    {listedMods.size} allowlisted modules still violating"
  for m in mods do
    let vs := r.violations.filter (·.module == m)
    let tag := if allowed.contains m then "allowlisted" else "VIOLATION"
    IO.println s!"  [{tag}] {m}: {vs.size}"
    let shown := if verbose || !allowed.contains m then vs else #[]
    for v in shown do
      let c := (privateToUserName? v.const).getD v.const
      IO.println s!"      {c} → {v.target} ({v.why})"
    if 0 < shown.size && shown.size < vs.size then IO.println s!"      … {vs.size - shown.size} more (--verbose)"

/-- Entry point. -/
def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => do IO.eprintln s!"capscan: {e}"; return 2
  if o.selftest then
    return if (← selftest) == 0 then 0 else 1
  let exes := if o.exes.isEmpty then shippedExes else o.exes
  let cfg : Config := {
    project := if o.project.isEmpty then `SafePdf :: shippedExes.map (·.root) else o.project
    run := if o.run.isEmpty then runPrefixes else o.run
    allow := match o.allow with
      | some l => l.map (·, "--allow")
      | none => if o.exes.isEmpty then allowlist else [] }
  initSearchPath (← findSysroot) o.search
  let t0 ← IO.monoMsNow
  let mut rs : Array (String × Result) := #[]
  let mut complete := true
  for e in exes do
    let p := oleanPath o.oleanDir e.root
    unless ← p.pathExists do
      IO.println s!"capscan {e.name}: SKIPPED, {p} not built (lake build +{e.root})"
      complete := false
      continue
    let r ← scanExe cfg e
    report cfg o.verbose e r
    rs := rs.push (e.name, r)
  let v := judge cfg rs complete
  for (m, k) in v.listed do
    let task := (cfg.allow.find? (·.1 == m)).map (·.2) |>.getD ""
    IO.println s!"  allowlist {m} ({task}): {k} violations{if k == 0 then (if complete then " — STALE, remove it" else " (not judged: an executable was skipped)") else ""}"
  let ms := (← IO.monoMsNow) - t0
  if !complete then
    IO.println "capscan: incomplete (an executable was skipped); stale entries not judged"
  if v.ok then
    IO.println s!"capscan: OK ({rs.size} executables, {v.listed.size} allowlisted modules, {ms} ms)"
    return (if complete then 0 else 2)
  else
    IO.println s!"capscan: FAILED: {v.unlisted.size} violations outside the allowlist, \
      {v.stale.size} stale allowlist entries ({ms} ms)"
    return 1

end Capscan

/-- Entry point of `lake env lean --run scripts/capscan.lean`. -/
def main (args : List String) : IO UInt32 := Capscan.run args
