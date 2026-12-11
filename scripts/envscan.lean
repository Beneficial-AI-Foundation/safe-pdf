/-
Environment scan (Plan.md section 3 rule 3 and section 4 S1-S4, task 13.9) and reach guard (task
13.16), run by `scripts/check-hygiene.sh` after `scripts/axioms.lean`:

    lake env lean --run scripts/envscan.lean MODULE...
    lake env lean --run scripts/envscan.lean --reach [--modules M1,M2,...]

The module names are the strict modules, printed by `python3 -I scripts/hygiene.py modules`
(`Core/`, `Spec/`, `Repair`, `Api`, `Quarantine/`, `Shell/Worker/Protocol`), so the source scan
and this scan share one list.  The scan imports exactly those modules from the built `.olean`s
(`lake build` first) and inspects every constant they define, definitions as well as theorems:

* the axioms a constant depends on are within `propext`, `Classical.choice`, `Quot.sound`
  (so no `sorryAx`, no `Lean.ofReduceBool`/`native_decide`, no user axiom);
* no `axiom` declaration;
* no `@[extern]`, no `@[implemented_by]` (except `T.ctorIdx`, implemented by the generated
  `T.ctorIdx._impl`);
* no `unsafe` (or `partial`-safety) constant except the compiler-generated `T.ctorIdx._impl` and the `_unsafe_rec`
  twin of a terminating definition (how well-founded recursion compiles);
* no `partial` (an opaque constant with an `_unsafe_rec` twin);
* no `IO`, `BaseIO`, `EIO`, `ST`, `EST` in a type or in a definition body, except the entries of
  `ioAllowed` below (each with its reason).

It prints the counts and exits 1 when anything is found.  `ENVSCAN_LIB` (optional) names an extra
directory searched for `.olean`s first; the guard's self-test uses it for the fixtures.  This file
is outside the library and is never imported.

With `--reach` it is instead the **reach guard** of task 13.16 (section "Reach guard" below): no
path from the GUI roots to a parser, interpreter, renderer or writer entry point.

With `--caps` it is the **capability scan** of task 17.3b (section "Capability scan" below; it
was `scripts/capscan.lean` on main until the Phase 17 merge into Phase 13): the shipped
executables reach capability-bearing IO only through the interpreter `SafePdf.Shell.Run`.
`--caps --selftest` runs its synthetic-graph unit cases.

    lake env lean --run scripts/envscan.lean --caps [--selftest]
-/
import Lean
open Lean

/-- Constants of a strict module that may mention `IO` (the optional file helper of the library
facade; `Api.lean` documents it as the only `IO` of the module). -/
def ioAllowed : List Name := [`SafePdf.Api.openFile]

/-- Names whose occurrence in a type or body is the forbidden effect (S4). -/
def ioNames : List Name := [`IO, `BaseIO, `EIO, `ST, `EST]

def mentionsIO (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && ioNames.contains x.constName!).isSome

/-- Constants a constant's declaration refers to (type, value, constructors). -/
def refs (ci : ConstantInfo) : Array Name :=
  let ns := ci.type.getUsedConstants
  let ns := match ci with
    | .defnInfo v => ns ++ v.value.getUsedConstants
    | .thmInfo v => ns ++ v.value.getUsedConstants
    | .opaqueInfo v => ns ++ v.value.getUsedConstants
    | .inductInfo v => ns ++ v.ctors.toArray
    | .ctorInfo v => ns.push v.induct
    | .recInfo v => ns ++ v.all.toArray
    | _ => ns
  ns

/-- Axioms a constant depends on, memoised over the whole environment. -/
partial def axiomsOf (env : Environment) (n : Name) :
    StateM (Std.HashMap Name NameSet) NameSet := do
  if let some s := (← get)[n]? then return s
  -- cut recursion on self-references (recursors, inductive types and constructors)
  modify (·.insert n {})
  let some ci := env.find? n | return {}
  let mut acc : NameSet := {}
  if let .axiomInfo _ := ci then acc := acc.insert n
  for r in refs ci do
    if r != n then
      acc := (← axiomsOf env r).foldl (·.insert ·) acc
  modify (·.insert n acc)
  return acc

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def strictMain (mods : List String) : IO UInt32 := do
  if mods.isEmpty then
    IO.eprintln "envscan: no modules given (use scripts/check-hygiene.sh)"
    return 2
  let extra := match (← IO.getEnv "ENVSCAN_LIB") with
    | some d => [System.FilePath.mk d]
    | none => []
  initSearchPath (← findSysroot) extra
  let names := mods.map String.toName
  let env ← try importModules (names.toArray.map fun m => {module := m}) {} 0
    catch e =>
      IO.eprintln s!"envscan: cannot import the strict modules ({e}); run `lake build` first"
      return 2
  let strict : NameSet := names.foldl (·.insert ·) {}
  let mut bad : Array String := #[]
  let mut defs := 0
  let mut thms := 0
  let mut other := 0
  let mut impls := 0
  let mut twins := 0
  let mut partials := 0
  let mut memo : Std.HashMap Name NameSet := {}
  for (nm, ci) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? nm | continue
    let mn := env.header.moduleNames[mi.toNat]!
    unless strict.contains mn do continue
    let at_ := s!"{nm} ({mn})"
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => other := other + 1
    if let .axiomInfo _ := ci then
      bad := bad.push s!"{at_}: axiom declaration"
    -- axioms of the constant
    let (axs, memo') := (axiomsOf env nm).run memo
    memo := memo'
    let extraAx := axs.toList.filter (!allowedAxioms.contains ·)
    unless extraAx.isEmpty do
      bad := bad.push s!"{at_}: depends on disallowed axiom(s): {", ".intercalate (extraAx.map toString)}"
    if isExtern env nm then
      bad := bad.push s!"{at_}: @[extern]"
    -- partial: an opaque constant with an `_unsafe_rec` twin
    let isPartial := (match ci with | .opaqueInfo _ => true | _ => false)
      && env.contains (nm ++ `_unsafe_rec)
    if isPartial then
      partials := partials + 1
      bad := bad.push s!"{at_}: partial"
    else if let some tgt := Compiler.getImplementedBy? env nm then
      -- `T.ctorIdx` is compiled through the generated `T.ctorIdx._impl`
      unless nm.getString! == "ctorIdx" && tgt == nm ++ `_impl do
        bad := bad.push s!"{at_}: @[implemented_by] {tgt}"
    if ci.isUnsafe || ci.isPartial then
      let isIdx := nm.getString! == "_impl" && nm.getPrefix.getString! == "ctorIdx"
      let base := nm.getPrefix
      let isTwin := nm.getString! == "_unsafe_rec" && env.contains base
      if isIdx then impls := impls + 1
      else if isTwin then
        twins := twins + 1
        -- the twin of a `partial` is reported at the opaque constant
      else bad := bad.push s!"{at_}: unsafe"
    unless ioAllowed.contains nm do
      let inBody := match ci with
        | .defnInfo v => mentionsIO v.value
        | _ => false
      if mentionsIO ci.type || inBody then
        bad := bad.push s!"{at_}: IO/BaseIO/EIO/ST in a type"
  -- every module must have been seen (a module without constants would hide a typo)
  IO.println s!"envscan: {mods.length} strict modules, {defs} definitions, {thms} theorems, {other} other constants (inductives, constructors, recursors, opaque)"
  IO.println s!"envscan: {impls} ctorIdx._impl, {twins} _unsafe_rec twins (terminating definitions), {partials} partial"
  let sorted := bad.qsort (· < ·)
  for b in sorted do IO.println s!"envscan: {b}"
  if sorted.isEmpty then
    IO.println "hygiene: environment scan OK"
    return 0
  IO.eprintln s!"envscan: {sorted.size} violation(s)"
  return 1

/-! ## Reach guard (task 13.16, ledger Decision 13.12 "Document work leaves the GUI processes")

    lake env lean --run scripts/envscan.lean --reach                  (the GUI roots below)
    lake env lean --run scripts/envscan.lean --reach --modules M,...  (the guard's self-test)

From the GUI roots, no path in the call graph of the compiled definitions may lead to a parser,
interpreter, rasterizer or writer entry point (`targets`), except through an entry of
`exceptions` (each with its reason).

**Roots.** `viewer`: the `main` of `apps/SafePdfViewer.lean` (module `SafePdfViewer`, the release
Tk viewer). `macos-ffi`: every `@[export]`ed constant of the C API's
modules (`ffiModules` in `lakefile.lean`) and of their imports, except the test-only exports of
`testOnlyExports` (each checked to be unused by the Swift app). In both groups also every
`@[export]`ed constant and every `initialize` action of the `SafePdf*` modules the group imports
(those run, or can be called from C, without being referenced). Not a root: the development
build `viewer-dev` (`apps/SafePdfViewerDev.lean`), whose in-process fallback is the very thing
the release root must not reach (`SafePdf.Shell.App.Fallback.InProcess` is a target).

**Edges** (what compiled code can call): the constants in a definition's value (`def`, `opaque`,
`instance`, matchers, auxiliary definitions; instance arguments and structure projections appear
there as constants, so type-class dispatch is followed through the instance chosen at
elaboration), plus three compiler substitutions: the `@[implemented_by]` target (compiled
instead of the value; both are followed), the `_unsafe_rec` twin of a well-founded or `partial`
definition (the code that runs), and the `@[csimp]` replacement. Not followed: theorems and
types (erased; following them would only add false paths through statements), and the bodies
of `@[extern]` constants (C). The walk over-approximates (both branches of every `if`, every
closure created): a path it reports may be dead at run time, never the other way round. Where a
closure is chosen at run time (a record of functions passed in or stored in a reference), only
the code that builds the record references its functions — so the release root not building it
is the proof that it cannot call them (how the in-process fallback stays out: only `viewer-dev`'s
root builds `Viewer.Hooks.fallback`).

**Exceptions** stop the walk. For each one reached the scan prints how many of its constants were
reached and how many targets a walk on from them would reach (0: the exception is not
load-bearing); an exception with `onlyVia` must also be unreachable once that constant is removed.

**Targets** are matched by name (the open's namespace, the parsers, the interpreter, text
extraction, the renderers, the library open), and for the writer by type: a constant of
`SafePdf.Core.Write` whose type mentions a parsed document — the GUI keeps the marks' data types
and their layout arithmetic (`Write.Annots.Mark`, `inkBox`, `ftPad`), which the worker protocol
carries.

It prints the roots, the number of reachable definitions, every exception and whether it was
used, a shortest path for every target reached, and the run time; exit 1 on a path. A group whose
root modules are not built is skipped with a message (`scripts/check-hygiene.sh` builds them
first, `lake build +SafePdfViewer SafePdfFfi`).
-/

/-- A set of constants: exactly one name, every constant under a namespace, the constants of a
namespace whose last component starts with a string, every constant of a module, or the
constants under a namespace that take or return a parsed document (`Doc.Doc`, `Open.OpenDoc`
in their type). -/
inductive Pat where
  | exact (n : Name)
  | ns (n : Name)
  | strPrefix (pre : Name) (s : String)
  | module (m : Name)
  | docFns (pre : Name)

/-- The types of a parsed document: a constant whose type mentions one works on a parse. -/
def docTypes : List Name := [`SafePdf.Core.Doc.Doc, `SafePdf.Core.Open.OpenDoc]

def Pat.show : Pat → String
  | .exact n => toString n
  | .ns n => s!"{n}.*"
  | .strPrefix p s => s!"{p}.{s}*"
  | .module m => s!"module {m}"
  | .docFns p => s!"{p}.* on a Doc"

def Pat.matches (env : Environment) (n : Name) : Pat → Bool
  | .exact m => n == m
  | .ns m => m.isPrefixOf n && n != m
  | .strPrefix p s => n.getPrefix == p && (match n with
      | .str _ x => x.startsWith s
      | _ => false)
  | .module m => match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]? == some m
      | none => false
  | .docFns p => p.isPrefixOf n && n != p && (match env.find? n with
      | some ci => (ci.type.find? fun e => e.isConst && docTypes.contains e.constName!).isSome
      | none => false)

/-- **The entry points** the GUI roots must not reach (Decision 13.12): the open, the object
parser, the content interpreter and the page-level interpreters (text extraction), the page
renderers, the writer, the library facade's open, and the Tk viewer's in-process fallback (only
the development build installs it). -/
def targets : List (Pat × String) := [
  (.ns `SafePdf.Core.Open, "the open (Core.Open)"),
  (.exact `SafePdf.Core.ObjParse.parseObject, "the object parser"),
  (.exact `SafePdf.Core.ObjParse.parseIndirect, "the indirect-object parser"),
  (.exact `SafePdf.Parse.parseObjectAt, "the object parser (facade)"),
  (.exact `SafePdf.Core.Content.runBytes, "the content interpreter"),
  (.exact `SafePdf.Core.Text.extractDocPage, "page text extraction (interpreter)"),
  (.exact `SafePdf.Core.Annot.extractDocPageAnnots, "page text extraction with annotations (interpreter)"),
  (.strPrefix `SafePdf.Core.Raster.Glyph "renderDocPage", "the page renderer"),
  (.strPrefix `SafePdf.Core.Raster.Glyph "renderPage", "the page renderer"),
  (.exact `SafePdf.Core.Write.Incremental.writeAnnots, "the writer"),
  (.docFns `SafePdf.Core.Write, "the writer (Write.Annots, Write.Incremental on a parsed document)"),
  (.exact `SafePdf.Api.openBytes, "the library open"),
  (.ns `SafePdf.Shell.App.Fallback.InProcess, "the Tk in-process fallback (viewer-dev only)")]

/-- An allowed way through: reaching a constant of `pat` is fine and the walk does not go on from
it. With `onlyVia := some v`, the constant must also become unreachable once `v` is removed
(it may be reached only through `v`). -/
structure Allowed where
  pat : Pat
  reason : String
  onlyVia : Option Name := none

/-- **The exceptions** (Decision 13.12 and the refinements of 13.14a/b, 13.15, 13.16). -/
def exceptions : List Allowed := [
  { pat := .module `SafePdf.Shell.App.Xfdf
    reason := "XFDF import/export: parses XFDF bytes, not the PDF, under Xfdf.Limits (Decision 13.12)" },
  { pat := .exact `ByteArray.append
    reason := "the GUI's `bytes ++ update` assembly of a save (C7 prefix by construction); not an entry point, listed by Decision 13.12" }]

/-- Exports left out of the roots: (constant, the C function that wraps it, reason). Each is
checked to be absent from the Swift app (`macos/App`). -/
def testOnlyExports : List (Name × String × String) := [
  (`SafePdf.Shell.Ffi.V2.testRender, "safepdf_test_render_sync",
    "test only: macos/tests/core_test.c compares the worker's pixels with this process's renderer")]

/-- A group of roots. -/
structure Group where
  name : String
  what : String
  modules : List Name
  /-- Named roots (must exist). -/
  roots : List Name := []
  /-- Every definition of `modules` themselves is a root (the self-test's fixture trees). -/
  allDefs : Bool := false

/-- The C API's modules (`ffiModules` in `lakefile.lean`). -/
def ffiModules : List Name :=
  [`SafePdf.Shell.Ffi, `SafePdf.Shell.FfiView, `SafePdf.Shell.FfiMarks, `SafePdf.Shell.FfiSelect]

def defaultGroups : List Group := [
  { name := "viewer", what := "release Tk viewer (apps/SafePdfViewer.lean)",
    modules := [`SafePdfViewer], roots := [`main] },
  { name := "macos-ffi", what := "macOS C API, every @[export] (lake build macosFfi)",
    modules := ffiModules }]

/-- The module indices imported, directly or not, by `mods` (with `mods`). -/
def closure (env : Environment) (mods : List Name) : Std.HashSet Nat := Id.run do
  let mut idx : Std.HashMap Name Nat := {}
  let mut k := 0
  for n in env.header.moduleNames do
    idx := idx.insert n k
    k := k + 1
  let mut seen : Std.HashSet Nat := {}
  let mut stack : Array Nat := mods.toArray.filterMap (idx[·]?)
  while stack.size > 0 do
    let i := stack.back!
    stack := stack.pop
    if seen.contains i then continue
    seen := seen.insert i
    if let some md := env.header.moduleData[i]? then
      for imp in md.imports do
        if let some j := idx[imp.module]? then
          unless seen.contains j do stack := stack.push j
  return seen

/-- What compiled code of `n` can call (see the section doc). Only definitions and opaque
constants are walked; theorems, types, constructors and recursors are not. -/
def edges (env : Environment) (csimp : Std.HashMap Name Name) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out : Array Name := match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | _ => #[]
  if let some t := Compiler.getImplementedBy? env n then out := out.push t
  let twin := n ++ `_unsafe_rec
  if env.contains twin then out := out.push twin
  if let some t := csimp[n]? then out := out.push t
  return out.filter fun m => match env.find? m with
    | some (.defnInfo _) | some (.opaqueInfo _) => true
    | _ => false

/-- Breadth-first walk from `roots`, not entering `blocked`: the parent of every constant
reached (roots map to themselves); the walk does not go on from a constant where `stop` holds. -/
def walk (env : Environment) (csimp : Std.HashMap Name Name) (roots : Array Name)
    (stop : Name → Bool) (blocked : Option Name := none) : Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  for r in roots do
    unless parent.contains r || some r == blocked do
      parent := parent.insert r r
      queue := queue.push r
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if stop n then continue
    for m in edges env csimp n do
      unless parent.contains m || some m == blocked do
        parent := parent.insert m n
        queue := queue.push m
  return parent

/-- The path from a root to `n` in a walk's parent map. -/
def pathTo (parent : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut cur := n
  for _ in [0:100000] do
    match parent[cur]? with
    | some p =>
      if p == cur then break
      out := p :: out
      cur := p
    | none => break
  return out

/-- Whether any file under `dir` (recursively) contains `needle`. -/
partial def dirMentions (dir : System.FilePath) (needle : String) : IO Bool := do
  if !(← dir.pathExists) then return false
  for e in ← dir.readDir do
    if ← e.path.isDir then
      if ← dirMentions e.path needle then return true
    else
      let t ← try IO.FS.readFile e.path catch _ => pure ""
      if (t.splitOn needle).length > 1 then return true
  return false

def oleanExists (m : Name) : IO Bool := do
  try
    let p ← findOLean m
    p.pathExists
  catch _ => return false

def reachMain (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let extra := match (← IO.getEnv "ENVSCAN_LIB") with
    | some d => [System.FilePath.mk d]
    | none => []
  initSearchPath (← findSysroot) extra
  let groups0 : List Group ← match args with
    | [] => pure defaultGroups
    | ["--modules", ms] =>
      let mods := ((ms.splitOn ",").filter (!·.isEmpty)).map String.toName
      pure [{ name := "fixture", what := "every definition of the given GUI modules (self-test)",
              modules := mods, allDefs := true }]
    | _ =>
      IO.eprintln "usage: envscan --reach [--modules M1,M2,...]"
      return 2
  let mut groups : List Group := []
  for g in groups0 do
    let mut missing : List Name := []
    for m in g.modules do
      unless ← oleanExists m do missing := missing ++ [m]
    if missing.isEmpty then groups := groups ++ [g]
    else
      IO.println s!"reach: group {g.name} SKIPPED: not built: {missing} \
        (scripts/check-hygiene.sh builds `+SafePdfViewer SafePdfFfi` first)"
  if groups.isEmpty then
    IO.eprintln "reach: no group could be scanned"
    return 2
  let allMods := groups.foldl (fun acc g => acc ++ g.modules) []
  let env ← try importModules (allMods.toArray.map fun m => {module := m}) {} 0
    catch e =>
      IO.eprintln s!"reach: cannot import the GUI modules ({e}); run `lake build` first"
      return 2
  let csimp : Std.HashMap Name Name :=
    (Compiler.CSimp.ext.getState env).map.toList.foldl (init := {}) fun m (k, e) => m.insert k e.toDeclName
  -- the constants of every module
  let mut byMod : Std.HashMap Nat (Array Name) := {}
  for (nm, _) in env.constants.map₁.toList do
    if let some mi := env.getModuleIdxFor? nm then
      byMod := byMod.alter mi.toNat fun | some a => some (a.push nm) | none => some #[nm]
  let isTarget (n : Name) : Option String :=
    (targets.find? fun (p, _) => p.matches env n).map (·.2)
  let excOf (n : Name) : Option Allowed := exceptions.find? fun x => x.pat.matches env n
  let stop (n : Name) : Bool := (isTarget n).isSome || (excOf n).isSome
  let testOnly : List Name := testOnlyExports.map (·.1)
  let mut bad : Array String := #[]
  let mut excUsed : Std.HashMap String (List String) := {}
  for (c, wrapper, _) in testOnlyExports do
    if ← dirMentions "macos/App" wrapper then
      bad := bad.push s!"test-only export {c} ({wrapper}) is used by the Swift app (macos/App)"
  for g in groups do
    let cl := closure env g.modules
    let own : List Nat := g.modules.filterMap fun m => env.header.moduleNames.idxOf? m
    let mut roots : Array Name := #[]
    let mut nNamed := 0
    let mut nExports := 0
    let mut nInits := 0
    let mut nDefs := 0
    let mut skippedTest : Array Name := #[]
    for r in g.roots do
      if env.contains r then
        roots := roots.push r
        nNamed := nNamed + 1
      else bad := bad.push s!"{g.name}: root {r} not found"
    for i in cl do
      let mn := env.header.moduleNames[i]!
      unless mn.toString.startsWith "SafePdf" do continue
      for c in byMod[i]?.getD #[] do
        if (getExportNameFor? env c).isSome then
          if testOnly.contains c then skippedTest := skippedTest.push c
          else
            roots := roots.push c
            nExports := nExports + 1
        if let some f := getInitFnNameFor? env c then
          roots := roots.push f
          nInits := nInits + 1
        else if isIOUnitInitFn env c then
          roots := roots.push c
          nInits := nInits + 1
        if g.allDefs && own.contains i then
          if let some (.defnInfo _) := env.find? c then
            roots := roots.push c
            nDefs := nDefs + 1
    let parent := walk env csimp roots stop
    let defsNote := if g.allDefs then s!", {nDefs} definitions of the modules" else ""
    IO.println s!"reach: group {g.name} ({g.what}): {cl.size} modules imported; roots: \
      {nNamed} named {g.roots}, {nExports} @[export], {nInits} initialize{defsNote}; \
      {parent.size} definitions reachable"
    for c in skippedTest do
      IO.println s!"reach:   left out of the roots (test-only export): {c}"
    let mut hits : Array (Name × String) := #[]
    let mut excHere : Std.HashMap String (Array Name) := {}
    for (n, _) in parent.toList do
      if let some w := isTarget n then hits := hits.push (n, w)
      else if let some x := excOf n then
        excHere := excHere.alter x.pat.show fun
          | some a => some (a.push n)
          | none => some #[n]
    for x in exceptions do
      let some ns := excHere[x.pat.show]? | continue
      -- whether the exception is load-bearing: the targets a walk on from it would reach
      let beyond := walk env csimp (ns.foldl (fun acc n => acc ++ edges env csimp n) #[])
        (fun n => (isTarget n).isSome)
      let behind := (beyond.toList.filter fun (n, _) => (isTarget n).isSome).length
      let note := s!"{g.name} ({ns.size} constants reached; through them {behind} target(s))"
      excUsed := excUsed.alter x.pat.show fun
        | some l => some (l ++ [note])
        | none => some [note]
      if let some v := x.onlyVia then
        let p2 := walk env csimp roots stop (blocked := some v)
        if let some n := ns.find? p2.contains then
          bad := bad.push s!"{g.name}: exception {x.pat.show} reached without {v}: \
            {" → ".intercalate ((pathTo p2 n).map toString)}"
    for (n, w) in hits.qsort (fun a b => a.1.toString < b.1.toString) do
      bad := bad.push s!"{g.name}: reaches {n} ({w}): {" → ".intercalate ((pathTo parent n).map toString)}"
  IO.println s!"reach: {targets.length} target patterns: {", ".intercalate (targets.map (·.1.show))}"
  for x in exceptions do
    let used := match excUsed[x.pat.show]? with
      | some gs => s!"used by {", ".intercalate gs}"
      | none => "not reached"
    let via := match x.onlyVia with | some v => s!" (only via {v})" | none => ""
    IO.println s!"reach: exception {x.pat.show}{via}: {used} — {x.reason}"
  for (c, wrapper, why) in testOnlyExports do
    IO.println s!"reach: test-only export {c} ({wrapper}): not a root, not in macos/App — {why}"
  IO.println "reach: not a root: viewer-dev (apps/SafePdfViewerDev.lean), the development build \
    that hands the viewer the in-process fallback (Viewer.Hooks.fallback); viewer-test \
    (apps/SafePdfViewerTest.lean), the test executable with the smoke steps (since the Phase 17 \
    merge the smoke test's in-process comparisons live there, not in the release program)"
  let ms := (← IO.monoMsNow) - t0
  for b in bad do IO.println s!"reach: VIOLATION {b}"
  if bad.isEmpty then
    IO.println s!"hygiene: reach scan OK ({ms} ms)"
    return 0
  IO.eprintln s!"reach: {bad.size} violation(s) ({ms} ms)"
  return 1


/-!
## Capability scan (`--caps`; task 17.3b, Plan.md §6 "Phase 17 — Capability theorems")

Folded into this file on 2026-12-11 when Phase 17 (on main) was merged into Phase 13 (ledger
Decision 17.1 (a): whichever of the two scans landed second folds them).

Ledger Decisions "2026-12-10 (17.1)" §1, §6 and §7. Phase 17 makes the shell's effects Lean
values (`SafePdf.Shell.Effect`) run by one trusted interpreter (`SafePdf.Shell.Run`, plus any
`SafePdf.Shell.Run.*` submodule). This scan enforces, on every hygiene run, that the shipped
executables reach capability-bearing IO **only** through that interpreter. 

Run from the repository root after the executables' root modules are built:

    lake env lean --run scripts/envscan.lean --caps              # scan viewer, worker, inspect
    lake env lean --run scripts/envscan.lean --caps --selftest   # synthetic-graph unit cases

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

namespace Capscan

open Lean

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
  -- (empty since task 17.4b: every shipped executable reaches capability IO only through Run)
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

/-- Entry point: `--reach` (the reach guard), `--caps` (the capability scan), otherwise the
environment scan of the strict modules. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "--reach" :: rest => reachMain rest
  | "--caps" :: rest => Capscan.run rest
  | mods => strictMain mods
