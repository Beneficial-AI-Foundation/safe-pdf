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
Tk viewer and `viewer --biblean`). `macos-ffi`: every `@[export]`ed constant of the C API's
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
closure is chosen at run time (a record of functions stored in a reference), only the code that
builds the record references its functions — so the release root not building it is the proof
that it cannot call them (how the in-process fallback stays out, `Fallback.install`).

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
    reason := "the GUI's `bytes ++ update` assembly of a save (C7 prefix by construction); not an entry point, listed by Decision 13.12" },
  { pat := .ns `SafePdf.Shell.App.Viewer.SmokeLocal
    reason := "smoke test only (SAFEPDF_VIEWER_SMOKE): compares the worker's text, links and render time with this process's"
    onlyVia := some `SafePdf.Shell.App.Viewer.smoke }]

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
  { name := "viewer", what := "release Tk viewer and viewer --biblean (apps/SafePdfViewer.lean)",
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
    that installs the in-process fallback (Fallback.install)"
  let ms := (← IO.monoMsNow) - t0
  for b in bad do IO.println s!"reach: VIOLATION {b}"
  if bad.isEmpty then
    IO.println s!"hygiene: reach scan OK ({ms} ms)"
    return 0
  IO.eprintln s!"reach: {bad.size} violation(s) ({ms} ms)"
  return 1

def main (args : List String) : IO UInt32 :=
  match args with
  | "--reach" :: rest => reachMain rest
  | mods => strictMain mods
