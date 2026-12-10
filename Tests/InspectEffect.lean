import SafePdf.Shell.Inspect
import SafePdf.Shell.Run

/-!
# The inspector over the effect layer (task 17.4c)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §4–§5.

Runs the inspector's program `Inspect.main` through the interpreter, recording its trace, with
the inspector's monitor configuration (the command line, `cliOutputs`) and stdout/stderr in
buffers, and checks the grant flow:

* `summary` of a fixture: exit 0, **no refusal**, the file log is exactly the two metadata
  queries and the capped read of the command-line path, each after its `cliGrant`, and the
  view's text reaches stdout;
* `raster` (a view that needs fonts): the startup font read (`startupFonts`) comes before
  `endStartup`, which comes before the first file operation; no refusal;
* a missing input: exit 2, the error on stderr, no refusal;
* a trailing view name is tested with `pathExists` on its own command-line grant;
* the monitor refuses what the inspector never does: a write through a grant it did not mint,
  a writable grant of a path that is neither on the command line nor in an output variable,
  and a font read after startup.
-/

namespace SafePdf.Tests.InspectEffect

open SafePdf SafePdf.Shell SafePdf.Shell.Effect

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL inspect-effect: {what}"
  return 1

/-- The fixture inspected. -/
def fixture : String := "Tests/fixtures-subst/subst.pdf"

/-- Runs `Inspect.main argv` (recording) with the inspector's monitor configuration; the exit
code, the final run state, stdout and stderr. -/
def runInspect (argv : List String) : IO (UInt32 × Run.RunState × String × String) := do
  let out ← IO.mkRef {}
  let err ← IO.mkRef {}
  let backend : Run.Backend :=
    { stdout := pure (IO.FS.Stream.ofBuffer out), stderr := pure (IO.FS.Stream.ofBuffer err) }
  let ctx ← Run.Ctx.new backend { args := argv, cliOutputs := true } (record := true)
  let code ← ctx.run (Inspect.main argv)
  let text (r : IO.Ref IO.FS.Stream.Buffer) : IO String := do
    return (String.fromUTF8? (← r.get).data).getD ""
  return (code, ← ctx.state.get, ← text out, ← text err)

/-- The index of the first trace label starting with `p` (the trace length when none). -/
def firstIdx (tr : Array String) (p : String) : Nat :=
  (tr.findIdx? (·.startsWith p)).getD tr.size

/-- The suite. -/
def run : IO Nat := do
  let mut f := 0
  -- summary
  let (code, st, out, _) ← runInspect ["--view", "summary", fixture]
  f := f + (← check "summary: exit 0" (code == 0))
  f := f + (← check s!"summary: no refusal ({st.mon.refusals})" (st.mon.refusals == 0))
  f := f + (← check s!"summary: file log {reprStr st.mon.log}"
    (st.mon.log == [⟨.query, fixture⟩, ⟨.query, fixture⟩, ⟨.read, fixture⟩]))
  f := f + (← check "summary: cliGrant before the first query"
    (firstIdx st.trace s!"issue cliGrant {fixture} false" < firstIdx st.trace "issue query"))
  f := f + (← check "summary: stdout" (out.startsWith s!"file:       {fixture}\nsize:       "))
  f := f + (← check "summary: no font read" (firstIdx st.trace "issue startupFonts" == st.trace.size))
  -- raster: fonts at startup
  let (code, st, out, _) ← runInspect [fixture, "raster"]
  f := f + (← check "raster: exit 0" (code == 0))
  f := f + (← check s!"raster: no refusal ({st.mon.refusals})" (st.mon.refusals == 0))
  let iFonts := firstIdx st.trace "issue startupFonts"
  let iEnd := firstIdx st.trace "issue endStartup"
  let iRead := firstIdx st.trace "issue readFile"
  f := f + (← check s!"raster: fonts {iFonts} < endStartup {iEnd} < read {iRead}"
    (iFonts < iEnd && iEnd < iRead && iRead < st.trace.size))
  f := f + (← check "raster: trailing view tested on its own grant"
    (firstIdx st.trace "issue cliGrant raster false" < firstIdx st.trace "issue query pathExists raster"))
  f := f + (← check "raster: stdout" ((out.splitOn "total:").length == 2))
  -- a missing input
  let (code, st, _, err) ← runInspect ["/nonexistent/x.pdf"]
  f := f + (← check "missing: exit 2" (code == 2))
  f := f + (← check "missing: no refusal" (st.mon.refusals == 0))
  f := f + (← check "missing: stderr" (err.startsWith "inspect: /nonexistent/x.pdf: "))
  -- refusals: what the inspector never does
  let ctx ← Run.Ctx.new Run.Backend.default { args := [fixture], cliOutputs := true }
  let refused (p : App Unit) : IO Bool :=
    ctx.run (App.tryCatch (do p; pure false) fun _ => pure true)
  f := f + (← check "forged output grant refused"
    (← refused (Cli.writeFile ⟨"/tmp/safepdf-forged", .cliOutput⟩ "x".toUTF8)))
  f := f + (← check "output grant of an unnamed path refused"
    (← refused (discard <| Cli.outputGrant "/tmp/safepdf-unnamed")))
  f := f + (← check "the input's read grant is not writable"
    (← refused (do Cli.writeFile (← App.perform (.cliGrant fixture false)) "x".toUTF8)))
  f := f + (← check "font read after startup refused"
    (← refused (do App.perform .endStartup; discard <| App.perform (.startupFonts { noSubst := true }))))
  f := f + (← check s!"refusals counted ({(← ctx.state.get).mon.refusals})"
    ((← ctx.state.get).mon.refusals == 4))
  return f

end SafePdf.Tests.InspectEffect
