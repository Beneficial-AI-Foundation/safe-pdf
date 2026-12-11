import SafePdf.Shell.Views.Common
import SafePdf.Shell.Fonts
import SafePdf.Shell.Run
import SafePdf.Shell.Views.Summary
import SafePdf.Shell.Views.Objects
import SafePdf.Shell.Views.Resolve
import SafePdf.Shell.Views.Xref
import SafePdf.Shell.Views.Streams
import SafePdf.Shell.Views.Pages
import SafePdf.Shell.Views.Svg
import SafePdf.Shell.Views.Text
import SafePdf.Shell.Views.Raster
import SafePdf.Shell.Views.Signatures

/-!
# Inspector (unverified shell, Plan.md §6 MVP / visibility track)

The debug CLI that shows what the parser sees, one view at a time:

    inspect [--json] [--all] [--anchor=FILE]... [--anchor-dir=DIR]... [--view NAME] <file>... [view]
    inspect --list-views
    inspect --help

For each file it checks the size against `Limits.maxInputBytes` before reading, reads the
bytes, times `SafePdf.parseWith`, then runs the selected view (default `summary`).

**Adding a view.** Write `SafePdf/Shell/Views/<Name>.lean` defining a `View`, import it here
and append it to `views`. Nothing else changes.

**Effects** (task 17.4c, Plan.md §6 "Phase 17 — Capability theorems"). The inspector is an
`Effect.App` program (`main`), run by the interpreter `Run.run` with the monitor configured
with the command line and `cliOutputs` (`Shell.inspectMain`). Its grant flow:
* each input path is a command-line argument; `Op.cliGrant path false` mints its read grant,
  then the size and folder queries and the capped `Op.readFile` name that grant (a trailing
  argument is tested with `query .pathExists` after its own `cliGrant`);
* the `signatures` view's trust-anchor files are command-line arguments too
  (`--anchor=FILE`, repeatable): each is read through `Op.cliGrant FILE false`, which the
  monitor allows because an argument ends in `=FILE` (task 14.12b); an anchor folder
  (`--anchor-dir=DIR`, repeatable, task 14.22a) gets its read grant `Op.cliGrant DIR false`
  the same way, is listed by `Op.listDir` and its certificate files are read by
  `Op.readChild` under that grant (`Effect.listDir_justified`, `Effect.readChild_justified`);
* the output paths come from the output variables `SAFEPDF_RASTER_DIR`, `SAFEPDF_SVG_DIR`
  and `SAFEPDF_STREAM_OUT`: the value read by `Op.getEnv` is the only path `Op.cliGrant p true`
  may name, and writes go only to that file or directly inside that folder (`Cli.childGrant`);
* the substitute fonts (the `raster` view, `View.fonts`) are read once, by the startup
  exception `Op.startupFonts`, before any input; then `Op.endStartup`.
Everything else is stdout/stderr, the fixed environment variables and the clock.

**Exit codes.** 0 ok; 1 parse error; 2 usage or I/O error. With several files the exit code
is the maximum over the files.

**Trailing view argument.** With two or more positional arguments, the last one names a view
when it is not an existing path and contains neither `/` nor `.` (so `inspect a.pdf b.pdf`
inspects two files, and `inspect a.pdf bogus` reports an unknown view). `--view NAME` is
unambiguous.
-/

namespace SafePdf.Shell.Inspect

open SafePdf.Shell

/-- The view registry. Later phases append `objects`, `xref`, `streams`, `pages`, `svg`, ... -/
def views : List View :=
  [ Views.Summary.view, Views.Objects.view, Views.Resolve.view, Views.Xref.xrefView,
    Views.Xref.revisionsView, Views.Xref.repairView, Views.Streams.view, Views.Pages.view,
    Views.Pages.outlineView, Views.Svg.opsView, Views.Svg.svgView, Views.Text.view, Views.Raster.view,
    Views.Signatures.view ]

/-- The view used when none is named. -/
def defaultView : String := "summary"

/-- Look a view up by name. -/
def findView (name : String) : Option View :=
  views.find? (·.name == name)

/-- Usage text. -/
def usage : String :=
  "usage: inspect [--json] [--all] [--anchor=FILE]... [--anchor-dir=DIR]... [--view NAME] <file>... [view]
       inspect --list-views
       inspect --help

Runs a view (default: summary) on each file. Options:
  --json         machine-readable output (one JSON object per file, one line each)
  --all          show superseded definitions too (objects view)
  --anchor=FILE  a trust-anchor certificate file, DER or PEM (signatures view; repeatable)
  --anchor-dir=DIR  a folder of trust anchors: its files *.der, *.cer, *.crt, *.pem
                 (signatures view; repeatable; not recursive)
  --view NAME    select a view explicitly
  --list-views   list available views
  --help         show this text
A trailing positional argument names the view when it is not an existing path and
contains no '/' or '.'.
Exit codes: 0 ok, 1 parse error, 2 usage or I/O error (maximum over all files)."

/-- `name  description` lines for every registered view. -/
def viewListing : String :=
  let width := views.foldl (fun w v => max w v.name.length) 0
  "\n".intercalate (views.map fun v => s!"  {v.name}{String.ofList (List.replicate (width - v.name.length + 2) ' ')}{v.description}")

/-- Parsed command line. -/
structure Args where
  json : Bool := false
  all : Bool := false
  help : Bool := false
  listViews : Bool := false
  view : Option String := none
  /-- `--anchor=FILE` values, in order. -/
  anchors : List String := []
  /-- `--anchor-dir=DIR` values, in order. -/
  anchorDirs : List String := []
  positionals : List String := []

/-- Parse the command line; `.error msg` on a usage error. -/
def parseArgs : List String → Args → Except String Args
  | [], a => .ok { a with positionals := a.positionals.reverse, anchors := a.anchors.reverse,
                          anchorDirs := a.anchorDirs.reverse }
  | "--json" :: rest, a => parseArgs rest { a with json := true }
  | "--all" :: rest, a => parseArgs rest { a with all := true }
  | "--help" :: rest, a => parseArgs rest { a with help := true }
  | "-h" :: rest, a => parseArgs rest { a with help := true }
  | "--list-views" :: rest, a => parseArgs rest { a with listViews := true }
  | "--view" :: name :: rest, a => parseArgs rest { a with view := some name }
  | ["--view"], _ => .error "--view needs a view name"
  | arg :: rest, a =>
    if arg.startsWith "--anchor=" then
      let f := (arg.drop "--anchor=".length).toString
      if f.isEmpty then .error "--anchor= needs a file"
      else parseArgs rest { a with anchors := f :: a.anchors }
    else if arg.startsWith "--anchor-dir=" then
      let d := (arg.drop "--anchor-dir=".length).toString
      if d.isEmpty then .error "--anchor-dir= needs a directory"
      else parseArgs rest { a with anchorDirs := d :: a.anchorDirs }
    else if arg.startsWith "-" && arg != "-" then .error s!"unknown option '{arg}'"
    else parseArgs rest { a with positionals := arg :: a.positionals }

open SafePdf.Shell.Effect in
/-- Load the file of the read grant `g`: its size and whether it is a folder (metadata queries
on the granted path), then the shared capped read (`Op.readFile`, `Shell.Read.readFile`, task
12.1: at most `maxInputBytes + 1` bytes through a handle, so a file that grew since the size
query is still caught), and time the parse. `.error msg` on an I/O error. -/
def loadGrant (cfg : Config) (g : Grant) : App (Except String Input) :=
  App.tryCatch body fun e => pure (.error (toString e))
where
  /-- `loadGrant` without the error handler. -/
  body : App (Except String Input) := do
    let path := g.path
    let size : Nat ← App.perform (.query .size path)
    let dir : Bool ← App.perform (.query .isDir path)
    if dir then pure (.error "is a directory")
    else
      match ← App.perform (.readFile g cfg.limits.maxInputBytes .inputBytes) with
      | .error e =>
        pure (.ok { path, size, bytes := ByteArray.empty, result := .error e, parseNanos := 0 })
      | .ok bytes =>
        -- `App.lazy` evaluates the parse when the program reaches it, between the two clock
        -- reads, so the pure call cannot float past either of them.
        let (result, nanos) ← Cli.timed fun _ => SafePdf.parseWith cfg.limits bytes
        pure (.ok { path, size := max size bytes.size, bytes, result, parseNanos := nanos })

/-- Load the command-line input `path` (its read grant `Op.cliGrant path false`, then
`loadGrant`). -/
def loadApp (cfg : Config) (path : String) : Effect.App (Except String Input) := do
  loadGrant cfg (← Effect.App.perform (.cliGrant path false))

/-- **`IO` form of `loadApp`, for the viewer until task 17.4b ports it** (`Viewer.openPath`,
`Tests/CappedRead`): runs `loadApp` through the interpreter with a monitor whose command line
is `[path]`, so even this entry point reads only through a grant. -/
def load (cfg : Config) (path : String) : IO (Except String Input) :=
  Run.run Run.Backend.default { args := [path] } (loadApp cfg path)

/-- Run `view` on one file; returns that file's exit code. -/
def runFile (cfg : Config) (view : View) (path : String) : Effect.App UInt32 := do
  match ← loadApp cfg path with
  | .error msg =>
    Cli.eprintln s!"inspect: {path}: {msg}"
    return 2
  | .ok input =>
    view.run cfg input
    return match input.result with
      | .ok _ => 0
      | .error _ => 1

/-- Whether the command-line argument `arg` names an existing path (a metadata query on its
command-line grant). -/
def argExists (arg : String) : Effect.App Bool := do
  discard <| Effect.App.perform (.cliGrant arg false)
  let b : Bool ← Effect.App.perform (.query .pathExists arg)
  return b

/-- Does the last positional argument name a view rather than a file? -/
def isViewArg (arg : String) : Effect.App Bool := do
  if (findView arg).isSome then
    return !(← argExists arg)
  if arg.any (fun c => c == '/' || c == '.') then return false
  return !(← argExists arg)

/-- **The inspector CLI**, an effect-layer program (run by `Shell.inspectMain`). -/
def main (argv : List String) : Effect.App UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error msg =>
      Cli.eprintln s!"inspect: {msg}\n{usage}"
      return 2
  if args.help then
    Cli.println usage
    return 0
  if args.listViews then
    Cli.println viewListing
    return 0
  -- Split off a trailing view name.
  let (files, trailing) ← do
    match args.positionals.reverse with
    | last :: init@(_ :: _) =>
      if ← isViewArg last then pure (init.reverse, some last)
      else pure (args.positionals, none)
    | _ => pure (args.positionals, none)
  if files.isEmpty then
    Cli.eprintln usage
    return 2
  let viewName ← match args.view, trailing with
    | some v, some t =>
      if v != t then
        Cli.eprintln s!"inspect: conflicting views '{v}' and '{t}'"
        return 2
      pure v
    | some v, none => pure v
    | none, some t => pure t
    | none, none => pure defaultView
  let some view := findView viewName
    | Cli.eprintln s!"inspect: unknown view '{viewName}'; available views:\n{viewListing}"
      return 2
  let cfg : Config := { json := args.json, all := args.all, anchors := args.anchors,
                        anchorDirs := args.anchorDirs }
  -- The startup exception: the substitute fonts, before any input file.
  let cfg ← if view.fonts then do pure { cfg with subst := ← Fonts.substFontsApp cfg.limits }
    else pure cfg
  Effect.App.perform .endStartup
  let mut code : UInt32 := 0
  let mut first := true
  for path in files do
    if !first && !cfg.json then Cli.println ""
    first := false
    let c ← runFile cfg view path
    code := max code c
  return code

end SafePdf.Shell.Inspect
