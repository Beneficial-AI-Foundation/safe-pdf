import SafePdf.Shell.Run
import SafePdf.Shell.App.Shim

/-!
# The Tk backend of the interpreter (task 17.4b)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §1, §3.

An interpreter module (`SafePdf.Shell.Run.*`, where the capability scan allows raw IO): the
`Run.Backend` of the Tk viewer, filled from the externs of `c/tk_shim.c`
(`SafePdf.Shell.App.Shim`). Only this module calls them in the shipped `viewer`.

* `uiInit`: `Tcl_Init`/`Tk_Init`, the belt (task 17.6: `exec`, `socket`, `send` deleted) and
  `::safepdf::emit`; `tclEval`, `photoPut`, `setEmitHandler`, `mainLoop`, `quit`.
* The dialogs render the viewer's own Tcl procedures by `DialogSpec.kind` / `ChoiceSpec.kind`
  (`::safepdf::askOpenPath`, `askSavePath`, `askXfdfSave`, `askAttachSave`, `askXfdfOpen`, `ask`,
  `choose`,
  defined by the viewer's constant setup script; their smoke-mode answers `::safepdf::autoPath`
  and `::safepdf::autoAnswer` stay as they were), else `tk_getOpenFile`/`tk_getSaveFile`. The
  answer becomes a grant in `Run.runPrim` (`Op.askOpen`/`askSave`) or mints one in the monitor
  (`Op.askChoice`), so a file the user picked is the only file the viewer can touch.
* `writable` is Tcl's `file writable`; `copyMode` copies a replaced file's permissions onto the
  temporary file of an atomic write (Tcl `file attributes -permissions`, Unix only). These Tcl
  calls happen here, inside the trusted interpreter: the program's own Tcl stream never names
  `file` (`Effect.tclStream_safe`).
-/

namespace SafePdf.Shell.Run.Tk

open SafePdf.Shell.Effect

/-- Evaluates a Tcl script, returning its result or throwing the Tcl error message. -/
def eval (script : String) : IO String := do
  let (status, result) ← SafePdf.Shell.App.Shim.tclEvalRaw script
  if status == 0 then return result
  throw <| IO.userError s!"Tcl error {status}: {result}"

/-- Evaluates one command of literal words (`Tcl.cmd`, every word quoted). -/
def cmd (words : List String) : IO String :=
  eval (App.Tcl.Script.render ⟨[App.Tcl.cmd words]⟩)

/-- Loads Tcl/Tk (the belt deletes `exec`, `socket`, `send`) and registers
`::safepdf::emit`. -/
def init : IO Unit := do
  SafePdf.Shell.App.Shim.tkInitRaw (← IO.appPath).toString
  SafePdf.Shell.App.Shim.registerEmit

/-- `-initialdir DIR`, when the spec has one. -/
def initialDir (spec : DialogSpec) : List String :=
  match spec.initialDir with
  | some d => ["-initialdir", d]
  | none => []

/-- The open dialog of `spec`. -/
def askOpen (spec : DialogSpec) : IO String :=
  match spec.kind with
  | "xfdf" => cmd ["::safepdf::askXfdfOpen", spec.initialDir.getD "."]
  | _ => cmd (["::safepdf::askOpenPath", "-parent", ".", "-title", spec.title] ++
      initialDir spec ++ spec.options)

/-- The save dialog of `spec`. -/
def askSave (spec : DialogSpec) : IO String :=
  let dir := spec.initialDir.getD "."
  let name := spec.initialFile.getD ""
  match spec.kind with
  | "saveAs" => cmd (["::safepdf::askSavePath", dir, name] ++ spec.options)
  | "xfdfExport" => cmd (["::safepdf::askXfdfSave", dir, name] ++ spec.options)
  | "attachment" => cmd (["::safepdf::askAttachSave", dir, name] ++ spec.options)
  | _ => cmd (["tk_getSaveFile", "-parent", ".", "-title", spec.title] ++ initialDir spec ++
      (match spec.initialFile with | some f => ["-initialfile", f] | none => []) ++ spec.options)

/-- The choice dialog of `spec`: a yes/no message box (`kind = "yesno"`, keys `yes`/`no`) or
the viewer's `::safepdf::choose`. -/
def askChoice (spec : ChoiceSpec) : IO String :=
  match spec.kind with
  | "yesno" => cmd ["::safepdf::ask", "yesno", spec.title, spec.msg]
  | _ => cmd (["::safepdf::choose", spec.title, spec.msg, spec.dflt, spec.cancel] ++
      spec.buttons.flatMap fun (k, l) => [k, l])

/-- Whether `path` is writable (Tcl `file writable`). -/
def writable (path : String) : IO Bool := return (← cmd ["file", "writable", path]) == "1"

/-- Copies the permissions of `target`, when it exists, onto `tmp` (Unix only; task 9.r2). A
failure aborts the atomic write (its temporary file is removed). -/
def copyMode (target : String) (tmp : System.FilePath) : IO Unit := do
  if (← cmd ["set", "::tcl_platform(platform)"]) != "unix" then return
  if !(← System.FilePath.pathExists target) then return
  let mode ← cmd ["file", "attributes", target, "-permissions"]
  discard <| cmd ["file", "attributes", tmp.toString, "-permissions", mode]

/-- **The Tk viewer's backend.** -/
def backend : Backend :=
  { uiInit := init
    tclEval := eval
    photoPut := SafePdf.Shell.App.Shim.photoPut
    setEmitHandler := SafePdf.Shell.App.Shim.setEmitHandler
    mainLoop := SafePdf.Shell.App.Shim.mainLoop
    quit := SafePdf.Shell.App.Shim.quit
    askOpen, askSave, askChoice, writable, copyMode }

end SafePdf.Shell.Run.Tk
