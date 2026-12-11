import SafePdf.Shell.App.Main
import SafePdf.Shell.App.Fallback
import SafePdf.Shell.Run.Tk

/-!
# Root of the Tk `viewer-dev` executable (tasks 13.14a, 13.16; ledger Decision 13.12, `docs/viewer.md`)

The development/test build of the Tk viewer: the same program as `viewer`
(`apps/SafePdfViewer.lean`), run by the same interpreter, except that it hands the viewer the
in-process operations (`Viewer.Hooks.fallback := Fallback.InProcess.ops`), so
`SAFEPDF_VIEWER_WORKER=0` and a missing worker executable fall back to in-process rendering
(always said on the status line). Release builds ship `viewer`, whose `main` never references
them (13.16's reach guard checks it). Not a default target: `lake build viewer-dev`.
-/

/-- Entry point of the `viewer-dev` executable. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.Run.run SafePdf.Shell.Run.Tk.backend { args }
    (SafePdf.Shell.App.Viewer.main args { fallback := some SafePdf.Shell.App.Fallback.InProcess.ops })
