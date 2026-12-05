import SafePdf.Shell.App.Main

/-!
# Root of the Tk `viewer-dev` executable (task 13.14a; ledger Decision 13.12, `docs/viewer.md`)

The development/test build of the Tk viewer: the same program as `viewer`
(`apps/SafePdfViewer.lean`), except that it sets `Fallback.devBuild` before anything runs, so
`SAFEPDF_VIEWER_WORKER=0` and a missing worker executable fall back to in-process rendering
(always said on the status line). Release builds ship `viewer`, which has no fallback unless
`Fallback.inReleaseBuilds` is flipped. Not a default target: `lake build viewer-dev`.
-/

/-- Entry point of the `viewer-dev` executable. -/
def main (args : List String) : IO UInt32 := do
  SafePdf.Shell.App.Fallback.devBuild.set true
  SafePdf.Shell.App.main args
