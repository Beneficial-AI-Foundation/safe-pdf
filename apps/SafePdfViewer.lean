import SafePdf.Shell.App.Main

/-!
# Root of the Tk `viewer` executable (task 8.2a; Plan.md §6 Phase 8, `docs/viewer.md`)

Outside the `SafePdf` library for the reason in `apps/SafePdfInspect.lean`. The viewer's code
stays in `SafePdf.Shell.App.Main`.
-/

/-- Entry point of the `viewer` executable. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.App.main args
