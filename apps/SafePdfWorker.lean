import SafePdf.Shell.Worker.Main

/-!
# Root of the `worker` executable (tasks 12.2a, 12.2b; Plan.md §6 Phase 12)

Outside the `SafePdf` library for the reason in `apps/SafePdfInspect.lean`. The worker's code
stays in `SafePdf.Shell.Worker.Main`.
-/

/-- Entry point of the document worker. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.Worker.main args
