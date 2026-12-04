import SafePdf.Shell.Worker.Probe

/-!
# Root of the test-only `worker-probe` executable (task 12.2b; Plan.md §6 Phase 12)

Outside the `SafePdf` library for the reason in `apps/SafePdfInspect.lean`. The probe's code
stays in `SafePdf.Shell.Worker.Probe`.
-/

/-- Entry point of `worker-probe` (child mode, or `--parent PDF`). -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.Worker.Probe.main args
