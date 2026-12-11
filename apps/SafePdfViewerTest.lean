import SafePdf.Shell.App.Smoke.Main

/-!
# Root of the `viewer-test` executable (task 17.4a; Plan.md §6 "Phase 17 — Capability theorems")

The Tk viewer plus its test drivers (smoke steps, the corpus driver's Tk `send`, their
environment variables; `SafePdf.Shell.App.Smoke.Main`). Used by `scripts/viewer-smoke.sh` and
`scripts/viewer-corpus.sh`; never shipped (ledger Decisions 17.1 §6, §8).
-/

/-- Entry point of the `viewer-test` executable. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.App.Viewer.Smoke.main args
