import SafePdf.Shell.App.Viewer

/-!
# Entry point of the `viewer` executable (task 8.2a; Plan.md §6 Phase 8, §8, §10)

The native viewer shell (unverified). See `SafePdf.Shell.App.Viewer` and `docs/viewer.md`.

The bib-lean reader mode (`viewer --biblean`, tasks 10.1–10.4) was removed in task 17.10
(2026-12-10, Plan.md §6 "Phase 17 — Capability theorems": bib-lean is out of scope, so the
viewer opens no network connection).
-/

/-- The `viewer` executable's program; its `main` (`apps/SafePdfViewer.lean`) runs it through
the interpreter (task 17.4b). -/
def SafePdf.Shell.App.main (args : List String) : SafePdf.Shell.Effect.App UInt32 :=
  SafePdf.Shell.App.Viewer.main args
