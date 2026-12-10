import SafePdf.Shell.App.Viewer

/-!
# Entry point of the `viewer` executable (task 8.2a; Plan.md §6 Phase 8, §8, §10)

The native viewer shell (unverified). See `SafePdf.Shell.App.Viewer` and `docs/viewer.md`.

The bib-lean reader mode (`viewer --biblean`, tasks 10.1–10.4) was removed in task 17.10
(2026-12-10, Plan.md §6 "Phase 17 — Capability theorems": bib-lean is out of scope, so the
viewer opens no network connection).
-/

/-- Entry point of the `viewer` executable; its `main` (`apps/SafePdfViewer.lean`) calls it. -/
def SafePdf.Shell.App.main (args : List String) : IO UInt32 :=
  SafePdf.Shell.App.Viewer.main args
