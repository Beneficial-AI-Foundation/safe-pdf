import SafePdf.Shell.App.Main
import SafePdf.Shell.Run.Tk

/-!
# Root of the Tk `viewer` executable (task 8.2a; Plan.md §6 Phase 8, `docs/viewer.md`)

Outside the `SafePdf` library for the reason in `apps/SafePdfInspect.lean`. The viewer's code
stays in `SafePdf.Shell.App.Main`. Since task 17.4b (Plan.md §6 "Phase 17 — Capability
theorems") `main` runs the viewer's `App` program through the interpreter (`Run.run`) with the
Tk backend (`Run.Tk.backend`); the reference monitor knows the command line, so the file named
there is the only path the program may read without a dialog.
-/

/-- Entry point of the `viewer` executable. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.Run.run SafePdf.Shell.Run.Tk.backend { args } (SafePdf.Shell.App.main args)
