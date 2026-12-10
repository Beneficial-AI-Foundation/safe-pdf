import SafePdf.Shell.Run.Read

/-!
# Capped file reads: re-export (tasks 12.1, 17.4c)

Plan.md §6 Phase 12 "Capped reads + true strict mode" and §6 "Phase 17 — Capability theorems".
The capped read (`Shell.Read.readFile`, `readWith`, `readHandle`) is the implementation of the
`Effect.Op.readFile` primitive and lives in the interpreter module `SafePdf.Shell.Run.Read`
(task 17.4c), the only place the capability scan allows file IO. This module only re-exports
it, so `import SafePdf.Shell.Read` keeps working for the callers not yet ported to the effect
layer (the viewer's `Save`/`Xfdf` until 17.4b, `Api.openFile`, the macOS FFI).
-/
