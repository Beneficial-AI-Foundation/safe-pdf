import SafePdf.Shell.Main

/-!
# Root of the `inspect` executable (Plan.md §10 `SafePdf/Shell/`)

Executable roots live in `apps/`, outside the `SafePdf` library: Lake counts every module
under a library's root as that library's module (`LeanLibConfig.isBuildableModule`), so a root
under `SafePdf/` would be both a library module and an executable root, which probe-lean
(VeriLib's atomizer) rejects. The code stays in `SafePdf.Shell.Main`.
-/

/-- Entry point of the `inspect` executable. -/
def main (args : List String) : IO UInt32 :=
  SafePdf.Shell.inspectMain args
