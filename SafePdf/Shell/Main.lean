import SafePdf.Shell.Inspect

/-- Entry point of the `inspect` executable (unverified shell). Its `main` is in
`apps/SafePdfInspect.lean`: an executable root inside the `SafePdf` library would be both a
library module and an executable root, which probe-lean (VeriLib's atomizer) rejects. -/
def SafePdf.Shell.inspectMain (args : List String) : IO UInt32 :=
  SafePdf.Shell.Inspect.run args
