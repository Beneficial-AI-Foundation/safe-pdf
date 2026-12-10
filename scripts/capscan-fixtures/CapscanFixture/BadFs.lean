import CapscanFixture.Run

/-!
# Capscan fixture: planted file read (task 17.3b; Plan.md §6 "Phase 17")

`main` reaches `IO.FS.readFile` through a `partial def` outside `Run` (the read sits in the
`implemented_by` body). The scan must fail, naming `CapscanFixture.BadFs.slurp`.
-/

namespace CapscanFixture.BadFs

/-- Planted violation: a raw file read outside the interpreter, inside a partial def. -/
partial def slurp (ps : List System.FilePath) (acc : String) : IO String :=
  match ps with
  | [] => pure acc
  | p :: rest => do slurp rest (acc ++ (← IO.FS.readFile p))

end CapscanFixture.BadFs

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  let s ← CapscanFixture.BadFs.slurp (args.map System.FilePath.mk) ""
  return s.length.toUInt32
