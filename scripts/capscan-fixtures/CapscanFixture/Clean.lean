import CapscanFixture.Run

/-!
# Capscan fixture: a clean executable (task 17.3b; Plan.md §6 "Phase 17")

`main` reaches files and the clock only through `CapscanFixture.Run`; refs and tasks are not
capabilities. The scan must pass.
-/

namespace CapscanFixture.Clean

/-- Pure work, reached from `main`. -/
def count (s : String) : Nat := s.length

/-- A partial loop (its code sits in `implemented_by`), still clean. -/
partial def spin (n : Nat) : IO Nat := if n == 0 then CapscanFixture.Run.now else spin (n - 1)

end CapscanFixture.Clean

/-- Entry point: everything effectful goes through `Run`. -/
def main (args : List String) : IO UInt32 := do
  let r ← IO.mkRef 0
  let t ← IO.asTask (pure 1)
  let s ← CapscanFixture.Run.readFile (args.headD "x")
  r.set (CapscanFixture.Clean.count s + (← CapscanFixture.Clean.spin 3))
  discard <| IO.wait t
  return 0
