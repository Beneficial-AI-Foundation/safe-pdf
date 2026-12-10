/-!
# Capscan fixture: the interpreter (task 17.3b; Plan.md §6 "Phase 17")

Plays the role of `SafePdf.Shell.Run`: capability IO is allowed here. Compiled into a temporary
directory by `scripts/capscan-fixtures/run.sh`; never part of the build.
-/

namespace CapscanFixture.Run

/-- The one file read, inside the interpreter. -/
def readFile (p : System.FilePath) : IO String := IO.FS.readFile p

/-- A clock read, inside the interpreter. -/
def now : IO Nat := IO.monoNanosNow

end CapscanFixture.Run
