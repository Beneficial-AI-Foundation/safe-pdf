/-!
# Capscan fixture: planted startup IO (task 17.3b; Plan.md §6 "Phase 17")

`main` is pure, but an `initialize` reads the environment at startup. The scan roots every
project `[init]` function, so it must fail.
-/

namespace CapscanFixture.BadInit

/-- Planted violation: runs at module initialisation, not reachable from `main`. -/
initialize home : Option String ← IO.getEnv "HOME"

end CapscanFixture.BadInit

/-- Entry point (clean by itself). -/
def main (_ : List String) : IO UInt32 := pure 0
