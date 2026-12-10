import Std.Async.TCP

/-!
# Capscan fixture: planted network and `@[extern]` (task 17.3b; Plan.md §6 "Phase 17")

`main` reaches `Std.Async.TCP.Socket.Client.mk` and an own `@[extern]` declaration. The scan
must fail on both. Only an `.olean` is produced, so the C symbol never needs to exist.
-/

namespace CapscanFixture.BadNet

/-- An own C function: any project `@[extern]` is a capability primitive. -/
@[extern "capscan_fixture_hook"] opaque hook : IO Unit

/-- Planted violation: opens a TCP socket. -/
def dial : IO Unit := do
  let _ ← Std.Async.TCP.Socket.Client.mk
  pure ()

end CapscanFixture.BadNet

/-- Entry point. -/
def main (_ : List String) : IO UInt32 := do
  CapscanFixture.BadNet.dial
  CapscanFixture.BadNet.hook
  return 0
