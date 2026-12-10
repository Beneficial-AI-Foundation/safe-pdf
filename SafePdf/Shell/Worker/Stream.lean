/-!
# Document worker: the client's raw stream read (task 12.2a; split out in task 17.2)

Plan.md §6 Phase 12 ("Restricted, stoppable document worker") and §6 "Phase 17 — Capability
theorems". The viewer's worker client (`SafePdf.Shell.Worker.Client`) reads the worker's
responses from a raw `IO.FS.Stream` with `readExact`. Task 17.2 moved the worker's own frame
I/O to `App` programs (`SafePdf.Shell.Worker.Wire`), so this helper is the only raw IO left of
the old wire module; it sits on the capability scan's allowlist until task 17.4b ports the
client to the effect layer and deletes it. The shipped worker does not reach it.
-/

namespace SafePdf.Shell.Worker

/-- Read exactly `n` bytes from `s`, in chunks of at most 1 MiB; fewer only at end of input.
The buffer grows with the data actually received (no up-front allocation of `n` bytes). -/
def readExact (s : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity (min n (1 <<< 20))
  while buf.size < n do
    let chunk ← s.read (min (n - buf.size) (1 <<< 20)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

end SafePdf.Shell.Worker
