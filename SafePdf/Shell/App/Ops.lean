import SafePdf.Shell.Effect

/-!
# Small `App` helpers for the viewer and its worker client (task 17.4b)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §3.

The Tk viewer (`SafePdf.Shell.App.Viewer`) and its document-worker client
(`SafePdf.Shell.Worker.ClientApp`) are `App` programs. These are one-line wrappers of single
operations (`Op.getRef`, `Op.fork`, `Op.monoNanos`, …) with the names of the `IO` functions
they replace, so the ported code reads as before; each one is exactly one operation, so the
programs' traces are those of the operations written here. Nothing here performs IO.
-/

namespace SafePdf.Shell.Effect

/-- A new reference (`Op.newRef`). -/
def App.mkRef {α : Type} (a : α) : App (IO.Ref α) := App.perform (.newRef a)

/-- Read a reference (`Op.getRef`). -/
def App.getRef {α : Type} (r : IO.Ref α) : App α := App.perform (.getRef r)

/-- Write a reference (`Op.setRef`). -/
def App.setRef {α : Type} (r : IO.Ref α) (a : α) : App Unit := App.perform (.setRef r a)

/-- Atomically modify a reference (`Op.modifyGetRef`). -/
def App.modifyRef {α : Type} (r : IO.Ref α) (f : α → α) : App Unit :=
  App.perform (.modifyGetRef r fun a => ((), f a))

/-- Atomically modify a reference, returning a value (`Op.modifyGetRef`). -/
def App.modifyGetRef {α β : Type} (r : IO.Ref α) (f : α → β × α) : App β :=
  App.perform (.modifyGetRef r f)

/-- Monotonic time in nanoseconds (`Op.monoNanos`). -/
def App.monoNanosNow : App Nat := App.perform .monoNanos

/-- Monotonic time in milliseconds (`Op.monoNanos`). -/
def App.monoMsNow : App Nat := do return (← App.monoNanosNow) / 1000000

/-- Sleep `ms` milliseconds (`Op.sleep`). -/
def App.sleep (ms : UInt32) : App Unit := App.perform (.sleep ms)

/-- Run `p` as a task (`Op.fork`; `dedicated`: on its own thread). -/
def App.asTask {α : Type} (p : App α) (dedicated : Bool := false) :
    App (Task (Except IO.Error α)) :=
  App.perform (.fork p dedicated)

/-- Wait for a task (`Op.await`). -/
def App.wait {α : Type} (t : Task α) : App α := App.perform (.await t)

/-- Whether a task has finished (`Op.poll`). -/
def App.hasFinished {α : Type} (t : Task α) : App Bool := App.perform (.poll t)

/-- A new promise (`Op.newPromise`). -/
def App.newPromise {α : Type} [Nonempty α] : App (IO.Promise α) := App.perform .newPromise

/-- Resolve a promise (`Op.resolve`). -/
def App.resolve {α : Type} (p : IO.Promise α) (a : α) : App Unit := App.perform (.resolve p a)

/-- An environment variable of the fixed set (`Op.getEnv`). -/
def App.getEnv (k : EnvKey) : App (Option String) := App.perform (.getEnv k)

/-- A line on standard error (`Op.writeStderr`). -/
def App.eprintln (s : String) : App Unit := App.perform (.writeStderr (s.push '\n').toUTF8 true)

/-- A line on standard output (`Op.writeStdout`). -/
def App.println (s : String) : App Unit := App.perform (.writeStdout (s.push '\n').toUTF8 true)

/-- The elements of `xs` for which `f` holds (`Array.filterM` over `App`). -/
def App.filterM {α : Type} (xs : Array α) (f : α → App Bool) : App (Array α) := do
  let mut out := #[]
  for x in xs do
    if ← f x then out := out.push x
  return out

end SafePdf.Shell.Effect
