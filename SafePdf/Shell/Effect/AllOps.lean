import SafePdf.Shell.Effect

/-!
# Programs whose every operation satisfies a predicate (task 17.2)

Plan.md §6 "Phase 17 — Capability theorems"; ledger Decisions "2026-12-10 (17.1)" §4, §5
(`worker_ops_stdio_only`).

`App.AllOps P p`: every operation node of the program tree `p` satisfies `P`, for every
result an operation may return (a `bind`'s continuation is quantified over all values, a
handler over all errors). It is a statement about the program **as a value**, so it holds for
a loop of any length that is written as a finite-depth recursion over a fuel argument.

`App.reach_allOps` carries it to the model semantics: when `P` admits no operation that starts
a thread (`fork`) or installs a Tk handler (`uiSetHandler`), every event of every reachable
trace of `p` (`App.Reach`, under any monitor configuration and for every oracle, i.e. every
input) is an operation satisfying `P`; there are no callbacks.

This module follows the Core rules: pure, no `partial`, no `!`, no `sorry`.
-/

namespace SafePdf.Shell.Effect

/-- A predicate on operations. -/
abbrev OpPred := (β : Type) → Op β → Prop

/-- **Every operation of the program tree satisfies `P`** (for every result of every
operation, every error reaching every handler). -/
def App.AllOps (P : OpPred) : {α : Type} → App α → Prop
  | _, .pure _ => True
  | _, .bind m f => App.AllOps P m ∧ ∀ x, App.AllOps P (f x)
  | _, .op o => P _ o
  | _, .throw _ => True
  | _, .tryCatch m h => App.AllOps P m ∧ ∀ e, App.AllOps P (h e)

/-- `pure` in `do` notation. -/
@[simp] theorem App.allOps_pure {P : OpPred} {α : Type} (a : α) :
    App.AllOps P (pure a : App α) := trivial

/-- `bind` in `do` notation. -/
@[simp] theorem App.allOps_bind {P : OpPred} {α β : Type} (m : App β) (f : β → App α) :
    App.AllOps P (m >>= f) ↔ App.AllOps P m ∧ ∀ x, App.AllOps P (f x) := Iff.rfl

/-- `App.exit`: one `exit` operation (its continuation is never reached). -/
@[simp] theorem App.allOps_exit {P : OpPred} {α : Type} (code : UInt8) :
    App.AllOps P (App.exit code : App α) ↔ P _ (Op.exit code) := by
  simp only [App.exit, App.AllOps]
  exact ⟨fun h => h.1, fun h => ⟨h, fun x => nomatch x⟩⟩

/-- Every continuation of a stack satisfies `App.AllOps P`. -/
def Stack.AllOps (P : OpPred) : {α β : Type} → Stack α β → Prop
  | _, _, .done => True
  | _, _, .bind f k => (∀ a, App.AllOps P (f a)) ∧ Stack.AllOps P k
  | _, _, .handle h k => (∀ e, App.AllOps P (h e)) ∧ Stack.AllOps P k

/-- A thread whose program, pending operation and continuation satisfy `P`. -/
def Thread.AllOps (P : OpPred) : Thread → Prop
  | .run p k => App.AllOps P p ∧ Stack.AllOps P k
  | .wait o k => P _ o ∧ Stack.AllOps P k

/-- An event is an operation's (issue, return, failure or refusal) and that operation satisfies
`P`; a callback never does. -/
def Event.OpSat (P : OpPred) : Event → Prop
  | .issue o | .ret o _ | .fail o _ | .refuse o _ => P _ o
  | .callback _ => False

/-- `P` admits no operation that starts a thread or installs a handler. -/
def OpPred.Closed (P : OpPred) : Prop :=
  ∀ (β : Type) (o : Op β), P β o → o.spawned = [] ∧ o.handlers = []

/-- Silent steps keep `Thread.AllOps`. -/
theorem Thread.Silent.allOps {P : OpPred} {t t' : Thread} (hs : Thread.Silent t t')
    (h : t.AllOps P) : t'.AllOps P := by
  cases hs <;> simp_all [Thread.AllOps, App.AllOps, Stack.AllOps]

/-- **Reachable configurations of a program all of whose operations satisfy a closed `P`**:
every thread satisfies `P`, no handler is installed, and every event of the trace is an
operation satisfying `P`. -/
theorem App.reach_allOps {α : Type} {P : OpPred} (hP : P.Closed) {mc : MonitorConfig}
    {p : App α} (hp : App.AllOps P p) {c : Config} (hr : App.Reach mc p c) :
    (∀ t ∈ c.threads, t.AllOps P) ∧ c.handlers = [] ∧ ∀ e ∈ c.trace, e.OpSat P := by
  induction hr with
  | start => simp [Thread.AllOps, hp, Stack.AllOps]
  | step _ hs ih =>
    obtain ⟨ht, hh, he⟩ := ih
    cases hs with
    | silent pre post t t' hm m tr hsil =>
      refine ⟨?_, hh, he⟩
      have hto : t.AllOps P := ht t (by simp)
      intro u hu
      simp only [List.mem_append, List.mem_cons] at hu
      rcases hu with hu | rfl | hu
      · exact ht u (by simp [hu])
      · exact hsil.allOps hto
      · exact ht u (by simp [hu])
    | finish pre post t hm m tr _ =>
      refine ⟨fun u hu => ht u ?_, hh, he⟩
      simp only [List.mem_append, List.mem_cons] at hu ⊢
      rcases hu with hu | hu <;> simp [hu]
    | issue pre post o k hm m tr _ =>
      have hto : (Thread.run (.op o) k).AllOps P := ht _ (by simp)
      simp only [Thread.AllOps, App.AllOps] at hto
      obtain ⟨hsp, hhd⟩ := hP _ o hto.1
      refine ⟨?_, by simpa [hhd] using hh, ?_⟩
      · intro u hu
        simp only [hsp, List.append_nil, List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact ht u (by simp [hu])
        · exact ⟨hto.1, hto.2⟩
        · exact ht u (by simp [hu])
      · intro e hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact he e hmem
        · exact hto.1
    | refuse pre post o k hm m tr why _ =>
      have hto : (Thread.run (.op o) k).AllOps P := ht _ (by simp)
      simp only [Thread.AllOps, App.AllOps] at hto
      refine ⟨?_, hh, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact ht u (by simp [hu])
        · exact ⟨trivial, hto.2⟩
        · exact ht u (by simp [hu])
      · intro e hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact he e hmem
        · exact hto.1
    | ret pre post o k hm m tr r =>
      have hto : (Thread.wait o k).AllOps P := ht _ (by simp)
      refine ⟨?_, hh, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact ht u (by simp [hu])
        · exact ⟨trivial, hto.2⟩
        · exact ht u (by simp [hu])
      · intro e hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact he e hmem
        · exact hto.1
    | fail pre post o k hm m tr err =>
      have hto : (Thread.wait o k).AllOps P := ht _ (by simp)
      refine ⟨?_, hh, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact ht u (by simp [hu])
        · exact ⟨trivial, hto.2⟩
        · exact ht u (by simp [hu])
      · intro e hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact he e hmem
        · exact hto.1
    | callback ts hm m tr h args hmem =>
      simp only at hh
      rw [hh] at hmem
      simp at hmem

/-- The trace form with a capability predicate: when every operation `P` admits has a
capability in `caps`, every event of every reachable trace has one. -/
theorem App.reach_caps {α : Type} {P : OpPred} (hP : P.Closed) (caps : List Capability)
    (hc : ∀ (β : Type) (o : Op β), P β o → o.cap ∈ caps) {mc : MonitorConfig}
    {p : App α} (hp : App.AllOps P p) {c : Config} (hr : App.Reach mc p c) :
    ∀ e ∈ c.trace, e.cap ∈ caps := by
  intro e he
  have h := (App.reach_allOps hP hp hr).2.2 e he
  cases e <;> simp_all [Event.OpSat, Event.cap]

end SafePdf.Shell.Effect
