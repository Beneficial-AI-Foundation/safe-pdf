import SafePdf.Core.Content.Ops

/-!
# The resumable content tokenizer is the reference tokenizer (task 13.34)

Plan.md §5.1 (implementation proven equal to its specification), §6 Phase 5. Task 13.29 made
`Core.Content.Ops.tokenize` linear on runs of unclosed brackets: a parse that runs out of depth
leaves a continuation (`Ops.Cont`) from which the next bracket's parse is resumed by the frame
machine `Ops.go` instead of re-parsed from scratch. This file proves the result unchanged:
`tokenize_eq_tokenizeRef : tokenize limits bytes = tokenizeRef limits bytes`, for every input and
every limit.

## The simulation

* `den g pos cur ps` is what the recursive parser (`ObjParse.parseArray`/`parseDict`) computes
  from a machine state: the innermost frame `cur` read on from `pos` with fuel `g`, its result
  handed to the open frames `ps` (innermost first) with fuel `g + 1`, `g + 2`, … (`unwind`).
* `go_sim`: the machine `go F` agrees with `den` at the bottom frame's fuel `F - 1 - |ps|`
  (`Agree`: same object and end, same error, and a depth failure exactly where the reference
  reports `Error.limitExceeded .objectDepth`).
* The **continuation invariant** (`InvAll`): for every way of dropping the `k ≥ 1` outermost
  open frames, a fresh parse (`fresh`, i.e. `parseObjTok` with fuel `F`) at the outermost frame
  left reaches the current state with every fuel `k` higher (`Reach`). It holds vacuously at the
  start, is kept by every machine step (each step of the reference is the same at any fuel that
  lets a bracket open), and at a depth failure gives exactly what `mkCont` keeps (`Valid`): the
  open frames minus the outermost plus the bracket about to open are what a fresh parse at the
  continuation's root rebuilds.
* `operand_sim`, `stepK_sim`, `runK_eq_runRef`: a valid continuation (or none) makes `operand`
  `parseObjTok`, `stepK` `step`, and `runK` `runRef`; the continuations kept stay valid.
-/

namespace SafePdf.Core.Content.Ops

open SafePdf

/-! ## Frame deque as a list -/

/-- The open frames, innermost first. -/
def FrameDeque.toList (d : FrameDeque) : List Parent := d.back ++ d.front.reverse

/-- The size field counts the frames. -/
def FrameDeque.WF (d : FrameDeque) : Prop := d.size = d.front.length + d.back.length

/-- Under `WF`, the size is the number of frames. -/
theorem FrameDeque.size_eq {d : FrameDeque} (h : d.WF) : d.size = d.toList.length := by
  unfold FrameDeque.WF at h
  simp only [FrameDeque.toList, List.length_append, List.length_reverse]
  omega

/-- The empty deque. -/
theorem FrameDeque.empty_toList : FrameDeque.empty.toList = [] := rfl

/-- The empty deque is well formed. -/
theorem FrameDeque.empty_wf : FrameDeque.empty.WF := rfl

/-- Pushing an innermost frame. -/
theorem FrameDeque.pushInner_toList (d : FrameDeque) (p : Parent) :
    (d.pushInner p).toList = p :: d.toList := rfl

/-- Pushing keeps `WF`. -/
theorem FrameDeque.pushInner_wf {d : FrameDeque} (h : d.WF) (p : Parent) :
    (d.pushInner p).WF := by
  unfold FrameDeque.WF at *
  simp only [FrameDeque.pushInner, List.length_cons]
  omega

/-- Popping fails only on no frames. -/
theorem FrameDeque.popInner_none {d : FrameDeque} (h : d.popInner = none) : d.toList = [] := by
  obtain ⟨f, b, n⟩ := d
  cases b with
  | cons p' bs => simp [FrameDeque.popInner] at h
  | nil =>
    simp only [FrameDeque.popInner] at h
    split at h
    · simp at h
    · rename_i hr
      have h1 : f.reverse = (f.drop (f.length / 2)).reverse ++ (f.take (f.length / 2)).reverse := by
        rw [← List.reverse_append, List.take_append_drop]
      have h2 : f.take (f.length / 2) = [] := by
        rw [List.reverse_eq_nil_iff] at hr
        rw [List.drop_eq_nil_iff] at hr
        rw [List.take_eq_nil_iff]
        omega
      simp [FrameDeque.toList, h1, hr, h2]

/-- Popping returns the innermost frame and the rest. -/
theorem FrameDeque.popInner_some {d d' : FrameDeque} {p : Parent} (hw : d.WF)
    (h : d.popInner = some (p, d')) :
    d.toList = p :: d'.toList ∧ d'.WF ∧ d.size = d'.size + 1 := by
  obtain ⟨f, b, n⟩ := d
  unfold FrameDeque.WF at hw
  simp only at hw
  cases b with
  | cons p' bs =>
    simp only [FrameDeque.popInner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [FrameDeque.toList, List.cons_append, FrameDeque.WF, List.length_cons] at *
    exact ⟨by simp, by omega, by omega⟩
  | nil =>
    simp only [FrameDeque.popInner] at h
    split at h
    · rename_i p' bs hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : f.reverse = (f.drop (f.length / 2)).reverse ++ (f.take (f.length / 2)).reverse := by
        rw [← List.reverse_append, List.take_append_drop]
      have hl : (f.drop (f.length / 2)).length = bs.length + 1 := by
        rw [← List.length_reverse, hr, List.length_cons]
      have hl2 : f.length = (f.take (f.length / 2)).length + (f.drop (f.length / 2)).length := by
        rw [← List.length_append, List.take_append_drop]
      simp only [FrameDeque.toList, List.nil_append, h1, hr, List.cons_append, FrameDeque.WF,
        List.length_nil] at *
      exact ⟨by simp, by omega, by omega⟩
    · simp at h

/-- `norm` keeps the frames. -/
theorem FrameDeque.norm_toList (d : FrameDeque) : d.norm.toList = d.toList := by
  obtain ⟨f, b, n⟩ := d
  unfold FrameDeque.norm
  split
  · rename_i hf
    simp only at hf
    subst hf
    simp [FrameDeque.toList, List.take_append_drop]
  · rfl

/-- `norm` keeps `WF`. -/
theorem FrameDeque.norm_wf {d : FrameDeque} (h : d.WF) : d.norm.WF := by
  obtain ⟨f, b, n⟩ := d
  unfold FrameDeque.norm
  split
  · rename_i hf
    simp only at hf
    subst hf
    unfold FrameDeque.WF at *
    simp only [List.length_reverse, List.length_nil] at *
    have : b.length = (b.take (b.length / 2)).length + (b.drop (b.length / 2)).length := by
      rw [← List.length_append, List.take_append_drop]
    omega
  · exact h

/-- After `norm`, an empty front means no frames. -/
theorem FrameDeque.norm_front {d : FrameDeque} (h : d.norm.front = []) : d.toList = [] := by
  obtain ⟨f, b, n⟩ := d
  unfold FrameDeque.norm at h
  split at h
  · rename_i hf
    simp only at hf h
    subst hf
    rw [List.reverse_eq_nil_iff, List.drop_eq_nil_iff] at h
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [FrameDeque.toList, this]
  · rename_i hf
    simp only at h hf
    obtain ⟨⟩ := f
    · exact (hf rfl).elim
    · simp at h

/-- `dropOuter` drops the outermost frame. -/
theorem FrameDeque.dropOuter_toList (d : FrameDeque) :
    d.dropOuter.toList = d.toList.dropLast := by
  unfold FrameDeque.dropOuter
  split
  · rename_i a fs bs n hn
    rw [FrameDeque.norm_toList, ← FrameDeque.norm_toList d, hn]
    simp [FrameDeque.toList, ← List.append_assoc]
  · rename_i d' hn
    have hf : d.norm.front = [] := by
      revert hn
      cases d.norm with
      | mk f b n => cases f <;> simp
    have := FrameDeque.norm_front hf
    have h2 := FrameDeque.norm_toList d
    rw [this] at h2 ⊢
    simp only [List.dropLast_nil]
    rw [← h2]

/-- `dropOuter` keeps `WF`. -/
theorem FrameDeque.dropOuter_wf {d : FrameDeque} (h : d.WF) : d.dropOuter.WF := by
  unfold FrameDeque.dropOuter
  have hn := FrameDeque.norm_wf h
  split
  · rename_i a fs bs n he
    rw [he] at hn
    apply FrameDeque.norm_wf
    unfold FrameDeque.WF at *
    simp only [List.length_cons] at *
    omega
  · exact hn

/-- After `dropOuter`, an empty front means no frames. -/
theorem FrameDeque.dropOuter_front {d : FrameDeque} (h : d.dropOuter.front = []) :
    d.dropOuter.toList = [] := by
  unfold FrameDeque.dropOuter at *
  split at h
  · rename_i a fs bs n he
    rw [FrameDeque.norm_toList]
    exact FrameDeque.norm_front h
  · rename_i d' hn
    rw [FrameDeque.norm_toList]
    exact FrameDeque.norm_front (by
      revert hn h
      cases d.norm with
      | mk f b n => cases f <;> simp)

/-! ## The reference parse of a machine state -/

/-- Kind (`true` for a dictionary) and bracket end of the innermost frame. -/
def Cur.id : Cur → Bool × Nat
  | .arr q _ => (false, q)
  | .dict q _ _ => (true, q)

/-- A fresh frame has the given kind and end. -/
theorem Cur.new_id (isDict : Bool) (q : Nat) : (Cur.new isDict q).id = (isDict, q) := by
  cases isDict <;> rfl

/-- Filling a frame keeps its kind and end. -/
theorem Parent.fill_id (p : Parent) (o : PdfObject) : (p.fill o).id = p.id := by
  cases p <;> rfl

/-- The recursive parser on the innermost frame `cur` from `pos` with fuel `g`
(`ObjParse.parseArray`/`parseDict` with its members so far), as the object it closes. -/
def denCur (bytes : ByteArray) (g pos : Nat) : Cur → Except Error (PdfObject × Nat)
  | .arr _ acc =>
    match ObjParse.parseArray g bytes pos acc with
    | .ok (xs, r) => .ok (.array xs, r)
    | .error e => .error e
  | .dict _ acc seen =>
    match ObjParse.parseDict g bytes pos acc seen with
    | .ok (d, r) => .ok (.dict d, r)
    | .error e => .error e

/-- Hand the result `res` of a frame to the open frames `ps` (innermost first, fuel `g` for the
first): each frame reads on after the object it receives. -/
def unwind (bytes : ByteArray) (g : Nat) (res : Except Error (PdfObject × Nat)) :
    List Parent → Except Error (PdfObject × Nat)
  | [] => res
  | p :: ps =>
    match res with
    | .error e => .error e
    | .ok (o, r) => unwind bytes (g + 1) (denCur bytes g r (p.fill o)) ps

/-- What the recursive parser computes from the machine state `(pos, cur, ps)` with fuel `g`
for `cur` (and `g + 1`, `g + 2`, … for the open frames `ps`, innermost first). -/
def den (bytes : ByteArray) (g pos : Nat) (cur : Cur) (ps : List Parent) :
    Except Error (PdfObject × Nat) :=
  unwind bytes (g + 1) (denCur bytes g pos cur) ps

/-- A fresh parse with fuel `F` of the bracket of kind `id.1` ending at `id.2` (as
`ObjParse.parseObjTok`, see `parseObjTok_bracket`). -/
def fresh (bytes : ByteArray) (F : Nat) (id : Bool × Nat) : Except Error (PdfObject × Nat) :=
  match F with
  | 0 => .error (.limitExceeded .objectDepth)
  | f + 1 => denCur bytes f id.2 (Cur.new id.1 id.2)

/-- Kind and end of the outermost of the frames `cur :: inner` (innermost first). -/
def rootId (cur : Cur) (inner : List Parent) : Bool × Nat :=
  match inner.getLast? with
  | some p => p.id
  | none => cur.id

/-- A fresh parse with fuel `F` at the outermost of the frames `cur :: inner` reaches the state
`(pos, cur, inner)`: it computes what that state computes with `cur`'s fuel
`F - 1 - |inner|`. -/
def Reach (bytes : ByteArray) (F pos : Nat) (cur : Cur) (inner : List Parent) : Prop :=
  fresh bytes F (rootId cur inner) = den bytes (F - 1 - inner.length) pos cur inner

/-- The **continuation invariant** of a machine state: dropping any `k ≥ 1` outermost frames
of `L` leaves a state that a fresh parse at its outermost frame reaches (`Reach`). -/
def InvAll (bytes : ByteArray) (F pos : Nat) (cur : Cur) (L : List Parent) : Prop :=
  ∀ inner outer, L = inner ++ outer → outer ≠ [] → Reach bytes F pos cur inner

/-- A **valid continuation** for fuel `F`: resuming it (`openAt F bytes c.ps c.pendDict c.pendQ`)
is a machine state that a fresh parse at `c.root` reaches, as is every state obtained by dropping
outermost frames. -/
def Valid (bytes : ByteArray) (F : Nat) (c : Cont) : Prop :=
  c.ps.WF ∧ c.ps.size < F ∧ c.root = rootId (Cur.new c.pendDict c.pendQ) c.ps.toList ∧
    ∀ inner outer, c.ps.toList = inner ++ outer →
      Reach bytes F c.pendQ (Cur.new c.pendDict c.pendQ) inner

/-- No continuation, or a valid one. -/
def ValidOpt (bytes : ByteArray) (F : Nat) : Option Cont → Prop
  | none => True
  | some c => Valid bytes F c

/-- The machine's outcome agrees with the reference result: the same object and end, the same
error, or a depth failure (with a valid continuation) where the reference reports
`Error.limitExceeded .objectDepth`. -/
def Agree (bytes : ByteArray) (F : Nat) : POut → Except Error (PdfObject × Nat) → Prop
  | .ok o r, res => res = .ok (o, r)
  | .err e, res => res = .error e
  | .deep c, res => res = .error (.limitExceeded .objectDepth) ∧ Valid bytes F c

/-- An error passes through the open frames. -/
theorem unwind_error (bytes : ByteArray) (g : Nat) (e : Error) (ps : List Parent) :
    unwind bytes g (.error e) ps = .error e := by
  cases ps <;> rfl

/-- `den` of a frame whose own parse fails. -/
theorem den_of_error {bytes : ByteArray} {g pos : Nat} {cur : Cur} {e : Error}
    (h : denCur bytes g pos cur = .error e) (ps : List Parent) :
    den bytes g pos cur ps = .error e := by
  rw [den, h, unwind_error]

/-- `den` after a frame closes: the frame below reads on with one more fuel. -/
theorem den_close {bytes : ByteArray} {g pos : Nat} {cur : Cur} {o : PdfObject} {r : Nat}
    (h : denCur bytes g pos cur = .ok (o, r)) (p : Parent) (ps : List Parent) :
    den bytes g pos cur (p :: ps) = den bytes (g + 1) r (p.fill o) ps := by
  rw [den, h]; rfl

/-- `den` when a bracket opens in `cur` with fuel `g + 1`: the new frame with fuel `g`, `cur`
(as `P`, the frame waiting for the new one's object) below it. -/
theorem den_open {bytes : ByteArray} {g pos q : Nat} {cur : Cur} {P : Parent} {isDict : Bool}
    (h : denCur bytes (g + 1) pos cur = match denCur bytes g q (Cur.new isDict q) with
      | .error e => .error e
      | .ok (o, r) => denCur bytes (g + 1) r (P.fill o))
    (ps : List Parent) :
    den bytes (g + 1) pos cur ps = den bytes g q (Cur.new isDict q) (P :: ps) := by
  rw [den, h, den]
  simp only [unwind]
  split
  · rw [unwind_error]
  · rfl

/-- `parseObjTok` of a token that is not a bracket does not depend on the fuel. -/
theorem parseObjTok_scalar (f : Nat) (bytes : ByteArray) (pos : Nat) (t : Token) (q : Nat)
    (h1 : t ≠ .arrayOpen) (h2 : t ≠ .dictOpen) :
    ObjParse.parseObjTok f bytes pos t q = ObjParse.parseObjTok 0 bytes pos t q := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (unfold ObjParse.parseObjTok; rfl)

/-- `parseObjTok` of a bracket is `fresh`. -/
theorem parseObjTok_bracket (F : Nat) (bytes : ByteArray) (pos : Nat) (t : Token) (q : Nat)
    (ht : t = .arrayOpen ∨ t = .dictOpen) :
    ObjParse.parseObjTok F bytes pos t q = fresh bytes F (t == .dictOpen, q) := by
  rcases ht with rfl | rfl <;> cases F <;> (unfold ObjParse.parseObjTok; rfl)

/-- `denCur` of an array frame, one token read. -/
theorem denCur_arr (bytes : ByteArray) (g pos q0 : Nat) (acc : List PdfObject) :
    denCur bytes g pos (.arr q0 acc) =
      match Lex.next bytes pos with
      | .error e => .error (ObjParse.lexErr e)
      | .ok none => .error (.malformed pos "unterminated array")
      | .ok (some (t, q)) =>
        if t = .arrayClose then .ok (.array acc.reverse, q)
        else
          match ObjParse.parseObjTok g bytes pos t q with
          | .error e => .error e
          | .ok (o, r) =>
            if pos < r then denCur bytes g r (.arr q0 (o :: acc))
            else .error (.malformed pos "internal: no progress") := by
  rw [denCur, ObjParse.parseArray]
  generalize Lex.next bytes pos = x
  rcases x with e | _ | ⟨t, q⟩
  · rfl
  · rfl
  · dsimp only
    by_cases ht : t = .arrayClose
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte]
      generalize ObjParse.parseObjTok g bytes pos t q = z
      rcases z with e | ⟨o, r⟩
      · rfl
      · by_cases hr : pos < r
        · simp only [hr, ↓reduceDIte, ↓reduceIte]; rfl
        · simp only [hr, ↓reduceDIte, ↓reduceIte]

/-- `ObjParse.parseDict`, one entry (or the closing token) read, as a non-dependent match. -/
theorem parseDict_nd (bytes : ByteArray) (g pos : Nat) (acc : List (Name × PdfObject))
    (seen : ObjParse.KeySet) :
    ObjParse.parseDict g bytes pos acc seen =
      match Lex.next bytes pos with
      | .error e => .error (ObjParse.lexErr e)
      | .ok none => .error (.malformed pos "unterminated dictionary")
      | .ok (some (.dictClose, q)) => .ok (acc.reverse, q)
      | .ok (some (.name k, q)) =>
        if seen.contains k.bytes then .error (ObjParse.errAt bytes pos "duplicate dictionary key")
        else
          match Lex.next bytes q with
          | .error e => .error (ObjParse.lexErr e)
          | .ok none => .error (.malformed q "unterminated dictionary")
          | .ok (some (t2, q2)) =>
            match ObjParse.parseObjTok g bytes q t2 q2 with
            | .error e => .error e
            | .ok (v, r) =>
              if pos < r then ObjParse.parseDict g bytes r ((k, v) :: acc) (seen.insert k.bytes)
              else .error (.malformed pos "internal: no progress")
      | .ok (some (_, _)) => .error (ObjParse.errAt bytes pos "dictionary key is not a name") := by
  rw [ObjParse.parseDict]
  split
  · rename_i e heq; rw [heq]
  · rename_i heq; rw [heq]
  · rename_i t q heq
    conv => rhs; rw [heq]
    cases t <;> try rfl
    rename_i k
    dsimp only
    by_cases hk : seen.contains k.bytes = true
    · simp only [hk, ↓reduceIte]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i e heq2; rw [heq2]
      · rename_i heq2; rw [heq2]
      · rename_i t2 q2 heq2
        conv => rhs; rw [heq2]
        dsimp only
        generalize ObjParse.parseObjTok g bytes q t2 q2 = z
        rcases z with e | ⟨v, r⟩
        · rfl
        · by_cases hr : pos < r
          · simp only [hr, ↓reduceDIte, ↓reduceIte]
          · simp only [hr, ↓reduceDIte, ↓reduceIte]

/-- `denCur` of a dictionary frame, one entry (or the closing token) read. -/
theorem denCur_dict (bytes : ByteArray) (g pos q0 : Nat) (acc : List (Name × PdfObject))
    (seen : ObjParse.KeySet) :
    denCur bytes g pos (.dict q0 acc seen) =
      match Lex.next bytes pos with
      | .error e => .error (ObjParse.lexErr e)
      | .ok none => .error (.malformed pos "unterminated dictionary")
      | .ok (some (.dictClose, q)) => .ok (.dict acc.reverse, q)
      | .ok (some (.name k, q)) =>
        if seen.contains k.bytes then .error (ObjParse.errAt bytes pos "duplicate dictionary key")
        else
          match Lex.next bytes q with
          | .error e => .error (ObjParse.lexErr e)
          | .ok none => .error (.malformed q "unterminated dictionary")
          | .ok (some (t2, q2)) =>
            match ObjParse.parseObjTok g bytes q t2 q2 with
            | .error e => .error e
            | .ok (v, r) =>
              if pos < r then denCur bytes g r (.dict q0 ((k, v) :: acc) (seen.insert k.bytes))
              else .error (.malformed pos "internal: no progress")
      | .ok (some (_, _)) => .error (ObjParse.errAt bytes pos "dictionary key is not a name") := by
  rw [denCur, parseDict_nd]
  generalize Lex.next bytes pos = x
  rcases x with e | _ | ⟨t, q⟩
  · rfl
  · rfl
  · cases t <;> try rfl
    rename_i k
    dsimp only
    by_cases hk : seen.contains k.bytes = true
    · simp only [hk, ↓reduceIte]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      generalize Lex.next bytes q = y
      rcases y with e | _ | ⟨t2, q2⟩
      · rfl
      · rfl
      · dsimp only
        generalize ObjParse.parseObjTok g bytes q t2 q2 = z
        rcases z with e | ⟨v, r⟩
        · rfl
        · by_cases hr : pos < r
          · simp only [hr, ↓reduceIte]; rfl
          · simp only [hr, ↓reduceIte]

/-- A frame's parse ends after where it reads on. -/
theorem denCur_pos {bytes : ByteArray} {g q : Nat} {cur : Cur} {o : PdfObject} {r : Nat}
    (h : denCur bytes g q cur = .ok (o, r)) : q < r ∧ r ≤ bytes.size := by
  cases cur with
  | arr q0 acc =>
    simp only [denCur] at h
    split at h
    · rename_i xs r' h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ObjParse.parseArray_pos _ _ _ _ _ _ h1
    · simp at h
  | dict q0 acc seen =>
    simp only [denCur] at h
    split at h
    · rename_i d r' h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ObjParse.parseDict_pos _ _ _ _ _ _ _ h1
    · simp at h

/-- `fresh` at positive fuel is the new frame's parse. -/
theorem fresh_succ (bytes : ByteArray) (f : Nat) (isDict : Bool) (q : Nat) :
    fresh bytes (f + 1) (isDict, q) = denCur bytes f q (Cur.new isDict q) := rfl

/-- After the opening token of a member bracket, the member's parse and then the frame's. -/
theorem open_step {bytes : ByteArray} {g pos q : Nat} (isDict : Bool)
    (hq : pos < q) (cur' : PdfObject → Nat → Except Error (PdfObject × Nat)) :
    (match fresh bytes (g + 1) (isDict, q) with
      | .error e => .error e
      | .ok (o, r) => if pos < r then cur' o r
          else .error (.malformed pos "internal: no progress") :
        Except Error (PdfObject × Nat)) =
    (match denCur bytes g q (Cur.new isDict q) with
      | .error e => .error e
      | .ok (o, r) => cur' o r) := by
  rw [fresh_succ]
  generalize hz : denCur bytes g q (Cur.new isDict q) = z
  rcases z with e | ⟨o, r⟩
  · rfl
  · have := denCur_pos hz
    simp only [show pos < r by omega, ↓reduceIte]

/-! ### One step of `denCur` per kind of token -/

section Steps

variable {bytes : ByteArray} {g pos q q0 : Nat} {t : Token}

/-- `]` closes an array frame. -/
theorem denCur_arr_close {acc : List PdfObject}
    (heq : Lex.next bytes pos = .ok (some (.arrayClose, q))) :
    denCur bytes g pos (.arr q0 acc) = .ok (.array acc.reverse, q) := by
  rw [denCur_arr, heq]; simp

/-- A bracket member of an array frame with fuel `g + 1`. -/
theorem denCur_arr_open {acc : List PdfObject}
    (heq : Lex.next bytes pos = .ok (some (t, q))) (ht : t = .arrayOpen ∨ t = .dictOpen) :
    denCur bytes (g + 1) pos (.arr q0 acc) =
      match denCur bytes g q (Cur.new (t == .dictOpen) q) with
      | .error e => .error e
      | .ok (o, r) => denCur bytes (g + 1) r ((Parent.arr q0 acc).fill o) := by
  have hq := (Lex.next_pos _ _ _ _ heq).1
  rw [denCur_arr, heq]
  dsimp only
  have h1 : t ≠ .arrayClose := by rcases ht with rfl | rfl <;> simp
  simp only [h1, ↓reduceIte]
  rw [parseObjTok_bracket _ _ _ _ _ ht]
  exact open_step (cur' := fun o r => denCur bytes (g + 1) r (.arr q0 (o :: acc))) _ hq

/-- A bracket member of an array frame with fuel `0`: too deep. -/
theorem denCur_arr_open0 {acc : List PdfObject}
    (heq : Lex.next bytes pos = .ok (some (t, q))) (ht : t = .arrayOpen ∨ t = .dictOpen) :
    denCur bytes 0 pos (.arr q0 acc) = .error (.limitExceeded .objectDepth) := by
  rw [denCur_arr, heq]
  dsimp only
  have h1 : t ≠ .arrayClose := by rcases ht with rfl | rfl <;> simp
  simp only [h1, ↓reduceIte]
  rw [parseObjTok_bracket _ _ _ _ _ ht]
  rfl

/-- A member of an array frame that is not a bracket. -/
theorem denCur_arr_scalar {acc : List PdfObject}
    (heq : Lex.next bytes pos = .ok (some (t, q))) (h1 : t ≠ .arrayClose)
    (h2 : t ≠ .arrayOpen) (h3 : t ≠ .dictOpen) :
    denCur bytes g pos (.arr q0 acc) =
      match ObjParse.parseObjTok 0 bytes pos t q with
      | .error e => .error e
      | .ok (o, r) =>
        if pos < r then denCur bytes g r (.arr q0 (o :: acc))
        else .error (.malformed pos "internal: no progress") := by
  rw [denCur_arr, heq]
  dsimp only
  simp only [h1, ↓reduceIte]
  rw [parseObjTok_scalar _ _ _ _ _ h2 h3]

variable {acc : List (Name × PdfObject)} {seen : ObjParse.KeySet}

/-- `>>` closes a dictionary frame. -/
theorem denCur_dict_close (heq : Lex.next bytes pos = .ok (some (.dictClose, q))) :
    denCur bytes g pos (.dict q0 acc seen) = .ok (.dict acc.reverse, q) := by
  rw [denCur_dict, heq]

/-- A token other than `>>` or a name where a dictionary key is expected. -/
theorem denCur_dict_nonname (heq : Lex.next bytes pos = .ok (some (t, q)))
    (h1 : t ≠ .dictClose) (h2 : ∀ k, t ≠ .name k) :
    denCur bytes g pos (.dict q0 acc seen) =
      .error (ObjParse.errAt bytes pos "dictionary key is not a name") := by
  rw [denCur_dict, heq]
  cases t <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _)

/-- A duplicate key. -/
theorem denCur_dict_dup {k : Name} (heq : Lex.next bytes pos = .ok (some (.name k, q)))
    (hk : seen.contains k.bytes = true) :
    denCur bytes g pos (.dict q0 acc seen) =
      .error (ObjParse.errAt bytes pos "duplicate dictionary key") := by
  rw [denCur_dict, heq]; simp [hk]

/-- After a new key, the value's first token. -/
theorem denCur_dict_key {k : Name} (heq : Lex.next bytes pos = .ok (some (.name k, q)))
    (hk : ¬ seen.contains k.bytes = true) :
    denCur bytes g pos (.dict q0 acc seen) =
      match Lex.next bytes q with
      | .error e => .error (ObjParse.lexErr e)
      | .ok none => .error (.malformed q "unterminated dictionary")
      | .ok (some (t2, q2)) =>
        match ObjParse.parseObjTok g bytes q t2 q2 with
        | .error e => .error e
        | .ok (v, r) =>
          if pos < r then denCur bytes g r (.dict q0 ((k, v) :: acc) (seen.insert k.bytes))
          else .error (.malformed pos "internal: no progress") := by
  rw [denCur_dict, heq]; simp only [hk, Bool.false_eq_true, ↓reduceIte]

/-- A bracket value with fuel `g + 1`. -/
theorem denCur_dict_open {k : Name} {t2 : Token} {q2 : Nat}
    (heq : Lex.next bytes pos = .ok (some (.name k, q)))
    (hk : ¬ seen.contains k.bytes = true)
    (heq2 : Lex.next bytes q = .ok (some (t2, q2))) (ht : t2 = .arrayOpen ∨ t2 = .dictOpen) :
    denCur bytes (g + 1) pos (.dict q0 acc seen) =
      match denCur bytes g q2 (Cur.new (t2 == .dictOpen) q2) with
      | .error e => .error e
      | .ok (o, r) => denCur bytes (g + 1) r ((Parent.dict q0 acc seen k).fill o) := by
  have hq := (Lex.next_pos _ _ _ _ heq).1
  have hq2 := (Lex.next_pos _ _ _ _ heq2).1
  rw [denCur_dict_key heq hk, heq2]
  dsimp only
  rw [parseObjTok_bracket _ _ _ _ _ ht]
  exact open_step (cur' := fun o r =>
    denCur bytes (g + 1) r (.dict q0 ((k, o) :: acc) (seen.insert k.bytes))) _ (by omega)

/-- A bracket value with fuel `0`: too deep. -/
theorem denCur_dict_open0 {k : Name} {t2 : Token} {q2 : Nat}
    (heq : Lex.next bytes pos = .ok (some (.name k, q)))
    (hk : ¬ seen.contains k.bytes = true)
    (heq2 : Lex.next bytes q = .ok (some (t2, q2))) (ht : t2 = .arrayOpen ∨ t2 = .dictOpen) :
    denCur bytes 0 pos (.dict q0 acc seen) = .error (.limitExceeded .objectDepth) := by
  rw [denCur_dict_key heq hk, heq2]
  dsimp only
  rw [parseObjTok_bracket _ _ _ _ _ ht]
  rfl

/-- A value that is not a bracket. -/
theorem denCur_dict_scalar {k : Name} {t2 : Token} {q2 : Nat}
    (heq : Lex.next bytes pos = .ok (some (.name k, q)))
    (hk : ¬ seen.contains k.bytes = true)
    (heq2 : Lex.next bytes q = .ok (some (t2, q2))) (h2 : t2 ≠ .arrayOpen)
    (h3 : t2 ≠ .dictOpen) :
    denCur bytes g pos (.dict q0 acc seen) =
      match ObjParse.parseObjTok 0 bytes q t2 q2 with
      | .error e => .error e
      | .ok (v, r) =>
        if pos < r then denCur bytes g r (.dict q0 ((k, v) :: acc) (seen.insert k.bytes))
        else .error (.malformed pos "internal: no progress") := by
  rw [denCur_dict_key heq hk, heq2]
  dsimp only
  rw [parseObjTok_scalar _ _ _ _ _ h2 h3]

end Steps

/-! ## The continuation invariant is kept -/

/-- The outermost frame, one more open frame `P` above (of `cur`'s kind and end). -/
theorem rootId_cons (c c' : Cur) (P : Parent) (inner : List Parent) (h : P.id = c'.id) :
    rootId c (P :: inner) = rootId c' inner := by
  unfold rootId
  cases inner with
  | nil => simp [h]
  | cons a l =>
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil P (a :: l)),
      List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
    simp [List.getLast_cons]

/-- A step that reads a member without opening or closing a frame, the same at every fuel. -/
theorem inv_same {bytes : ByteArray} {F pos r : Nat} {cur cur' : Cur} {L : List Parent}
    (hid : cur'.id = cur.id) (hs : ∀ g, denCur bytes g pos cur = denCur bytes g r cur')
    (h : InvAll bytes F pos cur L) : InvAll bytes F r cur' L := by
  intro inner outer hl ho
  have := h inner outer hl ho
  unfold Reach at *
  have e1 : rootId cur' inner = rootId cur inner := by
    unfold rootId; split <;> simp [hid]
  rw [e1, this, den, den, hs]

/-- Opening a bracket (kind `isDict`, ending at `q`) above `cur` (kept as `P`): every state left
by dropping outermost frames of `P :: L` is reached. -/
theorem inv_push {bytes : ByteArray} {F pos q : Nat} {cur : Cur} {P : Parent} {isDict : Bool}
    {L : List Parent} (hF : L.length < F) (hid : P.id = cur.id)
    (hs : ∀ g, denCur bytes (g + 1) pos cur = match denCur bytes g q (Cur.new isDict q) with
      | .error e => .error e
      | .ok (o, r) => denCur bytes (g + 1) r (P.fill o))
    (h : InvAll bytes F pos cur L) :
    ∀ inner outer, P :: L = inner ++ outer → outer ≠ [] →
      Reach bytes F q (Cur.new isDict q) inner := by
  intro inner outer hl ho
  cases inner with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    unfold Reach
    simp only [rootId, List.getLast?_nil, Cur.new_id, List.length_nil, fresh_succ, den, unwind]
    congr 1
  | cons P' inner =>
    simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, hl⟩ := hl
    have hr := h inner outer hl ho
    have hlen : inner.length < L.length := by
      rw [hl, List.length_append]
      cases outer with
      | nil => exact absurd rfl ho
      | cons _ _ => simp
    unfold Reach at *
    rw [rootId_cons _ cur P inner hid, hr]
    obtain ⟨g, hg⟩ : ∃ g, F - 1 - inner.length = g + 1 := ⟨F - 2 - inner.length, by omega⟩
    have hg' : F - 1 - (P :: inner).length = g := by simp only [List.length_cons]; omega
    rw [hg, hg', den_open (hs g)]

/-- Closing `cur` (its object `o`, ending at `q`) into the frame `p` below it. -/
theorem inv_pop {bytes : ByteArray} {F pos q : Nat} {cur : Cur} {p : Parent} {o : PdfObject}
    {L : List Parent} (hF : (p :: L).length < F)
    (hs : ∀ g, denCur bytes g pos cur = .ok (o, q))
    (h : InvAll bytes F pos cur (p :: L)) : InvAll bytes F q (p.fill o) L := by
  intro inner outer hl ho
  have hr := h (p :: inner) outer (by rw [hl]; rfl) ho
  have hlen : inner.length < L.length := by
    rw [hl, List.length_append]
    cases outer with
    | nil => exact absurd rfl ho
    | cons _ _ => simp
  unfold Reach at *
  rw [rootId_cons _ (p.fill o) p inner (Parent.fill_id p o).symm] at hr
  rw [hr]
  simp only [List.length_cons] at hF ⊢
  rw [den_close (hs _)]
  congr 1
  omega

/-- The root recorded by `mkCont` is the outermost frame left. -/
theorem root_eq {d : FrameDeque} (isDict : Bool) (q : Nat) (h : d.front = [] → d.toList = []) :
    (match d.front with
      | p :: _ => p.id
      | [] => (isDict, q)) = rootId (Cur.new isDict q) d.toList := by
  obtain ⟨f, b, n⟩ := d
  cases f with
  | nil =>
    have h' := h rfl
    simp only at h' ⊢
    rw [h']
    simp [rootId, Cur.new_id]
  | cons a fs =>
    simp only [rootId, FrameDeque.toList, List.reverse_cons]
    rw [← List.append_assoc, List.getLast?_concat]

/-- **At a depth failure the continuation is valid**: `cur` (kept as `P`) with the frames `ps`
below it (`F - 1` of them) failed to open the bracket (kind `isDict`, ending at `q`). -/
theorem deep_valid {bytes : ByteArray} {F pos q : Nat} {cur : Cur} {P : Parent} {isDict : Bool}
    {ps : FrameDeque} (hw : ps.WF) (hF : ps.size < F) (hid : P.id = cur.id)
    (hs : ∀ g, denCur bytes (g + 1) pos cur = match denCur bytes g q (Cur.new isDict q) with
      | .error e => .error e
      | .ok (o, r) => denCur bytes (g + 1) r (P.fill o))
    (h : InvAll bytes F pos cur ps.toList) : Valid bytes F (mkCont ps P isDict q) := by
  have hw' : ((ps.pushInner P).dropOuter).WF :=
    FrameDeque.dropOuter_wf (FrameDeque.pushInner_wf hw P)
  have hl : ((ps.pushInner P).dropOuter).toList = (P :: ps.toList).dropLast := by
    rw [FrameDeque.dropOuter_toList, FrameDeque.pushInner_toList]
  refine ⟨hw', ?_, ?_, ?_⟩
  · show ((ps.pushInner P).dropOuter).size < F
    rw [FrameDeque.size_eq hw', hl, List.length_dropLast, List.length_cons]
    rw [FrameDeque.size_eq hw] at hF
    omega
  · exact root_eq isDict q FrameDeque.dropOuter_front
  · intro inner outer hio
    show Reach bytes F q (Cur.new isDict q) inner
    have hne : P :: ps.toList ≠ [] := List.cons_ne_nil _ _
    have := List.dropLast_concat_getLast hne
    have hio' : (P :: ps.toList).dropLast = inner ++ outer := by
      rw [← hl]; exact hio
    rw [hio'] at this
    rw [FrameDeque.size_eq hw] at hF
    exact inv_push hF hid hs h inner (outer ++ [(P :: ps.toList).getLast hne])
      (by rw [← List.append_assoc]; exact this.symm) (by simp)

/-! ## The machine simulates the recursive parser -/

/-- **Simulation.** From a state with `|ps| < F` open frames below `cur` satisfying the
continuation invariant, the machine `go F` agrees with the recursive parser at `cur`'s fuel
`F - 1 - |ps|`. -/
theorem go_sim (F : Nat) (bytes : ByteArray) (pos : Nat) (cur : Cur) (ps : FrameDeque)
    (hw : ps.WF) (hF : ps.size < F) (hinv : InvAll bytes F pos cur ps.toList) :
    Agree bytes F (go F bytes pos cur ps) (den bytes (F - 1 - ps.size) pos cur ps.toList) := by
  induction h : bytes.size - pos using Nat.strongRecOn generalizing pos cur ps with
  | _ m ih =>
  have hsz := FrameDeque.size_eq hw
  cases cur with
  | arr q0 acc =>
    rw [go]
    split
    · rename_i e heq
      exact den_of_error (by rw [denCur_arr, heq]) _
    · rename_i heq
      exact den_of_error (by rw [denCur_arr, heq]) _
    · rename_i t q heq
      have hpq := Lex.next_pos _ _ _ _ heq
      split
      · -- `]`
        have hc : ∀ g, denCur bytes g pos (.arr q0 acc) = .ok (.array acc.reverse, q) :=
          fun g => denCur_arr_close heq
        split
        · rename_i hpn
          rw [FrameDeque.popInner_none hpn]
          show den bytes _ pos _ [] = _
          rw [den, hc]; rfl
        · rename_i p ps' hpn
          obtain ⟨hl, hw', hs⟩ := FrameDeque.popInner_some hw hpn
          rw [hl, den_close (hc _)]
          have e : F - 1 - ps.size + 1 = F - 1 - ps'.size := by omega
          rw [e]
          rw [hl] at hinv hsz
          exact ih _ (by omega) q _ ps' hw' (by omega)
            (inv_pop (by rw [← hsz]; exact hF) hc hinv) rfl
      · -- `[`
        have hs : ∀ g, denCur bytes (g + 1) pos (.arr q0 acc) =
            match denCur bytes g q (Cur.new false q) with
            | .error e => .error e
            | .ok (o, r) => denCur bytes (g + 1) r ((Parent.arr q0 acc).fill o) :=
          fun g => denCur_arr_open heq (Or.inl rfl)
        split
        · rename_i hlt
          obtain ⟨g, hg⟩ : ∃ g, F - 1 - ps.size = g + 1 := ⟨F - 2 - ps.size, by omega⟩
          rw [hg, den_open (hs g)]
          have hw' := FrameDeque.pushInner_wf hw (.arr q0 acc)
          have key := ih _ (by omega) q (Cur.new false q) _ hw'
            (show ps.size + 1 < F by omega)
            (inv_push (L := ps.toList) (by omega) rfl hs hinv) rfl
          have e : F - 1 - (ps.pushInner (.arr q0 acc)).size = g := by
            show F - 1 - (ps.size + 1) = g; omega
          rw [e, FrameDeque.pushInner_toList] at key
          exact key
        · rename_i hge
          have e : F - 1 - ps.size = 0 := by omega
          rw [e]
          exact ⟨den_of_error (denCur_arr_open0 heq (Or.inl rfl)) _,
            deep_valid hw hF rfl hs hinv⟩
      · -- `<<`
        have hs : ∀ g, denCur bytes (g + 1) pos (.arr q0 acc) =
            match denCur bytes g q (Cur.new true q) with
            | .error e => .error e
            | .ok (o, r) => denCur bytes (g + 1) r ((Parent.arr q0 acc).fill o) :=
          fun g => denCur_arr_open heq (Or.inr rfl)
        split
        · rename_i hlt
          obtain ⟨g, hg⟩ : ∃ g, F - 1 - ps.size = g + 1 := ⟨F - 2 - ps.size, by omega⟩
          rw [hg, den_open (hs g)]
          have hw' := FrameDeque.pushInner_wf hw (.arr q0 acc)
          have key := ih _ (by omega) q (Cur.new true q) _ hw'
            (show ps.size + 1 < F by omega)
            (inv_push (L := ps.toList) (by omega) rfl hs hinv) rfl
          have e : F - 1 - (ps.pushInner (.arr q0 acc)).size = g := by
            show F - 1 - (ps.size + 1) = g; omega
          rw [e, FrameDeque.pushInner_toList] at key
          exact key
        · rename_i hge
          have e : F - 1 - ps.size = 0 := by omega
          rw [e]
          exact ⟨den_of_error (denCur_arr_open0 heq (Or.inr rfl)) _,
            deep_valid hw hF rfl hs hinv⟩
      · -- any other member
        rename_i h1 h2 h3
        have h1' : t ≠ .arrayClose := by rintro rfl; exact h1 heq rfl HEq.rfl
        have h2' : t ≠ .arrayOpen := by rintro rfl; exact h2 heq rfl HEq.rfl
        have h3' : t ≠ .dictOpen := by rintro rfl; exact h3 heq rfl HEq.rfl
        have hsc := fun g => denCur_arr_scalar (g := g) (acc := acc) (q0 := q0) heq h1' h2' h3'
        split
        · rename_i e he
          exact den_of_error (by rw [hsc, he]) _
        · rename_i o r he
          split
          · rename_i hr
            have hs' : ∀ g, denCur bytes g pos (.arr q0 acc) =
                denCur bytes g r (.arr q0 (o :: acc)) := by
              intro g; rw [hsc, he]; simp only [hr, ↓reduceIte]
            rw [den, hs' _, ← den]
            exact ih _ (by omega) r _ ps hw hF (inv_same (cur := .arr q0 acc) rfl hs' hinv) rfl
          · rename_i hr
            exact den_of_error (by rw [hsc, he]; simp only [hr, ↓reduceIte]) _
  | dict q0 acc seen =>
    rw [go]
    split
    · rename_i e heq
      exact den_of_error (by rw [denCur_dict, heq]) _
    · rename_i heq
      exact den_of_error (by rw [denCur_dict, heq]) _
    · rename_i t q heq
      have hpq := Lex.next_pos _ _ _ _ heq
      split
      · -- `>>`
        have hc : ∀ g, denCur bytes g pos (.dict q0 acc seen) = .ok (.dict acc.reverse, q) :=
          fun g => denCur_dict_close heq
        split
        · rename_i hpn
          rw [FrameDeque.popInner_none hpn]
          show den bytes _ pos _ [] = _
          rw [den, hc]; rfl
        · rename_i p ps' hpn
          obtain ⟨hl, hw', hs⟩ := FrameDeque.popInner_some hw hpn
          rw [hl, den_close (hc _)]
          have e : F - 1 - ps.size + 1 = F - 1 - ps'.size := by omega
          rw [e]
          rw [hl] at hinv hsz
          exact ih _ (by omega) q _ ps' hw' (by omega)
            (inv_pop (by rw [← hsz]; exact hF) hc hinv) rfl
      · -- a key
        rename_i k _
        split
        · rename_i hk
          exact den_of_error (denCur_dict_dup heq hk) _
        · rename_i hk
          split
          · rename_i e heq2
            exact den_of_error (by rw [denCur_dict_key heq hk, heq2]) _
          · rename_i heq2
            exact den_of_error (by rw [denCur_dict_key heq hk, heq2]) _
          · rename_i t2 q2 heq2
            have hpq2 := Lex.next_pos _ _ _ _ heq2
            split
            · -- `[` value
              have hs : ∀ g, denCur bytes (g + 1) pos (.dict q0 acc seen) =
                  match denCur bytes g q2 (Cur.new false q2) with
                  | .error e => .error e
                  | .ok (o, r) => denCur bytes (g + 1) r ((Parent.dict q0 acc seen k).fill o) :=
                fun g => denCur_dict_open heq hk heq2 (Or.inl rfl)
              split
              · rename_i hlt
                obtain ⟨g, hg⟩ : ∃ g, F - 1 - ps.size = g + 1 := ⟨F - 2 - ps.size, by omega⟩
                rw [hg, den_open (hs g)]
                have hw' := FrameDeque.pushInner_wf hw (.dict q0 acc seen k)
                have key := ih _ (by omega) q2 (Cur.new false q2) _ hw'
                  (show ps.size + 1 < F by omega)
                  (inv_push (L := ps.toList) (by omega) rfl hs hinv) rfl
                have e : F - 1 - (ps.pushInner (.dict q0 acc seen k)).size = g := by
                  show F - 1 - (ps.size + 1) = g; omega
                rw [e, FrameDeque.pushInner_toList] at key
                exact key
              · rename_i hge
                have e : F - 1 - ps.size = 0 := by omega
                rw [e]
                exact ⟨den_of_error (denCur_dict_open0 heq hk heq2 (Or.inl rfl)) _,
                  deep_valid hw hF rfl hs hinv⟩
            · -- `<<` value
              have hs : ∀ g, denCur bytes (g + 1) pos (.dict q0 acc seen) =
                  match denCur bytes g q2 (Cur.new true q2) with
                  | .error e => .error e
                  | .ok (o, r) => denCur bytes (g + 1) r ((Parent.dict q0 acc seen k).fill o) :=
                fun g => denCur_dict_open heq hk heq2 (Or.inr rfl)
              split
              · rename_i hlt
                obtain ⟨g, hg⟩ : ∃ g, F - 1 - ps.size = g + 1 := ⟨F - 2 - ps.size, by omega⟩
                rw [hg, den_open (hs g)]
                have hw' := FrameDeque.pushInner_wf hw (.dict q0 acc seen k)
                have key := ih _ (by omega) q2 (Cur.new true q2) _ hw'
                  (show ps.size + 1 < F by omega)
                  (inv_push (L := ps.toList) (by omega) rfl hs hinv) rfl
                have e : F - 1 - (ps.pushInner (.dict q0 acc seen k)).size = g := by
                  show F - 1 - (ps.size + 1) = g; omega
                rw [e, FrameDeque.pushInner_toList] at key
                exact key
              · rename_i hge
                have e : F - 1 - ps.size = 0 := by omega
                rw [e]
                exact ⟨den_of_error (denCur_dict_open0 heq hk heq2 (Or.inr rfl)) _,
                  deep_valid hw hF rfl hs hinv⟩
            · -- any other value
              rename_i h2 h3
              have h2' : t2 ≠ .arrayOpen := by rintro rfl; exact h2 heq2 rfl HEq.rfl
              have h3' : t2 ≠ .dictOpen := by rintro rfl; exact h3 heq2 rfl HEq.rfl
              have hsc := fun g => denCur_dict_scalar (g := g) (acc := acc) (q0 := q0)
                (seen := seen) heq hk heq2 h2' h3'
              split
              · rename_i e he
                exact den_of_error (by rw [hsc, he]) _
              · rename_i v r he
                split
                · rename_i hr
                  have hs' : ∀ g, denCur bytes g pos (.dict q0 acc seen) =
                      denCur bytes g r (.dict q0 ((k, v) :: acc) (seen.insert k.bytes)) := by
                    intro g; rw [hsc, he]; simp only [hr, ↓reduceIte]
                  rw [den, hs' _, ← den]
                  exact ih _ (by omega) r _ ps hw hF
                    (inv_same (cur := .dict q0 acc seen) rfl hs' hinv) rfl
                · rename_i hr
                  exact den_of_error (by rw [hsc, he]; simp only [hr, ↓reduceIte]) _
      · -- not a key
        rename_i h1 h2
        have h1' : t ≠ .dictClose := by rintro rfl; exact h1 heq rfl HEq.rfl
        have h2' : ∀ k, t ≠ .name k := by intro k hk; subst hk; exact h2 k heq rfl HEq.rfl
        exact den_of_error (denCur_dict_nonname heq h1' h2') _

/-- `openAt` below the depth limit is the machine from the new frame. -/
theorem openAt_sim (F : Nat) (bytes : ByteArray) (ps : FrameDeque) (isDict : Bool) (q : Nat)
    (hw : ps.WF) (hF : ps.size < F) (hinv : InvAll bytes F q (Cur.new isDict q) ps.toList) :
    Agree bytes F (openAt F bytes ps isDict q)
      (den bytes (F - 1 - ps.size) q (Cur.new isDict q) ps.toList) := by
  unfold openAt
  simp only [hF, ↓reduceIte]
  exact go_sim F bytes q _ ps hw hF hinv

/-- A depth failure of `openAt` leaves a valid continuation. -/
theorem openAt_deep {F : Nat} {bytes : ByteArray} {ps : FrameDeque} {isDict : Bool} {q : Nat}
    {c : Cont} (hw : ps.WF) (hinv : InvAll bytes F q (Cur.new isDict q) ps.toList)
    (h : openAt F bytes ps isDict q = .deep c) : Valid bytes F c := by
  by_cases hF : ps.size < F
  · have := openAt_sim F bytes ps isDict q hw hF hinv
    rw [h] at this
    exact this.2
  · unfold openAt at h
    simp only [hF, ↓reduceIte] at h
    cases h

/-- No open frame: the invariant holds vacuously. -/
theorem invAll_nil (bytes : ByteArray) (F pos : Nat) (cur : Cur) : InvAll bytes F pos cur [] := by
  intro inner outer hl ho
  cases outer with
  | nil => exact absurd rfl ho
  | cons _ _ => simp at hl

/-! ## The tokenizer -/

/-- **The resumable operand parse is `parseObjTok`**: with no continuation or a valid one,
`operand` returns `parseObjTok`'s result at fuel `Limits.maxObjectDepth`, and the continuation
it keeps is valid. -/
theorem operand_sim (limits : Limits) (bytes : ByteArray) (pos : Nat) (t : Token) (q : Nat)
    (ht : t = .arrayOpen ∨ t = .dictOpen) (k : Option Cont)
    (hk : ValidOpt bytes limits.maxObjectDepth k) :
    (operand limits bytes pos t q (t == .dictOpen) k).1 =
        ObjParse.parseObjTok limits.maxObjectDepth bytes pos t q ∧
      ValidOpt bytes limits.maxObjectDepth (operand limits bytes pos t q (t == .dictOpen) k).2 := by
  unfold operand
  dsimp only
  rw [parseObjTok_bracket _ _ _ _ _ ht]
  generalize (t == .dictOpen) = d
  generalize limits.maxObjectDepth = F at hk ⊢
  cases k with
  | none =>
    dsimp only
    split
    · rename_i hfr
      split
      · rename_i c hc
        exact ⟨hfr.symm, openAt_deep FrameDeque.empty_wf (invAll_nil _ _ _ _) hc⟩
      · exact ⟨hfr.symm, hk⟩
    · exact ⟨rfl, hk⟩
  | some c =>
    dsimp only
    split
    · rename_i hroot
      have hroot' : c.root = (d, q) := eq_of_beq hroot
      obtain ⟨hw, hF, hr, hreach⟩ := hk
      have hfr : den bytes (F - 1 - c.ps.size) c.pendQ (Cur.new c.pendDict c.pendQ) c.ps.toList =
          fresh bytes F (d, q) := by
        rw [← hroot', hr, hreach c.ps.toList [] (by simp), FrameDeque.size_eq hw]
      have ha := openAt_sim F bytes c.ps c.pendDict c.pendQ hw hF
        (fun inner outer hl _ => hreach inner outer hl)
      rw [hfr] at ha
      split
      · rename_i o r ho
        rw [ho] at ha
        exact ⟨ha.symm, trivial⟩
      · rename_i e he
        rw [he] at ha
        exact ⟨ha.symm, trivial⟩
      · rename_i c' hc'
        rw [hc'] at ha
        exact ⟨ha.1.symm, ha.2⟩
    · split
      · rename_i hfr
        split
        · rename_i c' hc
          exact ⟨hfr.symm, openAt_deep FrameDeque.empty_wf (invAll_nil _ _ _ _) hc⟩
        · exact ⟨hfr.symm, hk⟩
      · exact ⟨rfl, hk⟩

/-- **`stepK` is `step`** given no continuation or a valid one, and the continuation it returns
is valid. -/
theorem stepK_sim (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (k : Option Cont) (hk : ValidOpt bytes limits.maxObjectDepth k) :
    (stepK limits bytes pos stk k).map Prod.fst = step limits bytes pos stk ∧
      ∀ s k', stepK limits bytes pos stk k = some (s, k') →
        ValidOpt bytes limits.maxObjectDepth k' := by
  unfold stepK step
  rcases Lex.next bytes pos with e | _ | ⟨t, q⟩
  · refine ⟨rfl, ?_⟩
    intro s k' h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hk
  · exact ⟨rfl, fun _ _ h => by cases h⟩
  · dsimp only
    have hbr : ∀ (ht : t = .arrayOpen ∨ t = .dictOpen),
        (match operand limits bytes pos t q (t == .dictOpen) k with
          | (.ok (o, r), k') => some (⟨r, o :: stk, none, 0⟩, k')
          | (.error e, k') => some (⟨resumeAfter q e, [], none, 1⟩, k') :
            Option (StepOut × Option Cont)).map Prod.fst =
          some (stepTok limits bytes pos stk t q) ∧
        ∀ s k', (match operand limits bytes pos t q (t == .dictOpen) k with
          | (.ok (o, r), k') => some (⟨r, o :: stk, none, 0⟩, k')
          | (.error e, k') => some (⟨resumeAfter q e, [], none, 1⟩, k') :
            Option (StepOut × Option Cont)) = some (s, k') →
          ValidOpt bytes limits.maxObjectDepth k' := by
      intro ht
      obtain ⟨h1, h2⟩ := operand_sim limits bytes pos t q ht k hk
      have hst : stepTok limits bytes pos stk t q =
          match ObjParse.parseObjTok limits.maxObjectDepth bytes pos t q with
          | .ok (o, r) => ⟨r, o :: stk, none, 0⟩
          | .error e => ⟨resumeAfter q e, [], none, 1⟩ := by
        rcases ht with rfl | rfl <;> rfl
      rw [hst, ← h1]
      revert h2
      generalize operand limits bytes pos t q (t == .dictOpen) k = res
      obtain ⟨r1, k1⟩ := res
      intro h2
      cases r1 with
      | ok v =>
        obtain ⟨o, r⟩ := v
        refine ⟨rfl, ?_⟩
        intro s k' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact h2
      | error e =>
        refine ⟨rfl, ?_⟩
        intro s k' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact h2
    cases t
    case arrayOpen => exact hbr (Or.inl rfl)
    case dictOpen => exact hbr (Or.inr rfl)
    all_goals
      refine ⟨rfl, ?_⟩
      intro s k' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hk

/-- **`runK` is `runRef`** from a state with no continuation or a valid one. -/
theorem runK_eq_runRef (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) (k : Option Cont)
    (hk : ValidOpt bytes limits.maxObjectDepth k) :
    runK limits bytes pos stk ops warn k = runRef limits bytes pos stk ops warn := by
  revert hk
  fun_induction runK limits bytes pos stk ops warn k with
  | case1 pos stk ops warn k hp hs =>
    intro hk
    have h := (stepK_sim limits bytes pos stk k hk).1
    rw [hs] at h
    rw [runRef, dite_eq_left hp, ← h]
    rfl
  | case2 pos stk ops warn k hp s k' hs hc =>
    intro hk
    have h := (stepK_sim limits bytes pos stk k hk).1
    rw [hs] at h
    rw [runRef, dite_eq_left hp, ← h]
    simp only [Option.map_some]
    simp only [hc, ite_true]
  | case3 pos stk ops warn k hp s k' hs hc _ _ ih =>
    intro hk
    have h := stepK_sim limits bytes pos stk k hk
    have hk' := h.2 s k' hs
    have h1 := h.1
    rw [hs] at h1
    rw [runRef, dite_eq_left hp, ← h1]
    simp only [Option.map_some]
    simp only [hc, Bool.false_eq_true, ite_false]
    exact ih hk'
  | case4 pos stk ops warn k hp =>
    intro _
    rw [runRef, dite_eq_right hp]

/-- **The content tokenizer is the reference tokenizer** (task 13.34): the resumable tokenizer
(`run`, `runKT`/`runK` with the continuation of `operand`) returns exactly what `tokenizeRef`
returns — the same operators with the same operands, offsets and inline image data, the same
warning count and the same truncation flag — for every input and every limit. -/
theorem tokenize_eq_tokenizeRef (limits : Limits) (bytes : ByteArray) :
    tokenize limits bytes = tokenizeRef limits bytes := by
  unfold tokenize tokenizeRef
  rw [run_eq_runK]
  exact runK_eq_runRef limits bytes 0 [] #[] 0 none trivial

/-- `run` is `runRef` (the loop from any position, no continuation yet). -/
theorem run_eq_runRef (limits : Limits) (bytes : ByteArray) (pos : Nat) (stk : List PdfObject)
    (ops : Array Op) (warn : Nat) :
    run limits bytes pos stk ops warn = runRef limits bytes pos stk ops warn := by
  rw [run_eq_runK]
  exact runK_eq_runRef limits bytes pos stk ops warn none trivial

end SafePdf.Core.Content.Ops
