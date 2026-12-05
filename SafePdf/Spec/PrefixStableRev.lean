import SafePdf.Spec.Unambiguous

/-!
# Read windows of the parsers: prefix stability in both directions (task 14.15)

Plan.md §4 S6 (unambiguous, version-stable interpretation), §6 Phase 14 (the coverage
theorem); ISO 32000-2 §7.5.6 (incremental updates), §12.8.1 (a signature covers a prefix of
the file).

`Spec.PrefixStable` proves one direction: a parse that succeeds in an input `b` and whose
*frontier* (the position after its last token plus the lexer's one-byte peek, and for objects
the `n g R` lookahead, `PrefixStable.Follow`) lies strictly inside `b` gives the same result in
every extension of `b`. The signature coverage check (task 14.7) needs the converse: a section
that parses in the whole file and lies inside a signed prefix parses identically in that
prefix. This file proves both directions at once, as a **read-window** property of every
lexer, object, indirect-object, classic-table and xref-stream function:

* `Agree n b b'`: both inputs are at least `n` bytes long and agree below `n`. It is
  symmetric (`Agree.symm`); an extension gives `Agree b.size b b'` (`Agree.of_extends`) and,
  swapped, the converse `Agree P.size B P` for a prefix `P` of `B` (`Agree.of_prefix`).
* The `*_agree` lemmas: a successful parse in `b` whose frontier is below `n` gives the same
  result in `b'`. The results depend only on the bytes below the frontier; range checks of
  offsets against the input size (`Xref.entryOk`, `Xref.Stream.mkEntry`) need the offsets
  below `n` as well (`EntriesBelow`), since a shorter input rejects an entry pointing past
  its end.
* `SectionWithin limits b n o`: the section at `o` (classic table with its trailer, or xref
  stream object) parses in `b`, ends strictly before `n`, and its in-use offsets are below `n`.
  Then the section reads the same in `b'` (`sameAt_of_within`, which is
  `Unambiguous.SameAt`).
* **The chain** (`walk_frame_lt`, `loadChain_prefix`): if the walk of `/Prev` pointers from
  the prefix's `startxref` offset succeeds in the whole file (`chainFrom`) and each of its
  sections lies within the prefix, the prefix loads exactly that chain. Conversely every
  section of a chain the prefix loads lies within it, read in the whole file
  (`within_of_parses`, from `Spec.PrefixStable` and the in-range checks
  `parseXrefTable_below`, `parseXrefStream_below`); together `loadChain_prefix_iff`.

Only successful parses are claimed to agree; errors may differ.
-/

namespace SafePdf.Spec.PrefixStableRev

open SafePdf SafePdf.Core
open SafePdf.Spec.PrefixStable (Extends)

/-! ## Agreeing windows -/

/-- `b` and `b'` are both at least `n` bytes long and agree on every byte below `n`. -/
structure Agree (n : Nat) (b b' : ByteArray) : Prop where
  /-- `b` is at least `n` long. -/
  le : n ≤ b.size
  /-- `b'` is at least `n` long. -/
  le' : n ≤ b'.size
  /-- `b'` agrees with `b` below `n`. -/
  eq : ∀ i, i < n → b'[i]? = b[i]?

/-- Agreement is symmetric. -/
theorem Agree.symm {n : Nat} {b b' : ByteArray} (h : Agree n b b') : Agree n b' b :=
  ⟨h.le', h.le, fun i hi => (h.eq i hi).symm⟩

/-- Agreement on a smaller window. -/
theorem Agree.mono {n m : Nat} {b b' : ByteArray} (h : Agree n b b') (hm : m ≤ n) :
    Agree m b b' :=
  ⟨Nat.le_trans hm h.le, Nat.le_trans hm h.le', fun i hi => h.eq i (by omega)⟩

/-- An extension agrees with the input on the whole input. -/
theorem Agree.of_extends {b b' : ByteArray} (hE : Extends b b') : Agree b.size b b' :=
  ⟨Nat.le_refl _, hE.le, hE.eq⟩

/-- **The converse direction**: a prefix `P` of `B` agrees with `B` on the whole prefix, read
from `B`'s side. -/
theorem Agree.of_prefix {P B : ByteArray} (hE : Extends P B) : Agree P.size B P :=
  (Agree.of_extends hE).symm

/-- A position below the window is inside `b`. -/
theorem Agree.lt {n : Nat} {b b' : ByteArray} (h : Agree n b b') {i : Nat} (hi : i < n) :
    i < b.size := Nat.lt_of_lt_of_le hi h.le

/-- A position below the window is inside `b'`. -/
theorem Agree.lt' {n : Nat} {b b' : ByteArray} (h : Agree n b b') {i : Nat} (hi : i < n) :
    i < b'.size := Nat.lt_of_lt_of_le hi h.le'

/-- Optional byte reads below the window agree. -/
theorem Agree.getOpt {n : Nat} {b b' : ByteArray} (h : Agree n b b') {i : Nat} (hi : i < n) :
    b'[i]? = b[i]? := h.eq i hi

/-- Byte reads below the window agree. -/
theorem Agree.get {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {i : Nat} (hi : i < n)
    (h : i < b.size) (h' : i < b'.size) : b'[i] = b[i] := by
  have := hA.eq i hi
  rw [getElem?_pos b' i h', getElem?_pos b i h] at this
  exact Option.some.inj this

/-! ## The lexer -/

/-- Skipping whitespace that stops below the window is the same in `b'`. -/
theorem skipWs_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos : Nat) (c : Bool)
    (h : Lex.skipWs b pos c < n) : Lex.skipWs b' pos c = Lex.skipWs b pos c := by
  fun_induction Lex.skipWs b pos c with
  | case1 pos hp bb ih =>
    have hpn : pos < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Lex.le_skipWs _ _ _) (Nat.le_of_lt h))
    rw [Lex.skipWs]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    exact ih h
  | case2 pos c hp bb hc hw ih =>
    have hpn : pos < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Lex.le_skipWs _ _ _) (Nat.le_of_lt h))
    rw [Lex.skipWs]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hw
    simp only [Bool.not_eq_true] at hc
    simp only [hc, hw, Bool.false_eq_true, ↓reduceIte]
    exact ih h
  | case3 pos c hp bb hc hw hpc ih =>
    have hpn : pos < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Lex.le_skipWs _ _ _) (Nat.le_of_lt h))
    rw [Lex.skipWs]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hw hpc
    simp only [Bool.not_eq_true] at hc
    simp only [hc, hw, hpc, Bool.false_eq_true, ↓reduceIte]
    exact ih h
  | case4 pos c hp bb hc hw hpc =>
    rw [Lex.skipWs]
    simp only [hA.lt' h, ↓reduceDIte, hA.get h hp]
    simp only [bb] at hw hpc
    simp only [Bool.not_eq_true] at hc
    simp only [hc, hw, hpc, Bool.false_eq_true, ↓reduceIte]
  | case5 pos c hp => have := hA.le; omega

/-- A regular run whose stop position is below the window is the same in `b'`. -/
theorem readRun_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos : Nat)
    (acc : List UInt8) (h : (Lex.readRun b pos acc).2 < n) :
    Lex.readRun b' pos acc = Lex.readRun b pos acc := by
  fun_induction Lex.readRun b pos acc with
  | case1 pos acc hp bb hr ih =>
    have hpn : pos < n := by
      have := (Lex.readRun_bounds b (pos + 1) (bb :: acc)).1
      omega
    rw [Lex.readRun]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hr
    simp only [hr, ↓reduceIte]
    exact ih h
  | case2 pos acc hp bb hr =>
    have hpn : pos < n := by simpa using h
    rw [Lex.readRun]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
  | case3 pos acc hp => simp at h; have := hA.le; omega

/-- An octal escape ending below the window reads the same in `b'`. -/
theorem octalAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (q : Nat) (c : UInt8)
    (h : (Lex.octalAt b q c).2 < n) : Lex.octalAt b' q c = Lex.octalAt b q c := by
  have hlt := Lex.lt_octalAt b q c
  have h1 : q + 1 < n := by omega
  unfold Lex.octalAt at h ⊢
  rw [hA.getOpt h1]
  by_cases h2 : q + 2 < n
  · rw [hA.getOpt h2]
  · split
    · rename_i d1 hd1
      rw [hd1] at h
      split
      · rename_i hd
        simp only [hd, ↓reduceIte] at h
        repeat' split at h
        all_goals (first | omega | (simp only at h; omega))
      · rfl
    · rfl

/-- An escape ending below the window reads the same in `b'`. -/
theorem escapeAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (q : Nat) (c : UInt8)
    (h : (Lex.escapeAt b q c).2 < n) : Lex.escapeAt b' q c = Lex.escapeAt b q c := by
  have hq1 : q + 1 < n := by have := Lex.lt_escapeAt b q c; omega
  unfold Lex.escapeAt at h ⊢
  simp only [hA.getOpt hq1]
  repeat' split
  all_goals first
    | rfl
    | (simp only [*, ↓reduceIte, Bool.false_eq_true] at h
       rw [octalAt_agree hA q c h])

/-- A literal string ending below the window reads the same in `b'`. -/
theorem litStr_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos depth : Nat)
    (acc : List UInt8) {s : List UInt8} {q : Nat} (h : Lex.litStr b pos depth acc = some (s, q))
    (hq : q ≤ n) : Lex.litStr b' pos depth acc = some (s, q) := by
  fun_induction Lex.litStr b pos depth acc with
  | case1 pos depth acc hp bb h92 h1 r ih =>
    have hb := Lex.litStr_bounds b _ _ _ _ _ h
    have he := Lex.lt_escapeAt b (pos + 1) b[pos + 1]
    have h1n : pos + 1 < n := by simp only [r] at hb; omega
    have hpn : pos < n := by omega
    rw [Lex.litStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92
    simp only [h92, ↓reduceIte, hA.lt' h1n, ↓reduceDIte, hA.get h1n h1]
    rw [escapeAt_agree hA _ _ (by simp only [r] at hb; omega)]
    exact ih h
  | case2 => simp at h
  | case3 pos depth acc hp bb h92 h40 ih =>
    have hb := Lex.litStr_bounds b _ _ _ _ _ h
    have hpn : pos < n := by omega
    rw [Lex.litStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92 h40
    simp only [h92, h40, ↓reduceIte, Bool.false_eq_true]
    exact ih h
  | case4 pos depth acc hp bb h92 h40 h41 hd =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have hpn : pos < n := by omega
    rw [Lex.litStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92 h40 h41
    simp only [h92, h40, h41, hd, ↓reduceIte, Bool.false_eq_true, h.1, h.2]
  | case5 pos depth acc hp bb h92 h40 h41 hd ih =>
    have hb := Lex.litStr_bounds b _ _ _ _ _ h
    have hpn : pos < n := by omega
    rw [Lex.litStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92 h40 h41
    simp only [h92, h40, h41, hd, ↓reduceIte, Bool.false_eq_true]
    exact ih h
  | case6 pos depth acc hp bb h92 h40 h41 h13 ih =>
    have hb := Lex.litStr_bounds b _ _ _ _ _ h
    rw [Lex.litStr]
    have hpn : pos < n := by split at hb <;> omega
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92 h40 h41 h13
    simp only [h92, h40, h41, h13, ↓reduceIte, Bool.false_eq_true]
    simp only [dite_eq_ite] at ih
    by_cases h1 : pos + 1 < n
    · rw [hA.getOpt h1]
      exact ih h
    · split at hb
      · rename_i hx
        have := Lex.lt_size_of_getElem?_eq_some (by simpa using hx)
        omega
      · have hpn' : pos + 1 = n := by omega
        exfalso
        have hb2 := Lex.litStr_bounds b _ _ _ _ _ h
        split at hb2 <;> omega
  | case7 pos depth acc hp bb h92 h40 h41 h13 ih =>
    have hb := Lex.litStr_bounds b _ _ _ _ _ h
    have hpn : pos < n := by omega
    rw [Lex.litStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h92 h40 h41 h13
    simp only [h92, h40, h41, h13, ↓reduceIte, Bool.false_eq_true]
    exact ih h
  | case8 => simp at h

/-- A hex string ending below the window reads the same in `b'`. -/
theorem hexStr_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos : Nat)
    (hi : Option UInt8) (acc : List UInt8) {s : List UInt8} {q : Nat}
    (h : Lex.hexStr b pos hi acc = .ok (s, q)) (hq : q ≤ n) :
    Lex.hexStr b' pos hi acc = .ok (s, q) := by
  have hb := Lex.hexStr_bounds b _ _ _ _ _ h
  fun_induction Lex.hexStr b pos hi acc with
  | case1 pos hi acc hp bb h62 =>
    have hpn : pos < n := by omega
    rw [Lex.hexStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h62
    simp only [h62, ↓reduceIte]
    exact h
  | case2 pos hi acc hp bb h62 hw ih =>
    have hpn : pos < n := by have := Lex.hexStr_bounds b _ _ _ _ _ h; omega
    rw [Lex.hexStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h62 hw
    simp only [h62, hw, ↓reduceIte, Bool.false_eq_true]
    exact ih h (Lex.hexStr_bounds b _ _ _ _ _ h)
  | case3 pos acc hp bb h62 hw d hv ih =>
    have hpn : pos < n := by have := Lex.hexStr_bounds b _ _ _ _ _ h; omega
    rw [Lex.hexStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h62 hw hv
    simp only [h62, hw, hv, ↓reduceIte, Bool.false_eq_true]
    exact ih h (Lex.hexStr_bounds b _ _ _ _ _ h)
  | case4 pos acc hp bb h62 hw d hv x ih =>
    have hpn : pos < n := by have := Lex.hexStr_bounds b _ _ _ _ _ h; omega
    rw [Lex.hexStr]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at h62 hw hv
    simp only [h62, hw, hv, ↓reduceIte, Bool.false_eq_true]
    exact ih h (Lex.hexStr_bounds b _ _ _ _ _ h)
  | case5 => simp at h
  | case6 => simp at h

/-- A name whose stop position is below the window reads the same in `b'`. -/
theorem nameRun_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos : Nat)
    (acc : List UInt8) {s : List UInt8} {q : Nat} (h : Lex.nameRun b pos acc = .ok (s, q))
    (hq : q < n) : Lex.nameRun b' pos acc = .ok (s, q) := by
  fun_induction Lex.nameRun b pos acc with
  | case1 pos acc hp bb hr =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Lex.nameRun]
    simp only [hA.lt' hq, ↓reduceDIte, hA.get hq hp]
    simp only [bb] at hr
    simp only [hr, ↓reduceIte]
  | case2 => simp at h
  | case3 pos acc hp bb hr h35 v1 v2 hv2 hv1 d hd ih =>
    have hb := Lex.nameRun_bounds b _ _ _ _ h
    have h1n : pos + 1 < n := by omega
    have h2n : pos + 2 < n := by omega
    have hpn : pos < n := by omega
    rw [Lex.nameRun]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hr h35
    simp only [hr, h35, ↓reduceIte, Bool.false_eq_true, hA.getOpt h1n, hA.getOpt h2n, hv1, hv2]
    simp only [d] at hd ih h
    simp only [hd, ↓reduceIte, Bool.false_eq_true]
    exact ih h
  | case4 => simp at h
  | case5 pos acc hp bb hr h35 ih =>
    have hb := Lex.nameRun_bounds b _ _ _ _ h
    have hpn : pos < n := by omega
    rw [Lex.nameRun]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    simp only [bb] at hr h35
    simp only [hr, h35, ↓reduceIte, Bool.false_eq_true]
    exact ih h
  | case6 pos acc hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    have := hA.le
    omega

/-- `regularFor` false because of a non-regular byte below the window stays false in `b'`. -/
theorem regularFor_false_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') :
    ∀ (k i : Nat), Lex.regularFor b i k = false → ∀ q, i ≤ q → q < n →
      (hq : q < b.size) →
      Lex.isRegular b[q] = false → Lex.regularFor b' i k = false
  | 0, i, h, _, _, _, _, _ => by simp [Lex.regularFor] at h
  | k + 1, i, h, q, hiq, hqn, hq, hnr => by
    unfold Lex.regularFor at h ⊢
    have hin : i < n := by omega
    simp only [hA.lt hin, ↓reduceDIte, Bool.and_eq_false_iff] at h
    simp only [hA.lt' hin, ↓reduceDIte, hA.get hin (hA.lt hin), Bool.and_eq_false_iff]
    rcases h with h | h
    · exact Or.inl h
    · by_cases hqi : q = i
      · subst hqi; exact Or.inl hnr
      · exact Or.inr (regularFor_false_agree hA k (i + 1) h q (by omega) hqn hq hnr)

/-- A token ending strictly below the window is lexed the same way in `b'`. -/
theorem tokenOf_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (p : Nat) (c : UInt8)
    {t : Token} {q : Nat} (h : Lex.tokenOf b p c = .ok (some (t, q))) (hq : q < n) :
    Lex.tokenOf b' p c = .ok (some (t, q)) := by
  unfold Lex.tokenOf at h ⊢
  split at h
  · rename_i c1; simp only [c1, ↓reduceIte]; exact h
  split at h
  · rename_i c1 c2; simp only [c1, c2, ↓reduceIte, Bool.false_eq_true]; exact h
  split at h
  · rename_i c1 c2 c3; simp only [c1, c2, c3, ↓reduceIte, Bool.false_eq_true]; exact h
  split at h
  · rename_i c1 c2 c3 c4; simp only [c1, c2, c3, c4, ↓reduceIte, Bool.false_eq_true]; exact h
  split at h
  · rename_i c1 c2 c3 c4 c5
    simp only [c1, c2, c3, c4, c5, ↓reduceIte, Bool.false_eq_true]
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rw [hA.getOpt (show p + 1 < n by omega)]
      rename_i c6
      simp only [c6, ↓reduceIte]
      rw [h.1, h.2]
    · rename_i c6
      cases hx : Lex.hexStr b (p + 1) none [] with
      | error k => simp [hx, Lex.liftAt] at h
      | ok v =>
        obtain ⟨s, q'⟩ := v
        rw [hx] at h
        simp only [Lex.liftAt, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        have hb := Lex.hexStr_bounds b _ _ _ _ _ hx
        rw [hA.getOpt (show p + 1 < n by omega)]
        simp only [c6, ↓reduceIte, Bool.false_eq_true]
        rw [hexStr_agree hA _ _ _ hx (by omega)]
        simp only [Lex.liftAt, h.1, h.2]
  split at h
  · rename_i c1 c2 c3 c4 c5 c6
    simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte, Bool.false_eq_true]
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rw [hA.getOpt (show p + 1 < n by omega)]
      rename_i c7
      simp only [c7, ↓reduceIte]
      rw [h.1, h.2]
    · simp at h
  split at h
  · rename_i c1 c2 c3 c4 c5 c6 c7
    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte, Bool.false_eq_true]
    split at h
    · rename_i s' q' hx
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rw [litStr_agree hA _ _ _ hx (by omega)]
      simp only [h.1, h.2]
    · simp at h
  split at h
  · simp at h
  split at h
  · rename_i c1 c2 c3 c4 c5 c6 c7 c8 c9
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, ↓reduceIte, Bool.false_eq_true]
    split at h
    · simp at h
    rename_i hrf
    cases hx : Lex.nameRun b (p + 1) [] with
    | error k => simp [hx, Lex.liftAt] at h
    | ok v =>
      obtain ⟨s, q'⟩ := v
      rw [hx] at h
      simp only [Lex.liftAt, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      have hqn : q' < n := by omega
      have hq' : q' < b.size := hA.lt hqn
      have hrf' : Lex.regularFor b' (p + 1) (maxNameLen + 1) = false :=
        regularFor_false_agree hA _ _ (by simpa using hrf) q'
          (Lex.nameRun_bounds _ _ _ _ _ hx).1 hqn hq' (PrefixStable.nameRun_stop _ _ hx hq')
      rw [nameRun_agree hA _ _ hx hqn]
      simp only [hrf', Bool.false_eq_true, ↓reduceIte, Lex.liftAt, h.1, h.2]
  · rename_i c1 c2 c3 c4 c5 c6 c7 c8 c9
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, ↓reduceIte, Bool.false_eq_true]
    have hrun : (Lex.readRun b (p + 1) [c]).2 = q := by
      revert h
      unfold Lex.runToken
      split
      rename_i run q' hrq
      rw [hrq]
      split <;> simp
    rw [readRun_agree hA _ _ (by omega)]
    exact h

/-- `tokenAt` version of `tokenOf_agree`. -/
theorem tokenAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (p : Nat) {t : Token}
    {q : Nat} (h : Lex.tokenAt b p = .ok (some (t, q))) (hq : q < n) :
    Lex.tokenAt b' p = .ok (some (t, q)) := by
  have hpq := Lex.tokenAt_pos b _ t q h
  have hpn : p < n := by omega
  unfold Lex.tokenAt at h ⊢
  split at h
  · rename_i hp
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp]
    exact tokenOf_agree hA p _ h hq
  · simp at h

/-- **Lexer read window.** A token lexed at `pos` in `b` that ends strictly below `n` is
lexed the same way in every `b'` agreeing with `b` below `n`. -/
theorem next_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (pos : Nat) {t : Token}
    {q : Nat} (h : Lex.next b pos = .ok (some (t, q))) (hq : q < n) :
    Lex.next b' pos = .ok (some (t, q)) := by
  unfold Lex.next at h ⊢
  have hpq := Lex.tokenAt_pos b _ t q h
  rw [skipWs_agree hA pos false (by omega)]
  exact tokenAt_agree hA _ h hq

/-- `next_agree` as an equation of the two lexer calls. -/
theorem next_eq {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {pos : Nat} {t : Token}
    {q : Nat} (h : Lex.next b pos = .ok (some (t, q))) (hq : q < n) :
    Lex.next b' pos = Lex.next b pos :=
  (next_agree hA pos h hq).trans h.symm


/-! ## Objects -/

/-- The token at `p` exists in `b` and ends strictly below `n`. -/
def NextLt (n : Nat) (b : ByteArray) (p : Nat) : Prop :=
  ∃ t q, Lex.next b p = .ok (some (t, q)) ∧ q < n

/-- What follows an object ending at `r` (the `n g R` lookahead reads up to two tokens): a
token ending below `n`, and, if that token is an integer, another one. -/
def Follow (n : Nat) (b : ByteArray) (r : Nat) : Prop :=
  NextLt n b r ∧ ∀ g q, Lex.next b r = .ok (some (.int g, q)) → NextLt n b q

/-- A position followed by a token ending below `n` is below `n`. -/
theorem NextLt.lt {n : Nat} {b : ByteArray} {p : Nat} (h : NextLt n b p) : p < n := by
  obtain ⟨t, q, h1, hq⟩ := h
  have := Lex.next_pos _ _ _ _ h1
  omega

/-- Error positions agree when the token start is below the window. -/
theorem errAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {pos : Nat}
    (h : Lex.skipWs b pos false < n) : ObjParse.errAt b' pos = ObjParse.errAt b pos := by
  funext msg
  unfold ObjParse.errAt ObjParse.tokStart
  rw [skipWs_agree hA pos false h]

/-- The token start of a token ending below `n` is below `n`. -/
theorem skipWs_lt_of_next {n : Nat} {b : ByteArray} {pos : Nat} {t : Token} {q : Nat}
    (h : Lex.next b pos = .ok (some (t, q))) (hq : q < n) : Lex.skipWs b pos false < n := by
  unfold Lex.next at h
  have := Lex.tokenAt_pos b _ t q h
  omega

/-- The `n g R` lookahead after an integer gives the same result in `b'` when the tokens
that follow the object (`Follow`) end below the window. -/
theorem parseIntTail_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {pos : Nat}
    {m : Int} {q : Nat} {o : PdfObject} {r : Nat} (hpos : Lex.skipWs b pos false < n)
    (h : ObjParse.parseIntTail b pos m q = .ok (o, r))
    (hf : Follow n b r) : ObjParse.parseIntTail b' pos m q = .ok (o, r) := by
  have h0 := h
  rw [ObjParse.parseIntTail, errAt_agree hA hpos]
  unfold ObjParse.parseIntTail at h
  split at h
  · simp at h
  · rename_i g q2 h1
    have p1 := Lex.next_pos _ _ _ _ h1
    have h01 := h
    split at h
    · simp at h
    · rename_i kw q3 h2
      have p2 := Lex.next_pos _ _ _ _ h2
      split at h
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have := hf.1.lt
          rw [next_agree hA q h1 (by omega)]
          simp only
          rw [next_eq hA h2 (by omega)]
          exact h01
        · simp at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨t1, q1, e1, l1⟩ := hf.1
        rw [h1] at e1
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        obtain ⟨t2, q2', e2, l2⟩ := hf.2 g q2 h1
        rw [next_agree hA _ h1 l1]
        simp only
        rw [next_eq hA e2 l2]
        exact h01
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨t1, q1, e1, l1⟩ := hf.1
      rw [h1] at e1
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨t2, q2', e2, l2⟩ := hf.2 g q2 h1
      rw [next_agree hA _ h1 l1]
      simp only
      rw [next_eq hA e2 l2]
      exact h01
  · next _ a hne ha =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t1, q1, e1, l1⟩ := hf.1
    rw [next_agree hA _ e1 l1]
    rw [e1] at ha
    split
    · simp at *
    · next _ g q2 heq =>
      exfalso
      rw [heq] at ha
      exact hne g q2 (by simpa using ha.symm)
    · rfl

/-- What follows a value inside an array: the rest of a successful array body. -/
theorem follow_of_parseArray {n fuel : Nat} {b : ByteArray} {p : Nat} {acc : List PdfObject}
    {xs : List PdfObject} {r : Nat} (h : ObjParse.parseArray fuel b p acc = .ok (xs, r))
    (hr : r < n) : Follow n b p := by
  obtain ⟨t, q, h1, hq⟩ := PrefixStable.parseArray_first h
  refine ⟨⟨t, q, h1, by omega⟩, fun g q' he => ?_⟩
  rw [h1] at he
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold ObjParse.parseArray at h
  rw [h1] at h
  simp only [reduceCtorEq, ↓reduceIte] at h
  split at h
  · simp at h
  · rename_i o r1 h2
    unfold ObjParse.parseObjTok at h2
    split at h
    · have hr1 := ObjParse.parseArray_pos fuel b _ _ xs r h
      rcases PrefixStable.parseIntTail_next h2 with e | ⟨t2, q2, e2, l2⟩
      · subst e
        obtain ⟨t3, q3, e3, l3⟩ := PrefixStable.parseArray_first h
        exact ⟨t3, q3, e3, by omega⟩
      · exact ⟨t2, q2, e2, by omega⟩
    · simp at h

/-- What follows a value inside a dictionary: the rest of a successful dictionary body. -/
theorem follow_of_parseDict {n fuel : Nat} {b : ByteArray} {p : Nat}
    {acc : List (Name × PdfObject)} {sn : ObjParse.KeySet} {d : List (Name × PdfObject)}
    {r : Nat} (h : ObjParse.parseDict fuel b p acc sn = .ok (d, r)) (hr : r < n) :
    Follow n b p := by
  obtain ⟨t, q, h1, hq, hni⟩ := PrefixStable.parseDict_first h
  refine ⟨⟨t, q, h1, by omega⟩, fun g q' he => ?_⟩
  rw [h1] at he
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at he
  exact absurd he.1 (hni g)

mutual

/-- **Objects have a read window**: an object whose `Follow` tokens end below `n` parses the
same way in every `b'` agreeing with `b` below `n`. -/
theorem parseObjTok_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (fuel pos : Nat)
    (t : Token) (q : Nat) {o : PdfObject} {r : Nat} (hpos : Lex.skipWs b pos false < n)
    (h : ObjParse.parseObjTok fuel b pos t q = .ok (o, r)) (hf : Follow n b r) :
    ObjParse.parseObjTok fuel b' pos t q = .ok (o, r) := by
  rw [ObjParse.parseObjTok.eq_def, errAt_agree hA hpos]
  unfold ObjParse.parseObjTok at h
  split at h
  · exact parseIntTail_agree hA hpos h hf
  all_goals first
    | exact h
    | skip
  · split at h
    · simp at h
    · rename_i f
      split at h
      · rename_i xs r' h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := hf.1.lt
        rw [parseArray_agree hA f q [] h1 this]
      · simp at h
  · split at h
    · simp at h
    · rename_i f
      split at h
      · rename_i d r' h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := hf.1.lt
        rw [parseDict_agree hA f q [] ∅ h1 this]
      · simp at h
termination_by (fuel, b.size - q)
decreasing_by all_goals (apply Prod.Lex.left; omega)

/-- An array body ending strictly below the window parses the same way in `b'`. -/
theorem parseArray_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (fuel pos : Nat)
    (acc : List PdfObject) {xs : List PdfObject} {r : Nat}
    (h : ObjParse.parseArray fuel b pos acc = .ok (xs, r)) (hr : r < n) :
    ObjParse.parseArray fuel b' pos acc = .ok (xs, r) := by
  obtain ⟨t0, q0, h10, hq0⟩ := PrefixStable.parseArray_first h
  unfold ObjParse.parseArray at h ⊢
  split at h
  · simp at h
  · simp at h
  · rename_i t q h1
    have h1' := Lex.next_pos _ _ _ _ h1
    rw [h10] at h1
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    split
    · rename_i e he
      rw [next_agree hA pos h10 (by omega)] at he
      cases he
    · rename_i he
      rw [next_agree hA pos h10 (by omega)] at he
      cases he
    · rename_i t' q' he
      rw [next_agree hA pos h10 (by omega)] at he
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      split at h
      · rename_i hc
        simp only [hc, ↓reduceIte]
        exact h
      · rename_i hc
        simp only [hc, ↓reduceIte]
        split at h
        · simp at h
        · rename_i o r1 h2
          split at h
          · rename_i hr1
            have hf := follow_of_parseArray h hr
            rw [parseObjTok_agree hA fuel pos t0 q0 (skipWs_lt_of_next h10 (by omega)) h2 hf]
            simp only [hr1, ↓reduceDIte]
            exact parseArray_agree hA fuel r1 (o :: acc) h hr
          · simp at h
termination_by (fuel, b.size - pos)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; omega)

/-- A dictionary body ending strictly below the window parses the same way in `b'`. -/
theorem parseDict_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (fuel pos : Nat)
    (acc : List (Name × PdfObject)) (sn : ObjParse.KeySet) {d : List (Name × PdfObject)}
    {r : Nat}
    (h : ObjParse.parseDict fuel b pos acc sn = .ok (d, r)) (hr : r < n) :
    ObjParse.parseDict fuel b' pos acc sn = .ok (d, r) := by
  obtain ⟨t0, q0, h10, hq0, -⟩ := PrefixStable.parseDict_first h
  have hpos := skipWs_lt_of_next h10 (show q0 < n by omega)
  rw [ObjParse.parseDict, errAt_agree hA hpos]
  unfold ObjParse.parseDict at h
  split at h
  · simp at h
  · simp at h
  · rename_i t q h1
    have h1' := Lex.next_pos _ _ _ _ h1
    rw [h10] at h1
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    split
    · rename_i e he
      rw [next_agree hA pos h10 (by omega)] at he
      cases he
    · rename_i he
      rw [next_agree hA pos h10 (by omega)] at he
      cases he
    · rename_i t' q' he
      rw [next_agree hA pos h10 (by omega)] at he
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      split at h
      · exact h
      · rename_i k
        split at h
        · simp at h
        · rename_i hk
          simp only [hk, ↓reduceIte, Bool.false_eq_true]
          split at h
          · simp at h
          · simp at h
          · rename_i t2 q2 h2
            have h2' := Lex.next_pos _ _ _ _ h2
            split at h
            · simp at h
            · rename_i v r1 h3
              have := ObjParse.parseObjTok_pos fuel b q0 t2 q2 v r1 h2'.2 h3
              split at h
              · rename_i hr1
                have := ObjParse.parseDict_pos fuel b _ _ _ d r h
                split
                · rename_i e he
                  rw [next_agree hA q0 h2 (by omega)] at he
                  cases he
                · rename_i he
                  rw [next_agree hA q0 h2 (by omega)] at he
                  cases he
                · rename_i t2' q2' he
                  rw [next_agree hA q0 h2 (by omega)] at he
                  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have hf := follow_of_parseDict h hr
                  rw [parseObjTok_agree hA fuel q0 t2 q2 (skipWs_lt_of_next h2 (by omega)) h3 hf]
                  simp only [hr1, ↓reduceDIte]
                  exact parseDict_agree hA fuel r1 _ _ h hr
              · simp at h
      · simp at h
termination_by (fuel, b.size - pos)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; omega)

end

/-- `parseObj` version of `parseObjTok_agree`. -/
theorem parseObj_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {fuel pos : Nat}
    {o : PdfObject} {r : Nat} (h : ObjParse.parseObj fuel b pos = .ok (o, r))
    (hf : Follow n b r) : ObjParse.parseObj fuel b' pos = .ok (o, r) := by
  unfold ObjParse.parseObj at h ⊢
  split at h
  · simp at h
  · simp at h
  · rename_i t q h1
    have h1' := Lex.next_pos _ _ _ _ h1
    have := ObjParse.parseObjTok_pos fuel b pos t q o r h1'.2 h
    have := hf.1.lt
    rw [next_agree hA pos h1 (by omega)]
    exact parseObjTok_agree hA fuel pos t q (skipWs_lt_of_next h1 (by omega)) h hf

/-- A dictionary object needs no lookahead after its closing `>>`. -/
theorem parseObj_dict_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {fuel pos : Nat}
    {d : Dict} {r : Nat} (h : ObjParse.parseObj fuel b pos = .ok (.dict d, r)) (hr : r < n) :
    ObjParse.parseObj fuel b' pos = .ok (.dict d, r) := by
  unfold ObjParse.parseObj at h ⊢
  split at h
  · simp at h
  · simp at h
  · rename_i t q h1
    have h1' := Lex.next_pos _ _ _ _ h1
    have := ObjParse.parseObjTok_pos fuel b pos t q _ r h1'.2 h
    rw [next_agree hA pos h1 (by omega)]
    show ObjParse.parseObjTok fuel b' pos t q = _
    rw [ObjParse.parseObjTok.eq_def, errAt_agree hA (skipWs_lt_of_next h1 (by omega))]
    unfold ObjParse.parseObjTok at h
    split at h
    · exfalso
      unfold ObjParse.parseIntTail at h
      repeat' split at h
      all_goals simp at h
    all_goals first
      | exact h
      | skip
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp at h
    · split at h
      · simp at h
      · rename_i f
        split at h
        · rename_i d' r' h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hd, rfl⟩ := h
          rw [parseDict_agree hA f q [] ∅ h2 hr]
          simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
          exact hd
        · simp at h

/-! ## Indirect objects and streams -/

/-- A byte range below the window extracts the same bytes from `b'`. -/
theorem extract_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {i j : Nat}
    (hj : j ≤ n) : b'.extract i j = b.extract i j := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract]
  apply Array.ext
  · simp only [Array.size_extract, ByteArray.size_data]
    have := hA.le
    have := hA.le'
    omega
  · intro k h1 h2
    simp only [Array.getElem_extract]
    simp only [Array.size_extract, ByteArray.size_data] at h2
    have hk : i + k < n := by have := hA.le; omega
    have := hA.get hk (hA.lt hk) (hA.lt' hk)
    simp only [ByteArray.getElem_eq_getElem_data] at this
    exact this

/-- The EOL after `stream`, ending below the window, reads the same in `b'`. -/
theorem streamDataStart_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p s : Nat}
    (h : ObjParse.streamDataStart b p = some s) (hs : s ≤ n) :
    ObjParse.streamDataStart b' p = some s := by
  unfold ObjParse.streamDataStart at h ⊢
  split at h
  · rename_i h13
    split at h
    · rename_i h10
      simp only [Option.some.injEq] at h
      subst h
      rw [hA.getOpt (show p < n by omega), hA.getOpt (show p + 1 < n by omega)]
      simp only [h13, h10, ↓reduceIte]
    · simp at h
  · rename_i h13
    split at h
    · rename_i h10
      simp only [Option.some.injEq] at h
      subst h
      rw [hA.getOpt (show p < n by omega)]
      simp [h10]
    · simp at h

/-- An optional EOL ending below the window is skipped the same way in `b'`. -/
theorem skipEol_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p : Nat}
    (h : ObjParse.skipEol b p < n) : ObjParse.skipEol b' p = ObjParse.skipEol b p := by
  have := ObjParse.le_skipEol b p
  unfold ObjParse.skipEol at h ⊢
  rw [hA.getOpt (show p < n by unfold ObjParse.skipEol at this; omega)]
  split
  · by_cases hp1 : p + 1 < n
    · rw [hA.getOpt hp1]
    · rename_i h13
      simp only [h13, ↓reduceIte] at h
      split at h <;> omega
  · rfl

/-- An expected keyword ending strictly below the window reads the same in `b'`. -/
theorem expectKeyword_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {pos : Nat}
    {kw : List UInt8} {msg : String} {r : Nat}
    (h : ObjParse.expectKeyword b pos kw msg = .ok r) (hr : r < n) :
    ObjParse.expectKeyword b' pos kw msg = .ok r := by
  unfold ObjParse.expectKeyword at h ⊢
  split at h
  · simp at h
  · rename_i k q hq
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      rw [next_agree hA pos hq hr]
      simp only [*, ↓reduceIte]
    · simp at h
  · simp at h

/-- A stream body ending strictly below the window parses the same way in `b'` (any length
resolver). -/
theorem parseStreamBodyWith_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b')
    {len : ObjParse.LengthResolver} {p : Nat} {d : Dict} {st : Stream} {r : Nat}
    (h : ObjParse.parseStreamBodyWith len b p d = .ok (st, r)) (hr : r < n) :
    ObjParse.parseStreamBodyWith len b' p d = .ok (st, r) := by
  unfold ObjParse.parseStreamBodyWith at h ⊢
  split at h
  · simp at h
  · rename_i s hs
    split at h
    · simp at h
    · rename_i l hl
      split at h
      · rename_i hle
        dsimp only at h
        split at h
        · rename_i k e2 he
          have he2 := Lex.tokenAt_pos b _ _ _ he
          split at h
          · rename_i hk
            split at h
            · rename_i r0 hr0
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have := ObjParse.expectKeyword_pos hr0
              have hs1 := ObjParse.le_skipEol b (s + l)
              rw [streamDataStart_agree hA hs (by omega)]
              simp only
              simp only [show s + l ≤ b'.size by have := hA.le'; omega, ↓reduceIte]
              rw [skipEol_agree hA (by omega), tokenAt_agree hA _ he (by omega)]
              simp only [hk, ↓reduceIte]
              rw [expectKeyword_agree hA hr0 hr, extract_agree hA (by omega)]
            · simp at h
          · simp at h
        · simp at h
        · simp at h
      · simp at h


/-- An indirect-object body ending strictly below the window parses the same way in `b'`. -/
theorem parseIndirectBodyWith_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b')
    {len : ObjParse.LengthResolver} {limits : Limits} {p : Nat} {body : IndirectBody} {r : Nat}
    (h : ObjParse.parseIndirectBodyWith len limits b p = .ok (body, r)) (hr : r < n) :
    ObjParse.parseIndirectBodyWith len limits b' p = .ok (body, r) := by
  unfold ObjParse.parseIndirectBodyWith at h ⊢
  split at h
  · simp at h
  · rename_i o r1 h1
    split at h
    · simp at h
    · rename_i k r2 h2
      have p2 := Lex.next_pos _ _ _ _ h2
      have hr2 : r2 < n := by
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          omega
        · split at h
          · split at h
            · split at h
              · rename_i s0 r3 h3
                obtain ⟨st, q1, -, -, q4, -, -⟩ := ObjParse.parseStreamBodyWith_ok h3
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                omega
              · simp at h
            · simp at h
          · simp at h
      have hf : Follow n b r1 :=
        ⟨⟨_, _, h2, hr2⟩, fun g q he => by rw [h2] at he; simp at he⟩
      unfold ObjParse.parseObject at h1 ⊢
      rw [parseObj_agree hA h1 hf]
      simp only
      rw [next_agree hA r1 h2 hr2]
      simp only
      split at h
      · rename_i hk
        simp only [hk, ↓reduceIte]
        exact h
      · rename_i hk
        simp only [hk, ↓reduceIte]
        split at h
        · rename_i hks
          simp only [hks, ↓reduceIte]
          split at h
          · rename_i d
            split at h
            · rename_i s0 r3 h3
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [parseStreamBodyWith_agree hA h3 hr]
            · simp at h
          · simp at h
        · simp at h
    · simp at h

/-- An `n g obj` header ending strictly below the window reads the same in `b'`. -/
theorem parseHeader_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {pos : Nat}
    {m g : Int} {q : Nat} (h : ObjParse.parseHeader b pos = .ok (m, g, q)) (hq : q < n) :
    ObjParse.parseHeader b' pos = .ok (m, g, q) := by
  unfold ObjParse.parseHeader at h ⊢
  split at h
  · rename_i n0 q1 h1
    have p1 := Lex.next_pos _ _ _ _ h1
    split at h
    · rename_i g0 q2 h2
      have p2 := Lex.next_pos _ _ _ _ h2
      split at h
      · rename_i k q3 h3
        have p3 := Lex.next_pos _ _ _ _ h3
        split at h
        · rename_i hk
          split at h
          · rename_i hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [next_agree hA pos h1 (by omega)]
            simp only
            rw [next_agree hA q1 h2 (by omega)]
            simp only
            rw [next_agree hA q2 h3 hq]
            simp only [hk, hr, ↓reduceIte]
          · simp at h
        · simp at h
      · simp at h
      · simp at h
    · simp at h
    · simp at h
  · simp at h
  · simp at h

/-- An indirect object parse ends after the position it starts from. -/
theorem parseIndirect_lt {limits : Limits} {b : ByteArray} {pos : Nat} {io : IndirectObject}
    {r : Nat} (h : ObjParse.parseIndirect limits b pos = .ok (io, r)) : pos < r := by
  unfold ObjParse.parseIndirect at h
  split at h
  · simp at h
  · rename_i m g q hh
    split at h
    · rename_i body r1 hb
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := (ObjParse.parseIndirectBodyWith_ok hb).1
      unfold ObjParse.parseHeader at hh
      split at hh
      · rename_i n0 q1 h1
        have p1 := Lex.next_pos _ _ _ _ h1
        split at hh
        · rename_i g0 q2 h2
          have p2 := Lex.next_pos _ _ _ _ h2
          split at hh
          · rename_i k q3 h3
            have p3 := Lex.next_pos _ _ _ _ h3
            split at hh
            · split at hh
              · simp only [Except.ok.injEq, Prod.mk.injEq] at hh
                omega
              · simp at hh
            · simp at hh
          · simp at hh
          · simp at hh
        · simp at hh
        · simp at hh
      · simp at hh
      · simp at hh
    · simp at h

/-- **Indirect objects have a read window**: an indirect object (direct `/Length`) that
parses at `pos` in `b` and ends strictly below `n` parses the same way in `b'`. -/
theorem parseIndirect_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {limits : Limits}
    {pos : Nat} {io : IndirectObject} {r : Nat}
    (h : ObjParse.parseIndirect limits b pos = .ok (io, r)) (hr : r < n) :
    ObjParse.parseIndirect limits b' pos = .ok (io, r) := by
  unfold ObjParse.parseIndirect at h ⊢
  split at h
  · simp at h
  · rename_i m g q hh
    split at h
    · rename_i body r1 hb
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := (ObjParse.parseIndirectBodyWith_ok hb).1
      rw [parseHeader_agree hA hh (by omega)]
      simp only
      unfold ObjParse.parseIndirectBody at hb ⊢
      rw [parseIndirectBodyWith_agree hA hb hr]
    · simp at h

/-! ## Classic cross-reference tables -/

/-- A keyword test below the window gives the same answer in `b'`. -/
theorem matchAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p : Nat}
    {kw : List UInt8} (h : p + kw.length ≤ n) : Xref.matchAt b' p kw = Xref.matchAt b p kw := by
  induction kw generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at h
    simp only [Xref.matchAt]
    rw [hA.getOpt (show p < n by omega), ih (by omega)]

/-- Skipping whitespace that stops below the window is the same in `b'`. -/
theorem skipWhite_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (p : Nat)
    (h : Xref.skipWhite b p < n) : Xref.skipWhite b' p = Xref.skipWhite b p := by
  fun_induction Xref.skipWhite b p with
  | case1 p hp hw ih =>
    have hpn : p < n := by have := Xref.le_skipWhite b (p + 1); omega
    rw [Xref.skipWhite]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp, hw, ↓reduceIte]
    exact ih h
  | case2 p hp hw =>
    rw [Xref.skipWhite]
    simp only [hA.lt' h, ↓reduceDIte, hA.get h hp, hw, ↓reduceIte, Bool.false_eq_true]
  | case3 p hp => have := hA.le; omega

/-- Skipping spaces that stops below the window is the same in `b'`. -/
theorem spacesAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (p : Nat)
    (h : Xref.spacesAt b p < n) : Xref.spacesAt b' p = Xref.spacesAt b p := by
  fun_induction Xref.spacesAt b p with
  | case1 p hp hw ih =>
    have hpn : p < n := by have := Xref.le_spacesAt b (p + 1); omega
    rw [Xref.spacesAt]
    simp only [hA.lt' hpn, ↓reduceDIte, hA.get hpn hp, hw, ↓reduceIte]
    exact ih h
  | case2 p hp hw =>
    rw [Xref.spacesAt]
    simp only [hA.lt' h, ↓reduceDIte, hA.get h hp, hw, ↓reduceIte, Bool.false_eq_true]
  | case3 p hp => have := hA.le; omega

/-- The digit test below the window is the same in `b'`. -/
theorem digitAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p : Nat} (h : p < n) :
    Xref.digitAt b' p = Xref.digitAt b p := by
  unfold Xref.digitAt
  rw [hA.getOpt h]

/-- A digit run ending below the window reads the same in `b'`. -/
theorem digitsAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (p acc f : Nat)
    (h : (Xref.digitsAt b p acc f).2 < n) :
    Xref.digitsAt b' p acc f = Xref.digitsAt b p acc f := by
  induction f generalizing p acc with
  | zero => rfl
  | succ f ih =>
    have hp : p < n := by have := PrefixStable.le_digitsAt b p acc (f + 1); omega
    simp only [Xref.digitsAt] at h ⊢
    rw [hA.getOpt hp]
    split
    · split
      · rename_i x hx hd
        rw [hx] at h
        simp only [hd, ↓reduceIte] at h
        exact ih _ _ h
      · rfl
    · rfl

/-- A number ending below the window reads the same in `b'`. -/
theorem natAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p v e : Nat}
    (h : Xref.natAt b p = some (v, e)) (he : e < n) : Xref.natAt b' p = some (v, e) := by
  unfold Xref.natAt at h ⊢
  split at h
  rename_i v' e' hd
  have hv : (v', e') = (v, e) := by
    by_cases hc : (p < e' && !Xref.digitAt b e') = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact h
    · simp [hc] at h
  simp only [Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  rw [digitsAt_agree hA p 0 10 (by rw [hd]; exact he), hd]
  simp only
  rw [digitAt_agree hA he]
  exact h

/-- An EOL ending below the window reads the same in `b'`. -/
theorem eolAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p e : Nat}
    (h : Xref.eolAt b p = some e) (he : e < n) : Xref.eolAt b' p = some e := by
  have := Xref.eolAt_pos h
  unfold Xref.eolAt at h ⊢
  rw [hA.getOpt (show p < n by omega)]
  split
  · rename_i h13
    simp only [h13, ↓reduceIte] at h
    by_cases hp1 : p + 1 < n
    · rw [hA.getOpt hp1]; exact h
    · split at h <;> (simp only [Option.some.injEq] at h; omega)
  · rename_i h13
    simp only [h13, ↓reduceIte] at h
    exact h

/-- A subsection header ending below the window reads the same in `b'`. -/
theorem header_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {q st c e : Nat}
    (h : Xref.header b q = some (st, c, e)) (he : e < n) :
    Xref.header b' q = some (st, c, e) := by
  unfold Xref.header at h ⊢
  split at h
  · simp at h
  · rename_i st' e1 h1
    have p1 := Xref.natAt_pos h1
    split at h
    · rename_i hsp
      split at h
      · simp at h
      · rename_i c' e2 h2
        have p2 := Xref.natAt_pos h2
        have s1 := Xref.le_spacesAt b e1
        have s2 := Xref.le_spacesAt b e2
        split at h
        · simp at h
        · rename_i e3 h3
          have p3 := Xref.eolAt_pos h3
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [natAt_agree hA h1 (by omega)]
          simp only
          rw [hA.getOpt (show e1 < n by omega)]
          simp only [hsp, ↓reduceIte]
          rw [spacesAt_agree hA e1 (by omega), natAt_agree hA h2 (by omega)]
          simp only
          rw [spacesAt_agree hA e2 (by omega), eolAt_agree hA h3 he]
    · simp at h

/-- A 20-byte entry below the window reads the same in `b'`. -/
theorem entryAt_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {p : Nat}
    (h : p + 20 ≤ n) : Xref.entryAt b' p = Xref.entryAt b p := by
  rw [Xref.entryAt_eq, Xref.entryAt_eq]
  congr 1
  have hle := hA.le
  have hle' := hA.le'
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]
    omega
  · intro k h1 h2
    simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
    simp only [List.length_take, List.length_drop, Array.length_toList,
      ByteArray.size_data] at h2
    have hk : p + k < n := by omega
    have := hA.get hk (hA.lt hk) (hA.lt' hk)
    simpa [ByteArray.getElem_eq_getElem_data] using this

/-- The offset of an in-use entry is below `n` (free and compressed entries carry no byte
offset into the input). -/
def EntryBelow (n : Nat) (e : Xref.XrefEntry) : Prop :=
  ∀ o g, e = .inUse o g → o < n

/-- Every in-use offset of a section is below `n`. -/
def EntriesBelow (n : Nat) (sec : Xref.XrefSection) : Prop :=
  ∀ x ∈ sec.entries, EntryBelow n x.2

/-- The classic range check passes in `b'` for an entry whose offset is below the window. -/
theorem entryOk_agree {n m m' : Nat} (hn : n ≤ m') {e : Xref.XrefEntry}
    (h : Xref.entryOk m e = true) (hb : EntryBelow n e) : Xref.entryOk m' e = true := by
  cases e with
  | free o g => simpa [Xref.entryOk] using h
  | inUse o g =>
    have := hb o g rfl
    simp only [Xref.entryOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, h.2⟩
  | compressed s i => simp [Xref.entryOk] at h

/-- The entry loop only adds to its accumulator. -/
theorem entries_sub {b : ByteArray} (k : Nat) (p num : Nat) (acc : List (Nat × Xref.XrefEntry))
    {l : List (Nat × Xref.XrefEntry)} (h : Xref.entries b p num k acc = .ok l) :
    ∀ x ∈ acc, x ∈ l := by
  induction k generalizing p num acc with
  | zero => simp only [Xref.entries, Except.ok.injEq] at h; subst h; exact fun _ hx => hx
  | succ k ih =>
    simp only [Xref.entries] at h
    split at h
    · simp at h
    · split at h
      · intro x hx
        exact ih _ _ _ h x (List.mem_cons_of_mem _ hx)
      · simp at h

/-- Entries below the window read the same in `b'`, when their offsets are below it too. -/
theorem entries_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') (k : Nat) (p num : Nat)
    (acc : List (Nat × Xref.XrefEntry)) {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.entries b p num k acc = .ok l) (hk : p + 20 * k ≤ n)
    (hl : ∀ x ∈ l, EntryBelow n x.2) :
    Xref.entries b' p num k acc = .ok l := by
  induction k generalizing p num acc with
  | zero => exact h
  | succ k ih =>
    simp only [Xref.entries] at h ⊢
    rw [entryAt_agree hA (by omega)]
    split at h
    · simp at h
    · rename_i e he
      split at h
      · rename_i hok
        have hb : EntryBelow n e := hl (num, e) (entries_sub _ _ _ _ h _ List.mem_cons_self)
        simp only [entryOk_agree hA.le' hok hb, ↓reduceIte]
        exact ih _ _ _ h (by omega)
      · simp at h

/-- The subsection loop only adds to its accumulator. -/
theorem sections_sub {limits : Limits} {b : ByteArray} {q total : Nat}
    {acc l : List (Nat × Xref.XrefEntry)} {t : Nat}
    (h : Xref.sections limits b q total acc = .ok (l, t)) : ∀ x ∈ acc, x ∈ l := by
  fun_induction Xref.sections limits b q total acc with
  | case1 =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact fun _ hx => hx
  | case7 q total acc hm st c e hh hl1 hl2 hs acc' he hq ih =>
    intro x hx
    exact ih h x (entries_sub _ _ _ _ he x hx)
  | _ => simp at h

/-- The subsection loop ending below the window gives the same result in `b'`, when the
in-use offsets it collects are below the window too. -/
theorem sections_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {limits : Limits}
    (q total : Nat) (acc : List (Nat × Xref.XrefEntry)) {l : List (Nat × Xref.XrefEntry)}
    {t : Nat} (h : Xref.sections limits b q total acc = .ok (l, t)) (ht : t < n)
    (hl : ∀ x ∈ l, EntryBelow n x.2) :
    Xref.sections limits b' q total acc = .ok (l, t) := by
  fun_induction Xref.sections limits b q total acc with
  | case1 q total acc hm =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [Xref.sections]
    rw [matchAt_agree hA (by simp [Xref.kwTrailer]; omega)]
    simp only [hm, ↓reduceIte, h.1, h.2]
  | case7 q total acc hm st c e hh hl1 hl2 hs acc' he hq ih =>
    have h7 := PrefixStable.sections_pos h
    have hw := Xref.le_skipWhite b (e + 20 * c)
    rw [Xref.sections]
    rw [matchAt_agree hA (by simp [Xref.kwTrailer]; omega)]
    simp only [hm, ↓reduceIte, Bool.false_eq_true]
    rw [header_agree hA hh (by omega)]
    simp only [hl1, hl2, ↓reduceIte, show ¬ b'.size < e + 20 * c by have := hA.le'; omega,
      ↓reduceDIte]
    rw [entries_agree hA c e st acc he (by omega) (fun x hx => hl x (sections_sub h x hx))]
    simp only [hq, ↓reduceDIte]
    rw [skipWhite_agree hA _ (by omega)]
    exact ih h
  | _ => simp at h

/-- The entries collected for a section are its entries (sorted). -/
theorem mkSection_mem {acc : List (Nat × Xref.XrefEntry)} {sec : Xref.XrefSection}
    (h : Xref.mkSection acc = some sec) {x : Nat × Xref.XrefEntry} (hx : x ∈ acc) :
    x ∈ sec.entries := by
  unfold Xref.mkSection Xref.ofSorted at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simpa using hx
  · simp at h

/-- The trailer dictionary ending below the window reads the same in `b'`. -/
theorem finish_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {limits : Limits}
    {pos t : Nat} {acc : List (Nat × Xref.XrefEntry)} {sec : Xref.XrefSection}
    {tr : Xref.Trailer} {r : Nat}
    (h : Xref.finish limits b pos t acc = .ok (sec, tr, r)) (hr : r < n) :
    Xref.finish limits b' pos t acc = .ok (sec, tr, r) := by
  unfold Xref.finish at h ⊢
  split at h
  · simp at h
  · rename_i d r1 h1
    have hr1 : r1 = r := by
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.2
    subst hr1
    unfold ObjParse.parseObject at h1 ⊢
    rw [parseObj_dict_agree hA h1 hr]
    exact h
  · simp at h

/-- The collected entries of a successful `finish` are the section's entries. -/
theorem finish_mem {limits : Limits} {b : ByteArray} {pos t : Nat}
    {acc : List (Nat × Xref.XrefEntry)} {sec : Xref.XrefSection} {tr : Xref.Trailer} {r : Nat}
    (h : Xref.finish limits b pos t acc = .ok (sec, tr, r)) :
    ∀ x ∈ acc, x ∈ sec.entries := by
  unfold Xref.finish at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i sec' hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact fun x hx => mkSection_mem hs hx
  · simp at h

/-- A classic table that parses at `pos` ends more than four bytes after it (after the `xref`
keyword and its whitespace byte). -/
theorem parseXrefTable_pos {limits : Limits} {b : ByteArray} {pos : Nat}
    {sec : Xref.XrefSection} {tr : Xref.Trailer} {r : Nat}
    (h : Xref.parseXrefTable limits b pos = .ok (sec, tr, r)) : pos + 4 < r := by
  unfold Xref.parseXrefTable at h
  split at h
  · split at h
    · simp at h
    · rename_i acc t hs
      have h7 := PrefixStable.sections_pos hs
      have hw := Xref.le_skipWhite b (pos + 4)
      unfold Xref.finish at h
      split at h
      · simp at h
      · rename_i d r1 h1
        have := ObjParse.parseObj_pos h1
        split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            omega
      · simp at h
  · simp at h

/-- **Classic tables have a read window**: a table (and trailer) that parses at `pos` in `b`,
ends strictly below `n` and has its in-use offsets below `n` parses the same way in `b'`. -/
theorem parseXrefTable_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {limits : Limits}
    {pos : Nat} {sec : Xref.XrefSection} {tr : Xref.Trailer} {r : Nat}
    (h : Xref.parseXrefTable limits b pos = .ok (sec, tr, r)) (hr : r < n)
    (hl : EntriesBelow n sec) :
    Xref.parseXrefTable limits b' pos = .ok (sec, tr, r) := by
  have hpos := parseXrefTable_pos h
  unfold Xref.parseXrefTable at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · simp at h
    · rename_i acc t hs
      have h7 := PrefixStable.sections_pos hs
      have hw := Xref.le_skipWhite b (pos + 4)
      have hfin := h
      unfold Xref.finish at hfin
      have htr : t < r := by
        split at hfin
        · simp at hfin
        · rename_i d r1 h1
          have := ObjParse.parseObj_pos h1
          split at hfin
          · simp at hfin
          · split at hfin
            · simp at hfin
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
              omega
        · simp at hfin
      rw [matchAt_agree hA (by simp [Xref.kwXref]; omega), hA.getOpt (show pos + 4 < n by omega)]
      simp only [hc.1, hc.2, Bool.and_self, ↓reduceIte]
      rw [skipWhite_agree hA _ (by omega),
        sections_agree hA _ _ _ hs (by omega) (fun x hx => hl x (finish_mem h x hx))]
      exact finish_agree hA h hr
  · simp at h

/-! ## Cross-reference streams -/

/-- An xref-stream entry accepted for one input size is accepted for any size above its
offset (`mkEntry` range-checks only in-use offsets against the size). -/
theorem mkEntry_agree {n m m' size k t f2 f3 at_ : Nat} (hn : n ≤ m') {e : Xref.XrefEntry}
    (h : Xref.Stream.mkEntry m size k t f2 f3 at_ = .ok e) (hb : EntryBelow n e) :
    Xref.Stream.mkEntry m' size k t f2 f3 at_ = .ok e := by
  unfold Xref.Stream.mkEntry at h ⊢
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte] at h ⊢; exact h
  · by_cases h1 : t = 1
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at h ⊢
      by_cases hs : m ≤ f2
      · simp [hs] at h
      · simp only [hs, ↓reduceIte] at h
        split at h
        · simp only [Except.ok.injEq] at h
          have := hb f2 f3 h.symm
          simp only [show ¬ m' ≤ f2 by omega, ↓reduceIte, *]
        · simp at h
    · simp only [h0, h1, ↓reduceIte] at h ⊢; exact h

/-- The row loop only adds to its accumulator. -/
theorem rows_sub {m size at_ : Nat} (data : ByteArray) (w : Xref.Stream.Widths) (k : Nat)
    (j p : Nat) (acc : List (Nat × Xref.XrefEntry)) {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.rows m size at_ data w j p k acc = .ok l) : ∀ x ∈ acc, x ∈ l := by
  induction k generalizing j p acc with
  | zero => simp only [Xref.Stream.rows, Except.ok.injEq] at h; subst h; exact fun _ hx => hx
  | succ k ih =>
    simp only [Xref.Stream.rows] at h
    split at h
    · simp at h
    · intro x hx
      exact ih _ _ _ h x (List.mem_cons_of_mem _ hx)

/-- Xref-stream rows accepted for one input size are accepted for any size above their
in-use offsets. -/
theorem rows_agree {n m m' size at_ : Nat} (hn : n ≤ m') (data : ByteArray)
    (w : Xref.Stream.Widths) (k : Nat) (j p : Nat) (acc : List (Nat × Xref.XrefEntry))
    {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.rows m size at_ data w j p k acc = .ok l)
    (hl : ∀ x ∈ l, EntryBelow n x.2) :
    Xref.Stream.rows m' size at_ data w j p k acc = .ok l := by
  induction k generalizing j p acc with
  | zero => exact h
  | succ k ih =>
    simp only [Xref.Stream.rows] at h ⊢
    split at h
    · simp at h
    · rename_i e he
      rw [mkEntry_agree hn he (hl _ (rows_sub _ _ _ _ _ _ h _ List.mem_cons_self))]
      exact ih _ _ _ h

/-- The subsection loop of an xref stream only adds to its accumulator. -/
theorem subsections_sub {m size at_ : Nat} (data : ByteArray) (w : Xref.Stream.Widths)
    (p : Nat) (subs : List (Nat × Nat)) (acc : List (Nat × Xref.XrefEntry))
    {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.subsections m size at_ data w p subs acc = .ok l) :
    ∀ x ∈ acc, x ∈ l := by
  induction subs generalizing p acc with
  | nil => simp only [Xref.Stream.subsections, Except.ok.injEq] at h; subst h; exact fun _ hx => hx
  | cons sc rest ih =>
    obtain ⟨st, c⟩ := sc
    simp only [Xref.Stream.subsections] at h
    split at h
    · simp at h
    · rename_i acc' ha
      intro x hx
      exact ih _ _ h x (rows_sub _ _ _ _ _ _ ha x hx)

/-- Xref-stream subsections accepted for one input size are accepted for any size above
their in-use offsets. -/
theorem subsections_agree {n m m' size at_ : Nat} (hn : n ≤ m') (data : ByteArray)
    (w : Xref.Stream.Widths) (p : Nat) (subs : List (Nat × Nat))
    (acc : List (Nat × Xref.XrefEntry)) {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.subsections m size at_ data w p subs acc = .ok l)
    (hl : ∀ x ∈ l, EntryBelow n x.2) :
    Xref.Stream.subsections m' size at_ data w p subs acc = .ok l := by
  induction subs generalizing p acc with
  | nil => exact h
  | cons sc rest ih =>
    obtain ⟨st, c⟩ := sc
    simp only [Xref.Stream.subsections] at h ⊢
    split at h
    · simp at h
    · rename_i acc' ha
      rw [rows_agree hn data w c st p acc ha (fun x hx => hl x (subsections_sub _ _ _ _ _ h x hx))]
      exact ih _ _ h

/-- **Xref streams have a read window**: an xref stream whose indirect object ends strictly
below `n` and whose in-use offsets are below `n` parses the same way in `b'`. -/
theorem parseXrefStream_agree {n : Nat} {b b' : ByteArray} (hA : Agree n b b')
    {limits : Limits} {off : Nat} {x : Xref.XrefSection × Xref.Trailer}
    (h : Xref.Stream.parseXrefStream limits b off = .ok x)
    (hr : ∀ io r, ObjParse.parseIndirect limits b off = .ok (io, r) → r < n)
    (hl : EntriesBelow n x.1) :
    Xref.Stream.parseXrefStream limits b' off = .ok x := by
  unfold Xref.Stream.parseXrefStream at h ⊢
  cases hp : ObjParse.parseIndirect limits b off with
  | error e =>
    rw [hp] at h
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    split at h <;> simp at h
  | ok v =>
    obtain ⟨io, r⟩ := v
    have hoff := parseIndirect_lt hp
    have hrn := hr io r hp
    rw [digitAt_agree hA (show off < n by omega), parseIndirect_agree hA hp hrn]
    rw [hp] at h
    have hle := hA.le'
    generalize b.size = m at h
    generalize b'.size = m' at hle ⊢
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · simp at h
    · try simp only [*, ↓reduceIte, Bool.false_eq_true]
      split at h
      · rename_i st hb
        try simp only [hb]
        split at h
        · simp at h
        · rename_i hty
          try simp only [hty, ↓reduceIte, Bool.false_eq_true]
          split at h
          · simp at h
          · rename_i tr htr
            try simp only [htr]
            split at h
            · simp at h
            · rename_i w hw
              try simp only [hw]
              split at h
              · simp at h
              · rename_i subs hs
                try simp only [hs]
                split at h
                · simp at h
                · rename_i hany
                  try simp only [hany, ↓reduceIte, Bool.false_eq_true]
                  split at h
                  · simp at h
                  · rename_i hmax
                    try simp only [hmax, ↓reduceIte]
                    split at h
                    · simp at h
                    · rename_i data hdata
                      try simp only [hdata]
                      split at h
                      · simp at h
                      · rename_i hsz
                        try simp only [hsz, ↓reduceIte, Bool.false_eq_true]
                        split at h
                        · simp at h
                        · rename_i acc hacc
                          have hacc' : ∀ y ∈ acc, EntryBelow n y.2 := by
                            intro y hy
                            split at h
                            · simp at h
                            · rename_i sec hsec
                              simp only [Except.ok.injEq] at h
                              subst h
                              exact hl y (mkSection_mem hsec hy)
                          rw [subsections_agree hle _ _ _ _ _ hacc hacc']
                          exact h
      · simp at h


/-! ## Sections inside a window -/

open SafePdf.Core.Xref.Chain (Revision walk loadChain parseSection hybridStm step Seen)

/-- **The section at `o` lies within the first `n` bytes of `b`**: either a classic table
(keyword `xref`) that parses with its trailer, ends strictly before `n` and lists in-use
offsets below `n` only, or an xref stream object that parses, ends strictly before `n`, and
whose section lists in-use offsets below `n` only. -/
def SectionWithin (limits : Limits) (b : ByteArray) (n o : Nat) : Prop :=
  (Xref.matchAt b o Xref.kwXref = true ∧ ∃ sec tr r,
      Xref.parseXrefTable limits b o = .ok (sec, tr, r) ∧ r < n ∧ EntriesBelow n sec) ∨
  (∃ io r x, ObjParse.parseIndirect limits b o = .ok (io, r) ∧ r < n ∧
      Xref.Stream.parseXrefStream limits b o = .ok x ∧ EntriesBelow n x.1)

/-- A section within the window starts inside it. -/
theorem SectionWithin.lt {limits : Limits} {b : ByteArray} {n o : Nat}
    (hw : SectionWithin limits b n o) : o < n := by
  rcases hw with ⟨-, sec, tr, r, ht, hr, -⟩ | ⟨io, r, x, hp, hr, -, -⟩
  · have := parseXrefTable_pos ht
    omega
  · have := parseIndirect_lt hp
    omega

/-- **A section within the window reads the same in `b'`** (`Unambiguous.SameAt`): the section
parse, the `xref` keyword test and the xref-stream parse agree. -/
theorem sameAt_of_within {n : Nat} {b b' : ByteArray} (hA : Agree n b b') {limits : Limits}
    {o : Nat} (hw : SectionWithin limits b n o) : Unambiguous.SameAt limits b b' o := by
  rcases hw with ⟨hm, sec, tr, r, ht, hr, hl⟩ | ⟨io, r, x, hp, hr, hx, hl⟩
  · have hpos := parseXrefTable_pos ht
    have hm' : Xref.matchAt b' o Xref.kwXref = Xref.matchAt b o Xref.kwXref :=
      matchAt_agree hA (by simp [Xref.kwXref]; omega)
    have hd := PrefixStable.digitAt_of_matchAt_xref hm
    have hd' := PrefixStable.digitAt_of_matchAt_xref (hm'.trans hm)
    refine ⟨?_, hm', ?_⟩
    · unfold parseSection
      rw [hm', hm]
      simp only [↓reduceIte]
      rw [parseXrefTable_agree hA ht hr hl, ht]
    · rw [PrefixStable.parseXrefStream_of_not_digit hd,
        PrefixStable.parseXrefStream_of_not_digit hd']
  · have hd := PrefixStable.digitAt_of_parseXrefStream hx
    have hx' := parseXrefStream_agree hA hx (fun io' r' hp' => by
      rw [hp] at hp'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hp'
      obtain ⟨-, rfl⟩ := hp'
      exact hr) hl
    have hm := PrefixStable.matchAt_xref_of_digit hd
    have hm' := PrefixStable.matchAt_xref_of_digit (PrefixStable.digitAt_of_parseXrefStream hx')
    refine ⟨?_, by rw [hm, hm'], by rw [hx, hx']⟩
    unfold parseSection
    simp only [hm, hm', Bool.false_eq_true, ↓reduceIte, hx, hx']

/-! ## The chain -/

/-- **Frame lemma for one step, any sizes.** `Unambiguous.step_frame` with the size
hypothesis `bytes.size ≤ bytes'.size` replaced by: the step's offsets are inside `bytes'`. -/
theorem step_frame_lt {limits : Limits} {bytes bytes' : ByteArray}
    {off : Nat} {visited : List Nat} {hnd : visited.Nodup} {sn : Seen visited}
    {so : Xref.Chain.StepOk bytes visited} {k : Nat}
    (h : step limits bytes off visited hnd sn = (.ok so, k))
    {visited' : List Nat} (hnd' : visited'.Nodup) (sn' : Seen visited')
    (hfresh : ∀ o ∈ so.revs.map Revision.offset, o ∉ visited')
    (hbud : so.revs.length + visited'.length ≤ limits.maxRevisions)
    (hsame : ∀ o ∈ so.revs.map Revision.offset, Unambiguous.SameAt limits bytes bytes' o)
    (hin : ∀ o ∈ so.revs.map Revision.offset, o < bytes'.size) :
    ∃ so' k', step limits bytes' off visited' hnd' sn' = (.ok so', k') ∧ so'.revs = so.revs ∧
      so'.prev? = so.prev? := by
  obtain ⟨sec, tr, hp, hprev, hcase⟩ := Unambiguous.step_ok_shape h
  have hlt := hin
  have hndo := (List.nodup_append.mp so.nodup).1
  rcases hcase with ⟨hh, hrevs⟩ | ⟨s, sec2, tr2, hh, hp2, hrevs⟩
  · rw [hrevs] at hfresh hbud hsame hlt
    simp only [List.map_cons, List.map_nil, Revision.offset, List.mem_singleton,
      forall_eq] at hfresh hsame hlt
    obtain ⟨hs1, hs2, -⟩ := hsame
    have hh' : hybridStm bytes' off tr = none := by
      unfold hybridStm at hh ⊢
      rw [hs2]; exact hh
    obtain ⟨so', k', hst, hr', hp'⟩ := Unambiguous.step_of_plain hnd' sn' hlt hfresh
      (by simp at hbud; omega) (hs1.trans hp) hh'
    exact ⟨so', k', hst, hr'.trans hrevs.symm, hp'.trans hprev.symm⟩
  · rw [hrevs] at hfresh hbud hsame hlt hndo
    simp only [List.map_cons, List.map_nil, Revision.offset, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at hfresh hsame hlt
    simp only [List.map_cons, List.map_nil, Revision.offset, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hndo
    obtain ⟨⟨hs1, hs2, -⟩, ⟨-, -, hs3⟩⟩ := hsame
    have hh' : hybridStm bytes' off tr = some s := by
      unfold hybridStm at hh ⊢
      rw [hs2]; exact hh
    obtain ⟨so', k', hst, hr', hp'⟩ := Unambiguous.step_of_hybrid hnd' sn' hlt.1
      hfresh.1 hlt.2 (fun he => hndo.1 he.symm) hfresh.2
      (by simp at hbud; omega) (hs1.trans hp) hh' (hs3.trans hp2)
    exact ⟨so', k', hst, hr'.trans hrevs.symm, hp'.trans hprev.symm⟩

/-- **Frame lemma for the walk, any sizes.** `Unambiguous.walk_frame` with the size
hypothesis replaced by: the walk's offsets are inside `bytes'`. So `bytes'` may be shorter
than `bytes`, as a signed prefix of the file is. -/
theorem walk_frame_lt {limits : Limits} {bytes bytes' : ByteArray}
    (off : Nat) (visited : List Nat) (hnd : visited.Nodup) (sn : Seen visited)
    (hlt : ∀ x ∈ visited, x < bytes.size)
    {revs : List Revision} (h : (walk limits bytes off visited hnd sn hlt).1 = .ok revs)
    (visited' : List Nat) (hnd' : visited'.Nodup) (sn' : Seen visited')
    (hlt' : ∀ x ∈ visited', x < bytes'.size)
    (hfresh : ∀ o ∈ revs.map Revision.offset, o ∉ visited')
    (hbud : revs.length + visited'.length ≤ limits.maxRevisions)
    (hsame : ∀ o ∈ revs.map Revision.offset, Unambiguous.SameAt limits bytes bytes' o)
    (hin : ∀ o ∈ revs.map Revision.offset, o < bytes'.size) :
    (walk limits bytes' off visited' hnd' sn' hlt').1 = .ok revs := by
  revert revs visited' hnd' sn' hlt'
  fun_induction walk limits bytes off visited hnd sn hlt with
  | case1 => simp
  | case3 => simp
  | case2 off visited hnd sn hlt so k hs hp =>
    intro revs h visited' hnd' sn' hlt' hfresh hbud hsame hin
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨so', k', hst, hr', hp'⟩ := step_frame_lt hs hnd' sn' hfresh hbud hsame hin
    rw [walk, hst]
    simp only
    rw [hp', hp]
    simp only [hr']
  | case4 off visited hnd sn hlt so k hs p hp rest k' hw ih =>
    intro revs h visited' hnd' sn' hlt' hfresh hbud hsame hin
    simp only [Except.ok.injEq] at h
    subst h
    have hwo := XrefTerm.walk_ok limits bytes p _ so.nodup
      (sn.append (so.revs.map Revision.offset)) _ (by rw [hw])
    simp only [List.map_append, List.mem_append, List.length_append] at hfresh hbud hsame hin
    obtain ⟨so', k'', hst, hr', hp'⟩ := step_frame_lt hs hnd' sn'
      (fun o ho => hfresh o (Or.inl ho)) (by omega) (fun o ho => hsame o (Or.inl ho))
      (fun o ho => hin o (Or.inl ho))
    rw [walk, hst]
    simp only
    rw [hp', hp]
    simp only
    have hih := ih (revs := rest) (by rw [hw]) (so'.revs.map Revision.offset ++ visited')
      so'.nodup (sn'.append (so'.revs.map Revision.offset)) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact so'.lt x hx
        · exact hlt' x hx)
      (fun o ho hmem => by
        rw [hr'] at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact (hwo.2.1 o ho).2 (List.mem_append_left _ hm)
        · exact hfresh o (Or.inr ho) hm)
      (by rw [hr']; simp only [List.length_append, List.length_map]; omega)
      (fun o ho => hsame o (Or.inr ho)) (fun o ho => hin o (Or.inr ho))
    split
    · rename_i e k3 he
      rw [he] at hih
      cases hih
    · rename_i rest' k3 he
      rw [he] at hih
      simp only [Except.ok.injEq] at hih
      rw [hih, hr']

/-- The chain of `bytes` read from offset `s`: the walk of `/Prev` pointers that `loadChain`
runs from the `startxref` offset, started at `s` instead (`chainFrom_startxref`). -/
def chainFrom (limits : Limits) (bytes : ByteArray) (s : Nat) : Except Error (List Revision) :=
  (walk limits bytes s [] List.nodup_nil Seen.empty (fun _ hx => absurd hx List.not_mem_nil)).1

/-- `loadChain` is the chain read from the `startxref` offset. -/
theorem chainFrom_startxref {limits : Limits} {bytes : ByteArray} {s : Nat}
    (hs : Xref.findStartxref bytes = .ok s) : loadChain limits bytes = chainFrom limits bytes s :=
  XrefTerm.loadChain_eq hs

/-- **The converse of prefix stability for chains** (task 14.15). Let `P` be a prefix of `B`
whose `startxref` offset is `s`. If the chain of `B` read from `s` is `revs` and each of its
sections lies within `P` (`SectionWithin`), then `P` loads exactly the chain `revs`. -/
theorem loadChain_prefix {limits : Limits} {P B : ByteArray} (hE : Extends P B) {s : Nat}
    (hs : Xref.findStartxref P = .ok s) {revs : List Revision}
    (hc : chainFrom limits B s = .ok revs)
    (hw : ∀ o ∈ revs.map Revision.offset, SectionWithin limits B P.size o) :
    loadChain limits P = .ok revs := by
  rw [chainFrom_startxref hs]
  have hwo := XrefTerm.walk_ok limits B s [] List.nodup_nil Seen.empty _ hc
  exact walk_frame_lt s [] List.nodup_nil Seen.empty _ hc [] List.nodup_nil Seen.empty
    (fun _ hx => absurd hx List.not_mem_nil) (fun _ _ hx => absurd hx List.not_mem_nil)
    (by simpa using hwo.2.2.1)
    (fun o ho => sameAt_of_within (Agree.of_prefix hE) (hw o ho))
    (fun o ho => (hw o ho).lt)


/-! ## Both directions: a prefix loads a chain iff it lies within the prefix -/

/-- A passing classic range check bounds an in-use offset by the input size. -/
theorem entryBelow_of_entryOk {m : Nat} {e : Xref.XrefEntry} (h : Xref.entryOk m e = true) :
    EntryBelow m e := by
  intro o g he
  subst he
  simp only [Xref.entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The entries a classic entry loop adds pass the range check of the input. -/
theorem entries_below {b : ByteArray} (k : Nat) (p num : Nat) (acc : List (Nat × Xref.XrefEntry))
    {l : List (Nat × Xref.XrefEntry)} (h : Xref.entries b p num k acc = .ok l) :
    ∀ x ∈ l, x ∈ acc ∨ EntryBelow b.size x.2 := by
  induction k generalizing p num acc with
  | zero => simp only [Xref.entries, Except.ok.injEq] at h; subst h; exact fun x hx => Or.inl hx
  | succ k ih =>
    simp only [Xref.entries] at h
    split at h
    · simp at h
    · rename_i e he
      split at h
      · rename_i hok
        intro x hx
        rcases ih _ _ _ h x hx with hx | hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (entryBelow_of_entryOk hok)
          · exact Or.inl hx
        · exact Or.inr hx
      · simp at h

/-- The entries a classic subsection loop adds pass the range check of the input. -/
theorem sections_below {limits : Limits} {b : ByteArray} {q total : Nat}
    {acc l : List (Nat × Xref.XrefEntry)} {t : Nat}
    (h : Xref.sections limits b q total acc = .ok (l, t)) :
    ∀ x ∈ l, x ∈ acc ∨ EntryBelow b.size x.2 := by
  fun_induction Xref.sections limits b q total acc with
  | case1 =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact fun x hx => Or.inl hx
  | case7 q total acc hm st c e hh hl1 hl2 hs acc' he hq ih =>
    intro x hx
    rcases ih h x hx with hx | hx
    · exact entries_below _ _ _ _ he x hx
    · exact Or.inr hx
  | _ => simp at h

/-- A section's entries are the collected ones. -/
theorem mem_of_mkSection {acc : List (Nat × Xref.XrefEntry)} {sec : Xref.XrefSection}
    (h : Xref.mkSection acc = some sec) {x : Nat × Xref.XrefEntry} (hx : x ∈ sec.entries) :
    x ∈ acc := by
  unfold Xref.mkSection Xref.ofSorted at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simpa using hx
  · simp at h

/-- **A classic table's in-use offsets are inside its input** (rule X5). -/
theorem parseXrefTable_below {limits : Limits} {b : ByteArray} {pos : Nat}
    {sec : Xref.XrefSection} {tr : Xref.Trailer} {r : Nat}
    (h : Xref.parseXrefTable limits b pos = .ok (sec, tr, r)) : EntriesBelow b.size sec := by
  unfold Xref.parseXrefTable at h
  split at h
  · split at h
    · simp at h
    · rename_i acc t hs
      unfold Xref.finish at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i sec' hsec
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            intro x hx
            rcases sections_below hs x (mem_of_mkSection hsec hx) with hx | hx
            · cases hx
            · exact hx
      · simp at h
  · simp at h

/-- An accepted xref-stream entry has its in-use offset inside the input. -/
theorem mkEntry_below {m size k t f2 f3 at_ : Nat} {e : Xref.XrefEntry}
    (h : Xref.Stream.mkEntry m size k t f2 f3 at_ = .ok e) : EntryBelow m e := by
  intro o g he
  subst he
  unfold Xref.Stream.mkEntry at h
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte] at h
    split at h <;> simp at h
  · by_cases h1 : t = 1
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at h
      by_cases hs : m ≤ f2
      · simp [hs] at h
      · simp only [hs, ↓reduceIte] at h
        split at h
        · simp only [Except.ok.injEq, Xref.XrefEntry.inUse.injEq] at h
          omega
        · simp at h
    · simp only [h0, h1, ↓reduceIte] at h
      split at h
      · split at h
        · simp at h
        · split at h <;> simp at h
      · simp at h

/-- The entries an xref-stream row loop adds have in-use offsets inside the input. -/
theorem rows_below {m size at_ : Nat} (data : ByteArray) (w : Xref.Stream.Widths) (k : Nat)
    (j p : Nat) (acc : List (Nat × Xref.XrefEntry)) {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.rows m size at_ data w j p k acc = .ok l) :
    ∀ x ∈ l, x ∈ acc ∨ EntryBelow m x.2 := by
  induction k generalizing j p acc with
  | zero => simp only [Xref.Stream.rows, Except.ok.injEq] at h; subst h; exact fun x hx => Or.inl hx
  | succ k ih =>
    simp only [Xref.Stream.rows] at h
    split at h
    · simp at h
    · rename_i e he
      intro x hx
      rcases ih _ _ _ h x hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (mkEntry_below he)
        · exact Or.inl hx
      · exact Or.inr hx

/-- The entries an xref-stream subsection loop adds have in-use offsets inside the input. -/
theorem subsections_below {m size at_ : Nat} (data : ByteArray) (w : Xref.Stream.Widths)
    (p : Nat) (subs : List (Nat × Nat)) (acc : List (Nat × Xref.XrefEntry))
    {l : List (Nat × Xref.XrefEntry)}
    (h : Xref.Stream.subsections m size at_ data w p subs acc = .ok l) :
    ∀ x ∈ l, x ∈ acc ∨ EntryBelow m x.2 := by
  induction subs generalizing p acc with
  | nil =>
    simp only [Xref.Stream.subsections, Except.ok.injEq] at h; subst h; exact fun x hx => Or.inl hx
  | cons sc rest ih =>
    obtain ⟨st, c⟩ := sc
    simp only [Xref.Stream.subsections] at h
    split at h
    · simp at h
    · rename_i acc' ha
      intro x hx
      rcases ih _ _ h x hx with hx | hx
      · exact rows_below _ _ _ _ _ _ ha x hx
      · exact Or.inr hx

/-- **An xref stream's in-use offsets are inside its input**, and its indirect object
parses. -/
theorem parseXrefStream_below {limits : Limits} {b : ByteArray} {off : Nat}
    {x : Xref.XrefSection × Xref.Trailer} (h : Xref.Stream.parseXrefStream limits b off = .ok x) :
    (∃ io r, ObjParse.parseIndirect limits b off = .ok (io, r)) ∧ EntriesBelow b.size x.1 := by
  unfold Xref.Stream.parseXrefStream at h
  cases hp : ObjParse.parseIndirect limits b off with
  | error e =>
    rw [hp] at h
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    split at h <;> simp at h
  | ok v =>
    obtain ⟨io, r⟩ := v
    refine ⟨⟨io, r, rfl⟩, ?_⟩
    rw [hp] at h
    generalize b.size = m at h
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · simp at h
                · split at h
                  · simp at h
                  · split at h
                    · simp at h
                    · split at h
                      · simp at h
                      · split at h
                        · simp at h
                        · rename_i acc hacc
                          split at h
                          · simp at h
                          · rename_i sec hsec
                            simp only [Except.ok.injEq] at h
                            subst h
                            intro y hy
                            rcases subsections_below _ _ _ _ _ hacc y (mem_of_mkSection hsec hy)
                              with hy | hy
                            · cases hy
                            · exact hy
      · simp at h

/-- **Every section of a loaded prefix lies within it, read in any extension.** If `P` has a
valid `startxref` and the section at `o` parses in `P` (as a section or as an `/XRefStm`
stream), then in every extension `B` of `P` the section at `o` lies within `P`. -/
theorem within_of_parses {limits : Limits} {P B : ByteArray} (hE : Extends P B) {s : Nat}
    (hs : Xref.findStartxref P = .ok s) {o : Nat} (hp : Unambiguous.ParsesAt limits P o) :
    SectionWithin limits B P.size o := by
  have stream : ∀ x, Xref.Stream.parseXrefStream limits P o = .ok x →
      SectionWithin limits B P.size o := by
    intro x hx
    obtain ⟨⟨io, r, hio⟩, hbel⟩ := parseXrefStream_below hx
    exact Or.inr ⟨io, r, x, PrefixStable.parseIndirect_ext hE hio
      (PrefixStable.parseIndirect_end_lt hs hio), PrefixStable.parseIndirect_end_lt hs hio,
      PrefixStable.parseXrefStream_stable hE hs hx, hbel⟩
  rcases hp with ⟨x, hx⟩ | ⟨x, hx⟩
  · unfold parseSection at hx
    split at hx
    · rename_i hm
      split at hx
      · rename_i sec tr r ht
        exact Or.inl ⟨PrefixStable.matchAt_true_ext hE hm, sec, tr, r,
          PrefixStable.parseXrefTable_stable hE hs ht, PrefixStable.parseXrefTable_end_lt hs ht,
          parseXrefTable_below ht⟩
      · simp at hx
    · exact stream x hx
  · exact stream x hx

/-- **A prefix loads a chain exactly when the chain lies within it** (task 14.15, both
directions). For a prefix `P` of `B`: `P` loads the chain `revs` iff `P` has a `startxref`
offset `s`, the chain of `B` read from `s` is `revs`, and each section of `revs` lies within
`P` in `B` (`SectionWithin`). The right-hand side reads `P` only for its `startxref` line;
everything else is a property of the longer input `B`. -/
theorem loadChain_prefix_iff {limits : Limits} {P B : ByteArray} (hE : Extends P B)
    {revs : List Revision} :
    loadChain limits P = .ok revs ↔
      ∃ s, Xref.findStartxref P = .ok s ∧ chainFrom limits B s = .ok revs ∧
        ∀ o ∈ revs.map Revision.offset, SectionWithin limits B P.size o := by
  constructor
  · intro hl
    cases hs : Xref.findStartxref P with
    | error e =>
      unfold loadChain Xref.Chain.loadChainCounted at hl
      rw [hs] at hl
      cases hl
    | ok s =>
      refine ⟨s, rfl, ?_, fun o ho =>
        within_of_parses hE hs (Unambiguous.loadChain_parses hl o ho)⟩
      have hl' := hl
      rw [chainFrom_startxref hs] at hl'
      have hwo := XrefTerm.walk_ok limits P s [] List.nodup_nil Seen.empty _ hl'
      exact Unambiguous.walk_frame hE.le s [] List.nodup_nil Seen.empty _ hl' []
        List.nodup_nil Seen.empty _ (fun _ _ hx => absurd hx List.not_mem_nil)
        (by simpa using hwo.2.2.1) (Unambiguous.loadChain_sameAt hE hs hl)
  · rintro ⟨s, hs, hc, hw⟩
    exact loadChain_prefix hE hs hc hw

end SafePdf.Spec.PrefixStableRev
