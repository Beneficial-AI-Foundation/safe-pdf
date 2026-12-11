import SafePdf.Shell.Worker.Client

/-!
# One badge rule for both shells (task 14.21)

Plan.md §6 Phase 14 ("Signature verification": the viewers show a badge and a details panel),
`docs/signatures.md` ("Tk bar and macOS badge"), ledger Decisions 14.10a, 14.10b, 14.14 and
14.21. Unverified shell code, but pure: the **class** of a signature's verdict, the **ranking**
of the classes and the **worst** verdict of a document, which both the Tk viewer
(`Shell/App/Sigs.lean`) and the macOS app (`Shell/Ffi/Sigs.lean`) use, so the two shells show
the same class for the same answer of the worker (the texts differ: the Tk bar shows the full
headline, the macOS titlebar short words).

The ranking, from good to bad (`Class.rank`; the worst is shown):

  valid < changed < unsupported < signer not trusted < not verified < invalid

* `valid`: covers the whole document; `changed`: valid, but the displayed document differs from
  the signed one (objects, trailer entries, bytes not displayed, later revisions);
* `unsupported`: a format, algorithm or limit this verifier does not check — its own class, shown
  with the core's `unsupported: …` headline in the details;
* `notTrusted`: the cryptography holds, the chain reaches no supplied anchor;
* `notVerified`: no verdict at all (the file does not open strictly, the worker failed or
  stalled) — never the class of a verdict (`classOf_ne_notVerified`);
* `invalid`: a check failed — the worst.

Proved here: the ranking is a total order on the classes (`Class.le_refl`, `Class.le_trans`,
`Class.le_antisymm`, `Class.le_total`); the worst verdict is one of them (`worst_mem`) and an
upper bound of all of them (`worst_max`); the document's class (`docClass`) is `none` exactly
for a document without signature fields (`docClass_eq_none_iff`), `valid` only when every
signature covers the whole document (`docClass_valid`), and "not verified" without a verdict.
-/

namespace SafePdf.Shell.SigBadge

open SafePdf.Shell.Worker (SigOutcome)
open SafePdf.Shell.Worker.Protocol (WireVerdict)
open SafePdf.Core.Sig.Verify (Summary)

/-! ## The classes and their ranking -/

/-- **The class of a badge**, from good to bad (the constructors are in rank order). -/
inductive Class where
  /-- Valid and covering the whole document. -/
  | valid
  /-- Valid, but the document changed after signing (objects, trailer entries, bytes that are
  not displayed) or later revisions are not covered. -/
  | changed
  /-- A format, algorithm or limit this verifier does not check ("unsupported: …"). -/
  | unsupported
  /-- The cryptography holds, the signer is not trusted (no anchor reached, expired, …). -/
  | notTrusted
  /-- No verdict (the file does not open strictly, the request failed or stalled). -/
  | notVerified
  /-- A check failed. -/
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- **How bad a class is** (0: valid; the worst shown is the highest). -/
def Class.rank : Class → Nat
  | .valid => 0 | .changed => 1 | .unsupported => 2 | .notTrusted => 3 | .notVerified => 4
  | .invalid => 5

/-- The ranking as an order: `a ≤ b` when `a` is at most as bad as `b`. -/
instance : LE Class := ⟨fun a b => a.rank ≤ b.rank⟩

/-- The order is decidable (by the ranks). -/
instance (a b : Class) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- Different classes have different ranks. -/
theorem Class.rank_inj {a b : Class} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Class.rank] at h)

/-- The order is reflexive. -/
theorem Class.le_refl (a : Class) : a ≤ a := Nat.le_refl a.rank

/-- The order is transitive. -/
theorem Class.le_trans {a b c : Class} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  Nat.le_trans (show a.rank ≤ b.rank from h₁) h₂

/-- The order is antisymmetric (the ranking ranks every class differently). -/
theorem Class.le_antisymm {a b : Class} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b :=
  Class.rank_inj (Nat.le_antisymm h₁ h₂)

/-- **The order is total**: of two classes one is at most as bad as the other. -/
theorem Class.le_total (a b : Class) : a ≤ b ∨ b ≤ a := Nat.le_total a.rank b.rank

#guard [Class.valid, .changed, .unsupported, .notTrusted, .notVerified, .invalid].map Class.rank ==
  [0, 1, 2, 3, 4, 5]

/-! ## The class of a verdict -/

/-- **The class of a summary** (`Core.Sig.Verify.Summary`). -/
def Class.ofSummary : Summary → Class
  | .validWhole => .valid
  | .validChanged _ | .validTrailer .. | .validUnshown _ => .changed
  | .notTrusted .. => .notTrusted
  | .unsupported _ => .unsupported
  | .invalid _ => .invalid

/-- **The class of a verdict** (of its summary). -/
def classOf (v : WireVerdict) : Class := Class.ofSummary v.summary

/-- A summary's class is `valid` only for "covers the whole document". -/
theorem Class.ofSummary_valid {s : Summary} (h : Class.ofSummary s = .valid) : s = .validWhole := by
  cases s <;> simp_all [Class.ofSummary]

/-- A verdict is never "not verified": that class is for an outcome without a verdict. -/
theorem classOf_ne_notVerified (v : WireVerdict) : classOf v ≠ .notVerified := by
  unfold classOf
  cases v.summary <;> simp [Class.ofSummary]

/-! ## The worst verdict -/

/-- **The worst verdict**: the first of the highest `Class.rank` (`none`: no verdict). -/
def worst : List WireVerdict → Option WireVerdict
  | [] => none
  | v :: vs =>
    match worst vs with
    | none => some v
    | some w => if (classOf w).rank ≤ (classOf v).rank then some v else some w

/-- **The worst verdict is one of them.** -/
theorem worst_mem (vs : List WireVerdict) (w : WireVerdict) (h : worst vs = some w) : w ∈ vs := by
  induction vs generalizing w with
  | nil => simp [worst] at h
  | cons v vs ih =>
    simp only [worst] at h
    split at h
    · cases h; simp
    · rename_i w' hw
      split at h
      · cases h; simp
      · cases h; exact List.mem_cons_of_mem _ (ih _ hw)

/-- A verdict list has a worst verdict exactly when it is not empty. -/
theorem worst_isSome (vs : List WireVerdict) : (worst vs).isSome = !vs.isEmpty := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [worst, List.isEmpty_cons, Bool.not_false]
    split
    · rfl
    · split <;> rfl

/-- **The worst verdict is an upper bound**: every verdict is at most as bad as it. -/
theorem worst_max (vs : List WireVerdict) (w : WireVerdict) (h : worst vs = some w) :
    ∀ v ∈ vs, (classOf v).rank ≤ (classOf w).rank := by
  induction vs generalizing w with
  | nil => simp [worst] at h
  | cons v vs ih =>
    simp only [worst] at h
    split at h
    · rename_i hn
      cases h
      intro u hu
      cases hu with
      | head => exact Nat.le_refl _
      | tail _ hu =>
        have hs := worst_isSome vs
        rw [hn] at hs
        cases vs with
        | nil => cases hu
        | cons x xs => simp at hs
    · rename_i w' hw
      have ihw := ih w' hw
      split at h
      · rename_i hle
        cases h
        intro u hu
        cases hu with
        | head => exact Nat.le_refl _
        | tail _ hu => exact Nat.le_trans (ihw u hu) hle
      · rename_i hle
        cases h
        intro u hu
        cases hu with
        | head => exact Nat.le_of_lt (Nat.lt_of_not_le hle)
        | tail _ hu => exact ihw u hu

/-! ## The document's class -/

/-- **The class of a document's badge** for the worker's answer (`none`: no badge, the document
has no signature field): the worst verdict's class, or `notVerified` without a verdict. -/
def docClass : SigOutcome → Option Class
  | .verdicts vs => (worst vs).map classOf
  | .notVerified _ | .failed _ => some .notVerified

/-- **No badge exactly when the document has no signature field.** -/
theorem docClass_eq_none_iff (o : SigOutcome) : docClass o = none ↔ o = .verdicts [] := by
  cases o with
  | verdicts vs =>
    have hs := worst_isSome vs
    cases vs with
    | nil => simp [docClass, worst]
    | cons v vs =>
      simp only [docClass, Option.map_eq_none_iff, SigOutcome.verdicts.injEq, reduceCtorEq,
        iff_false]
      intro h
      rw [h] at hs
      simp at hs
  | notVerified _ => simp [docClass]
  | failed _ => simp [docClass]

/-- **The document's class is the class of one of its signatures** and at least as bad as every
signature's. -/
theorem docClass_verdicts {vs : List WireVerdict} {c : Class}
    (h : docClass (.verdicts vs) = some c) :
    (∃ w ∈ vs, classOf w = c) ∧ ∀ v ∈ vs, classOf v ≤ c := by
  simp only [docClass, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨⟨w, worst_mem vs w hw, rfl⟩, worst_max vs w hw⟩

/-- **"Valid" only when every signature covers the whole document.** -/
theorem docClass_valid {vs : List WireVerdict} (h : docClass (.verdicts vs) = some .valid) :
    ∀ v ∈ vs, v.summary = .validWhole := by
  intro v hv
  have hle := (docClass_verdicts h).2 v hv
  apply Class.ofSummary_valid
  show classOf v = .valid
  apply Class.rank_inj
  have : (classOf v).rank ≤ 0 := hle
  show _ = 0
  omega

/-- Without a verdict the class is "not verified". -/
theorem docClass_notVerified (w : String) : docClass (.notVerified w) = some .notVerified := rfl

/-- A failed request is "not verified". -/
theorem docClass_failed (w : String) : docClass (.failed w) = some .notVerified := rfl

#guard docClass (.verdicts []) == none
#guard docClass (.verdicts [{ (default : WireVerdict) with summary := .unsupported "x" },
    { (default : WireVerdict) with summary := .notTrusted none "y" }]) == some .notTrusted
#guard docClass (.verdicts [{ (default : WireVerdict) with summary := .validChanged 2 },
    { (default : WireVerdict) with summary := .unsupported "x" }]) == some .unsupported
#guard docClass (.verdicts [{ (default : WireVerdict) with summary := .invalid "x" },
    { (default : WireVerdict) with summary := .notTrusted none "y" }]) == some .invalid

end SafePdf.Shell.SigBadge
