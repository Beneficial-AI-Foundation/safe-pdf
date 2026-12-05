import SafePdf.Core.Raster.Stroke

/-!
# The 64-bit fast paths compute the exact fixed-point definitions (task 13.19)

Plan.md §6 Phase 13 (hardening: time), §5.1 (spec, efficient implementation, equivalence),
§3 rule 2. Compiled Lean keeps an `Int` unboxed only while `|v| ≤ 2³¹ − 1`, and a `Fixed`
value is stored as `raw = value · 10⁶`, so each product of two coordinates was a GMP number.
The exact definitions stay the specification; the compiler is redirected to 64-bit versions
by `@[csimp]` lemmas, which must sit next to the definitions (in `Core/Content/GState.lean`
and `Core/Raster/Fill.lean`) because `csimp` only acts on code compiled after it:

| exact (spec) | compiled as | equality | guard of the 64-bit branch |
|---|---|---|---|
| `Content.Fixed.clamp` | `Fixed.clampW` | `Fixed.clamp_eq_clampW` | `fits31` (then in range) |
| `Content.Fixed.ofDecimal` | `Fixed.ofDecimalW` | `Fixed.ofDecimal_eq_ofDecimalW` | scale `≤ 6` (table `pow10I`) |
| `Content.Fixed.mul` | `Fixed.mulW` | `Fixed.mul_eq_mulW` | both raws `fits31` |
| `Content.Fixed.div` | `Fixed.divW` | `Fixed.div_eq_divW` | both raws `fits31`, divisor `≠ 0` |
| `Content.Matrix.apply` | `Matrix.applyW` | `Matrix.apply_eq_applyW` | all 8 raws `fits31` |
| `Content.Matrix.mul` | `Matrix.mulW` | `Matrix.mul_eq_mulW` | all 12 raws `fits31` |
| `Fill.IAff.ofAff?` | `IAff.ofAffW?` | `ofAff?_eq_ofAffW?` | none (lcm via `lcmW`) |
| `Fill.toSub` | `toSubW` | `toSub_eq_toSubW` | numerator and denominator `fits31` |
| `Fill.bezAt` | `bezAtW` | `bezAt_eq_bezAtW` | `bezOk` (`n ≤ 512`, coordinates `±2³⁰`), `k ≤ n` |
| `Fill.cubicFD` | `cubicFDW` | `cubicFD_eq_cubicFDW` | `bezOk` |

Task 13.20 adds the transform and stroke paths: core's `Rat.mul`/`Rat.add` normalise with
`Nat.gcd`, which the runtime computes through GMP even for small values, and the stroker's
divisors `S · f` exceed 64 bits on most chords of plots:

| exact (spec) | compiled as | equality | guard of the 64-bit branch |
|---|---|---|---|
| `Geom.Aff.mul` | `Aff.mulW` (entries by `qmulW`, `qaddW`) | `Aff.mul_eq_mulW` (`qmulW_eq`, `qaddW_eq`) | per operation: numerators and denominators `small31` |
| `roundDivI (±A·2³⁶) (S·f)` in `Stroke.mkSegW` | `rdiv36f` | `rdiv36f_eq` | `rfitf A S f` (`A / S < 2²⁶`, `S ≤ 2⁶²`, `0 < f ≤ 2⁶²`) |

(`mkSegW` is not a `csimp` target: `mkSeg` tries it and falls back to `mkSegExact`; the two
agree by the kernel theorems and the tests, as before.)

Outside its guard each fast definition *is* the exact one (the `else` branch). This file
collects the equalities (`compiled_eq_exact`) and states what the compiled code computes
inside the guards, in terms of the exact arithmetic: the 64-bit result, read back as an
`Int`, is the exact rounded value (`mul_fast`, `apply_fast`, `toSub_fast`, `bezAt_fast`,
`qmulW_fast`, `qaddW_fast`).
-/

namespace SafePdf.Spec.FixedFast

open SafePdf.Core
open SafePdf.Core.Content
open SafePdf.Core.Raster.Fill

/-- **Every 64-bit fast path equals its exact definition** (the `@[csimp]` lemmas). -/
theorem compiled_eq_exact :
    (@Fixed.clamp = @Fixed.clampW) ∧ (@Fixed.ofDecimal = @Fixed.ofDecimalW) ∧
    (@Fixed.mul = @Fixed.mulW) ∧ (@Fixed.div = @Fixed.divW) ∧ (@Matrix.apply = @Matrix.applyW) ∧
    (@Matrix.mul = @Matrix.mulW) ∧ (@IAff.ofAff? = @IAff.ofAffW?) ∧ (@toSub = @toSubW) ∧
    (@bezAt = @bezAtW) ∧ (@cubicFD = @cubicFDW) :=
  ⟨Fixed.clamp_eq_clampW, Fixed.ofDecimal_eq_ofDecimalW, Fixed.mul_eq_mulW, Fixed.div_eq_divW,
    Matrix.apply_eq_applyW, Matrix.mul_eq_mulW, ofAff?_eq_ofAffW?,
    toSub_eq_toSubW, bezAt_eq_bezAtW, cubicFD_eq_cubicFDW⟩

/-- Inside the guard, `Fixed.mul` is the 64-bit kernel: its raw value is the 64-bit
`rd2W` result, which is the exact `roundDiv` of the product (no saturation needed). -/
theorem mul_fast (x y : Fixed) (hx : fits31 x.raw = true) (hy : fits31 y.raw = true) :
    (Fixed.mul x y).raw = roundDiv (x.raw * y.raw) fixedScale ∧
      Fixed.mul x y = Fixed.ofW (rd2W x.raw.toInt64 y.raw.toInt64 0 0 0) := by
  have h0 : fits31 0 = true := by decide
  have e := Fixed.ofW_rd2W0 x.raw y.raw 0 0 hx hy h0 h0
  rw [Int.mul_zero, Int.add_zero] at e
  refine ⟨?_, e.symm⟩
  have m := mul_bound31 (fits31_iff.mp hx) (fits31_iff.mp hy)
  show (Fixed.clamp (roundDiv (x.raw * y.raw) fixedScale)).raw = _
  apply Fixed.clamp_raw_of_le <;> unfold roundDiv fixedScale fixedMaxRaw <;> omega

/-- Inside the guard, `Matrix.apply` is the 64-bit kernel on both coordinates. -/
theorem apply_fast (m : Matrix) (p : Point)
    (h : (fits31 p.x.raw && fits31 p.y.raw && fits31 m.a.raw && fits31 m.b.raw &&
      fits31 m.c.raw && fits31 m.d.raw && fits31 m.e.raw && fits31 m.f.raw) = true) :
    Matrix.apply m p =
      ⟨Fixed.ofW (rd2W p.x.raw.toInt64 m.a.raw.toInt64 p.y.raw.toInt64 m.c.raw.toInt64
          m.e.raw.toInt64),
        Fixed.ofW (rd2W p.x.raw.toInt64 m.b.raw.toInt64 p.y.raw.toInt64 m.d.raw.toInt64
          m.f.raw.toInt64)⟩ := by
  rw [Matrix.apply_eq_applyW]; unfold Matrix.applyW; simp only [h, ↓reduceIte]

/-- Inside the guard, `toSub` is the 64-bit rounded division. -/
theorem toSub_fast (q : Rat) (h : (fits31 q.num && decide (q.den ≤ 2147483647)) = true) :
    toSub q = (roundDivW (q.num.toInt64 * 256) (q.den : Int).toInt64).toInt := by
  rw [toSub_eq_toSubW]; unfold toSubW; simp only [h, ↓reduceIte]

/-- Inside the guard, every subdivision vertex is the 64-bit kernel's. -/
theorem bezAt_fast (n k : Nat) (p0 p1 p2 p3 : FPt) (h : bezOk n p0 p1 p2 p3 = true)
    (hk : k ≤ n) :
    bezAt n k p0 p1 p2 p3 =
      ⟨bezCoordW (n : Int).toInt64 (k : Int).toInt64 ((n : Int) * n * n).toInt64
          p0.x p1.x p2.x p3.x,
        bezCoordW (n : Int).toInt64 (k : Int).toInt64 ((n : Int) * n * n).toInt64
          p0.y p1.y p2.y p3.y⟩ := by
  rw [bezAt_eq_bezAtW]; unfold bezAtW
  simp only [h, Bool.true_and, decide_eq_true_eq, hk, ↓reduceIte]

/-- The guard of `Matrix.apply` holds for every point and matrix with coordinates and
entries of absolute value below 2147 (all of a US Letter or A4 page at any CTM scale
up to 2147): the fast path covers ordinary content. -/
theorem apply_guard_of_small (m : Matrix) (p : Point)
    (h : ∀ v ∈ [p.x.raw, p.y.raw, m.a.raw, m.b.raw, m.c.raw, m.d.raw, m.e.raw, m.f.raw],
      v.natAbs ≤ 2147000000) :
    (fits31 p.x.raw && fits31 p.y.raw && fits31 m.a.raw && fits31 m.b.raw &&
      fits31 m.c.raw && fits31 m.d.raw && fits31 m.e.raw && fits31 m.f.raw) = true := by
  have f : ∀ v : Int, v.natAbs ≤ 2147000000 → fits31 v = true := fun v hv =>
    fits31_iff.mpr (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [f _ h1, f _ h2, f _ h3, f _ h4, f _ h5, f _ h6, f _ h7, f _ h8, Bool.and_self]

/-! ## Task 13.20 -/

open SafePdf.Core.Raster.Geom in
/-- **The transform fast paths equal the exact definitions**: `Aff.mul` is compiled as
`Aff.mulW`, whose entries use `qmulW`/`qaddW`, which are `Rat.mul`/`Rat.add`. -/
theorem aff_compiled_eq_exact :
    (@Aff.mul = @Aff.mulW) ∧ (∀ a b : Rat, qmulW a b = a * b) ∧
      (∀ a b : Rat, qaddW a b = a + b) :=
  ⟨Aff.mul_eq_mulW, qmulW_eq, qaddW_eq⟩

open SafePdf.Core.Raster.Geom in
/-- Inside the guard, a product of rationals is the 64-bit kernel: the numerator product in
`Int64` (exact, below `2⁶²`), normalised by the 64-bit gcd (`sratQ`). -/
theorem qmulW_fast (a b : Rat) (h : (small31 a && small31 b) = true) :
    a * b = sratQ (decide (a.num.toInt64 * b.num.toInt64 < 0))
      (absQ64 (a.num.toInt64 * b.num.toInt64)) (a.den.toUInt64 * b.den.toUInt64) := by
  rw [← qmulW_eq]; unfold qmulW; simp only [h, ↓reduceIte]

open SafePdf.Core.Raster.Geom in
/-- Inside the guard, a sum of rationals is the 64-bit kernel (cross products below `2⁶²`,
their sum below `2⁶³`). -/
theorem qaddW_fast (a b : Rat) (h : (small31 a && small31 b) = true) :
    a + b = sratQ (decide (a.num.toInt64 * (b.den : Int).toInt64 +
        b.num.toInt64 * (a.den : Int).toInt64 < 0))
      (absQ64 (a.num.toInt64 * (b.den : Int).toInt64 + b.num.toInt64 * (a.den : Int).toInt64))
      (a.den.toUInt64 * b.den.toUInt64) := by
  rw [← qaddW_eq]; unfold qaddW; simp only [h, ↓reduceIte]

open SafePdf.Core.Raster.Stroke in
/-- The stroker's rounded division by a product (task 13.20) is `roundDivI` of the exact
`Nat` values within its guard. -/
theorem rdiv36f_exact (neg : Bool) (A S f : UInt64) (h : rfitf A S f = true) :
    (rdiv36f neg A S f).toInt = roundDivI (sgnI neg (A.toNat * 2 ^ 36)) ((S.toNat * f.toNat : Nat) : Int) :=
  rdiv36f_eq neg A S f h

end SafePdf.Spec.FixedFast
