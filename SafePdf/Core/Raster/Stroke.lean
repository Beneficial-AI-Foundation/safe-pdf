import SafePdf.Core.Raster.Fill
import SafePdf.Core.Content.DisplayList

/-!
# Stroking: path → outline polygons (task 7.2b)

Plan.md §6 Phase 7 ("stroking (width, caps, joins, miter limit, dashes)"; "Proven:
totality, resource bounds (S3)"), §4 **S3**. ISO 32000-2 §8.4.3 (line width §8.4.3.2, cap
§8.4.3.3, join §8.4.3.4, miter limit §8.4.3.5, dash pattern §8.4.3.6), §8.5.3.2 (stroking,
degenerate subpaths).

## Pipeline

The stroke is built as a set of convex polygons in **device subpixel units** (`Fill.FPt`)
that are handed, all together, to 7.2a's scanline filler with the **nonzero** rule.

1. **Centre line.** The page-space path goes through 7.2a's `ofContentPath view` and is
   flattened into subpaths of points (`subpaths`), with 7.2a's chord count `segCount` and
   exact subdivision points `bezAt` (so the centre line is within `tol + ½` subpixel units of
   the curve, `Fill.flatten_err_tol`). Flattening in device space with the device tolerance is
   equivalent to flattening in user space with the tolerance scaled by the CTM's norm, and
   needs no inverse mapping of points. Interior chord vertices of a curve are marked
   `smooth`; they get a miter join with a small fixed limit (`smoothMiterLimit`) instead of the
   path's join style.
2. **The pen.** Stroke geometry is defined in user space: a circular pen of diameter `w`
   under the CTM is an ellipse in device space. Let `L` be the linear part of
   `CTM × view × 256` (user space → device subpixel units). For a device chord `D` the user
   direction is `U = L⁻¹·D`; with `ℓ ≈ |U|` (`sqrtQ`) the device offsets are
   `A = (w/2)/ℓ · D` (along the chord, user length `w/2`) and
   `B = (w/2)/ℓ · L·J·U` (the user-space left normal of length `w/2`, `J` = rotation by 90°).
   Every pen point is `c + α·A + β·B` with `α² + β² = 1`; offsets, caps and joins only use
   `A` and `B`. A non-uniform CTM therefore gives the correct elliptic pen (tested with x
   scaled by 3).
   - **Zero width** (§8.4.3.2, "thinnest line"), and a **degenerate CTM** (`det = 0`), use
     a *hairline* pen: a device-space circle of diameter 1 pixel (`L` replaced by the
     identity on subpixel units, radius 128). With a degenerate CTM user space has no
     lengths, so dashes are ignored (solid hairline); with zero width and an invertible CTM
     dashes still use user-space lengths.
3. **Dashes** (§8.4.3.6) are walked along the polyline in user-space lengths. An array with
   an odd number of elements is doubled (`[3] ≡ [3 3]`) so element parity is on/off; the phase
   is reduced modulo the period (`Rat.floor`, no loop) and restarts at every subpath. A
   negative element or a zero period (all zeros) means **solid**. A zero-length dash is a dot
   (round cap → pen disc, square cap → square oriented along the path, butt → nothing). Each
   dash gets caps at both ends and joins at the vertices it passes.
   **Bound**: the number of dash steps of a path is estimated before walking
   (`dashEstimate`, exact over ℚ); a path whose estimate exceeds `Config.maxDashSteps`
   (`Limits.maxDashSteps`, 100 000) is stroked **solid** instead (MuPDF also ignores dash patterns that are too
   fine). The walk itself runs on fuel `#segments + estimate + 2`.
4. **Pieces.** Each (piece of a) segment is the parallelogram `p ± B … q ± B`; a square cap
   adds `[c − A ± B]`; a round cap and a round join add the full pen polygon at the point (the
   half inside the segment overlaps it); a bevel join adds the triangle `v, v + σB₁, v + σB₂`
   on the outer side `σ`; a miter join adds `v, v + σB₁, tip, v + σB₂` with
   `tip = v + σ(B₁ + B₂)/(1 + cos θ)` when `(1 + cos θ)·ML² ≥ 2` (⇔ `1/sin(φ/2) ≤ ML`, φ the
   angle between the segments, θ = π − φ), else the bevel. The outer side is computed in pen
   space: the turn is left iff `cross(D₁, D₂)·det L > 0`, and the outer side is then the
   right one (`σ = −1`). Closed subpaths get a join at the start vertex and no caps; open
   ones get caps. A degenerate subpath (all points equal) is painted only with round caps, as
   a disc (§8.5.3.2).
5. **Integer frame** (task 7.2i). Per chord, the exact offsets `A`, `B` and the pen-space
   unit tangent `u/ℓ` are rounded once to the frame grid (`gridQ`: multiples of `2⁻¹⁶`,
   `gridQ_err`); so are the pen circle points and the dash centres. Everything after that is
   integer arithmetic: a point `c + α·A + β·B` is one rounded division by `2³²`
   (`off`), the miter test is `⌈2·2³²/ML²⌉ ≤ 2³² + t₁·t₂` (`dminOf`, `miterOK`), the tip uses
   `round(2⁴⁸/(2³² + t₁·t₂))` (`tipPt`), polygon orientation is a shoelace sign (`areaNeg`).
   These run in `Int64` when the frame is small (`SegG.small`: offsets ≤ 2⁴⁴ grid units, i.e.
   pen radii up to 2²⁰ px; chords ≤ 2³⁰ units) and otherwise in exact `Int`, with the same
   result. The chord geometry itself (`mkSeg`) evaluates the exact rationals on
   common-denominator integer forms (`IMat`), normalising only `|u|²` for `sqrtQ`; since
   task 7.9c it runs in `UInt64`/`Int64` (`mkSegW`: `gcd64`, the 128-bit radicand
   `mul128`, the digit-by-digit root `isqrtW`, the rounded divisions `rdiv36`) whenever
   range guards hold, and falls back to the exact `Int`/`Rat` evaluation `mkSegExact`
   otherwise. 64-bit arithmetic wraps modulo `2⁶⁴`; the guards are exactly the hypotheses of
   the kernel theorems (`mulW_toNat`, `mul128_eq`, `isqrtW_eq`, `gcd64_eq`, `rdiv36_eq`,
   `lin64_toInt`, `abs64_toNat`, `IMatW.of_ok`, `ratW_eq`), under which no operation wraps
   and every kernel returns the exact value, so both paths give the same segment.
   **Specification:** section 10 writes the same pipeline in plain `Rat` arithmetic
   (`strokeEdgesSpec`, `strokeDPathSpec`, `mkSegSpec`); the suite `raster-stroke-spec` checks
   edge-for-edge equality on 8000 pseudo-random cases. Rounding to the grid moves a point by
   at most `2⁻¹⁷` subpixel units per rounded term before the final rounding to `1/256` px.
6. **Fill.** The pen polygon is the ellipse sampled at the exactly-on-circle rational points
   `((m² − j²)/(m² + j²), 2jm/(m² + j²))`, `j < m`, of each quarter (`circleTable`; the fast
   stroker uses its grid rounding computed in integers, `circleTableI`), with `m`
   the least value in `[1, Config.arcCap]` (`Limits.arcSegCap`) such that the chord sagitta bound
   `r·‖L‖_F / (2m²)` is at most `tol`. All pieces are **convex** and every polygon is emitted
   with the **same orientation** (`emit` reverses polygons of negative shoelace area). With
   one orientation, each piece has winding number `+1` (or each `−1`) inside and `0` outside,
   so the winding number of the union is the (non-zero) count of pieces covering a point:
   nonzero filling paints exactly the union, and overlaps (joins over segments, caps over
   pieces, a path crossing itself) are painted once. With *mixed* orientations two
   overlapping pieces could cancel to winding 0 and leave a hole — that is why `emit`
   normalises.

## What is proven

* **Square root** (`sqrtQ_spec`): for `q ≥ 0`, `s = sqrtQ q` satisfies `0 ≤ s`, `s² ≤ q` and
  `q < (s + 1/D)²` with `D = q.den · 2²⁰`; and (`sqrtQ_rel`) for `q > 0`, `1/D ≤ s / 2²⁰`, so
  `s ≤ √q < s·(1 + 2⁻²⁰)`: every length and unit normal is accurate to a relative
  `2⁻²⁰ ≈ 10⁻⁶`, i.e. offsets are within `w/2 · 10⁻⁶` (pen units) of exact before the final
  rounding to `1/256` px (± ½ unit per coordinate); rounding to the frame grid adds at most
  `2⁻¹⁷` subpixel units per offset coordinate (`gridQ_err`).
* **S3 work bound** (`strokeDPath_size_le`): the stroke of a device path has at most
  `3·pen.polyCap·(P + cfg.maxDashSteps + S)` edges, where `P` is the number of flattened
  points and `S` the number of subpaths; `subpaths_bound` gives `P ≤ max 2 cfg.segCap · n`
  and `S ≤ n + 1` for a path of `n` segments (`strokeEdges_size_le` combines them, with
  `pen.polyCap = cfg.polyCap`, `Geo.make_polyCap`). Every emitted polygon has at most
  `polyCap = 4·arcCap` vertices (a runtime guard in `emit`, never hit by construction: the
  largest polygon is the pen with `4·m ≤ 4·arcCap` points). Combined
  with `Fill.fillEdgesCounted_steps_le` this bounds the whole stroke rasterization.
* **64-bit chord kernels** (task 7.9c): `isqrtW_eq` (`⌊√(Y·2⁴⁰)⌋` for `Y < 2⁸²`),
  `mul128_eq`, `gcd64_eq`, `rdiv36_eq` (`roundDivI (±A·2³⁶) B` under `rfit`),
  `mulW_toNat`, `lin64_toInt`, `abs64_toNat`, `IMatW.of_ok`, `ratW_eq`; task 13.20:
  `rdiv36f_eq` (`roundDivI (±A·2³⁶) (S·f)` under `rfitf`, without forming `S·f`; with
  `rdivFin2_eq`, `shLoop2_eq`). The composition in
  `mkSegW` (that its formulas are `mkSegExact`'s) is tested, not proven: `raster-stroke-spec`
  compares `mkSeg`, `mkSegExact` and `mkSegSpec` on 16000 chords.
* **Totality** by construction (folds, structural recursion, fuel with proven bounds).
* **Built within an allowance** (task 13.54, section 9b): `strokeDPathC` builds the same
  outline while charging every edge to a room and stops once the charge exceeds it;
  `strokeDPathC_eq` (not stopped: exactly `strokeDPath`'s edges), `strokeDPathC_held_le` /
  `strokeDPathC_held_le'` (the edges held are at most `room / S + 3·polyCap`), with
  `strokeDPathR`/`strokeEdgesR` (`none` when stopped; `strokeDPathR_some`, `strokeEdgesR_some`).
* **Streamed point by point** (task 13.56, section 9b): a solid path is stroked chord by chord
  as it is walked, holding only the first and last chord and point of the current subpath
  (`streamS`, `SolidS`); `streamS_eq` and `strokeDPathS_eq` (the same checked outline as
  `strokeDPathC`), and the `@[csimp]` lemma `strokeDPathC_eq_strokeDPathS` makes the compiler run
  it, so a single subpath of a million segments no longer holds its points and chords.
* **Dashed paths streamed too** (task 13.58, section 9b): a first pass sums the subpaths' dash
  estimates without storing chords (`lenScan`, `lenScan_eq`), each subpath's walk gets its fuel
  from a scan of its own points (`look`, `LenS`), and the dash walk runs chord by chord as the
  path is walked (`streamD`, `DashS`, `dashOne`); `streamD_eq` and `strokeDPathS_eq` (the same
  checked outline as `strokeDPathC`, through `dashLoopC_some`, `dashLoopC_walk`, `walkL_chords`,
  `DashS.finish_ofPts`).

## Tested (`#guard`s below, suites `Tests/RasterStroke.lean`, `Tests/RasterStrokeSpec.lean`)

Width-2 butt line = exact rectangle; square − butt cap area = `w²`; miter vs bevel at a right
angle (exact areas); miter-limit fallback at a sharp angle; round join/cap areas; dash
coverage ratio; non-uniform CTM; zero-width line visible; dots for zero-length dashes; the
fast stroker equals the reference on a few of these.

## Caps

From `SafePdf.Limits` through `Fill.Config` (task 7.2d): `maxDashSteps` (100 000 dash steps
per path; above it the path is stroked solid), `arcSegCap` (64 chords per quarter of the pen
ellipse), `curveSegCap` and `coordLimit` (as for filling). Local constants:
`smoothMiterLimit` (4), `sqrtBits` (20), `frameBits` (16). None raises an error: they only
coarsen absurd inputs (see the `Limits` docstrings).
-/

namespace SafePdf.Core.Raster.Stroke

open SafePdf.Core
open SafePdf.Core.Raster.Geom
open SafePdf.Core.Raster.Fill
open SafePdf.Core.Content (LineCap LineJoin LineStyle DashPattern)

/-! ## 1. Square roots over ℚ -/

/-- Bits of relative precision of `sqrtQ`. -/
def sqrtBits : Nat := 20

/-- The denominator `q.den · 2^sqrtBits` of `sqrtQ q`. -/
def sqrtDen (q : Rat) : Nat := q.den * 2 ^ sqrtBits

/-- `4^sqrtBits` (`2⁴⁰`). Kept out of line so that the constant is built once at start-up: a
literal of `2³²` or more in a function body is parsed from its decimal string through GMP
on every call (`scripts/check-codegen.sh`, task 13.18). -/
@[noinline] def sqrtScale : Nat := 4 ^ sqrtBits

/-- Lower approximation of `√q` (`0` for `q ≤ 0`): `⌊√(num · den · 4^K)⌋ / (den · 2^K)`. -/
def sqrtQ (q : Rat) : Rat :=
  ((q.num.toNat * q.den * sqrtScale).sqrt : Rat) / (sqrtDen q : Rat)

/-- `sqrtQ` with the scale `4^sqrtBits` written out (`sqrtScale` is `4 ^ sqrtBits`). -/
theorem sqrtQ_eq (q : Rat) :
    sqrtQ q = ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) / (sqrtDen q : Rat) := rfl

/-- A non-negative rational is its numerator (as a `Nat`) over its denominator. -/
private theorem rat_eq_div (q : Rat) (hq : 0 ≤ q) : q = (q.num.toNat : Rat) / (q.den : Rat) := by
  have h1 : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have h2 : ((q.num.toNat : Nat) : Rat) = ((q.num : Int) : Rat) := by
    rw [← h1]; rfl
  have h3 := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div] at h3
  rw [h2]; exact h3.symm

/-- For `D > 0`: `(r/D)² ≤ N/D²` iff `r² ≤ N` — the cast step of `sqrtQ_spec`. -/
private theorem sq_div_le {r N D : Nat} (hD : 0 < D) (h : r * r ≤ N) :
    (r : Rat) / D * ((r : Rat) / D) ≤ (N : Rat) / ((D : Rat) * D) := by
  have hD' : (0 : Rat) < D := Rat.natCast_lt_natCast.mpr hD
  have hDD : (0 : Rat) < (D : Rat) * D := Rat.mul_pos hD' hD'
  have hc : ((r * r : Nat) : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr h
  have e : (r : Rat) / D * ((r : Rat) / D) = ((r * r : Nat) : Rat) / ((D : Rat) * D) := by
    rw [Rat.natCast_mul]; have : (D : Rat) ≠ 0 := Rat.ne_of_gt hD'; grind
  rw [e]
  exact Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr hDD))

/-- For `D > 0`: `N < (r+1)²` gives `N/D² < ((r+1)/D)²`. -/
private theorem lt_sq_div {r N D : Nat} (hD : 0 < D) (h : N < (r + 1) * (r + 1)) :
    (N : Rat) / ((D : Rat) * D) < ((r : Rat) / D + 1 / D) * ((r : Rat) / D + 1 / D) := by
  have hD' : (0 : Rat) < D := Rat.natCast_lt_natCast.mpr hD
  have hDD : (0 : Rat) < (D : Rat) * D := Rat.mul_pos hD' hD'
  have hc : (N : Rat) < (((r + 1) * (r + 1) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h
  have e : ((r : Rat) / D + 1 / D) * ((r : Rat) / D + 1 / D) =
      (((r + 1) * (r + 1) : Nat) : Rat) / ((D : Rat) * D) := by
    rw [Rat.natCast_mul, Rat.natCast_add]; have : (D : Rat) ≠ 0 := Rat.ne_of_gt hD'
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  rw [e]
  exact Rat.mul_lt_mul_of_pos_right hc (Rat.inv_pos.mpr hDD)

/-- `num · den · 4^K / (den · 2^K)² = num / den`. -/
private theorem sqrt_scale (n d : Nat) (hd : 0 < d) :
    ((n * d * 4 ^ sqrtBits : Nat) : Rat) / (((d * 2 ^ sqrtBits : Nat) : Rat) *
      ((d * 2 ^ sqrtBits : Nat) : Rat)) = (n : Rat) / (d : Rat) := by
  have h4 : (4 : Nat) ^ sqrtBits = 2 ^ sqrtBits * 2 ^ sqrtBits := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  rw [h4]
  have hd' : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr hd)
  have hp : ((2 ^ sqrtBits : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos _))
  simp only [Rat.natCast_mul]
  grind

/-- **Square-root bound.** For `q ≥ 0`, `s = sqrtQ q` satisfies `0 ≤ s`, `s² ≤ q < (s + 1/D)²`
with `D = sqrtDen q = q.den · 2^20`. -/
theorem sqrtQ_spec (q : Rat) (hq : 0 ≤ q) :
    0 ≤ sqrtQ q ∧ sqrtQ q * sqrtQ q ≤ q ∧
      q < (sqrtQ q + 1 / (sqrtDen q : Rat)) * (sqrtQ q + 1 / (sqrtDen q : Rat)) := by
  have hD : 0 < sqrtDen q := Nat.mul_pos q.den_pos (Nat.two_pow_pos _)
  have hD' : (0 : Rat) < (sqrtDen q : Rat) := Rat.natCast_lt_natCast.mpr hD
  have e := sqrt_scale q.num.toNat q.den q.den_pos
  rw [← rat_eq_div q hq] at e
  have hs1 := Nat.sqrt_le (q.num.toNat * q.den * 4 ^ sqrtBits)
  have hs2 := Nat.lt_succ_sqrt (q.num.toNat * q.den * 4 ^ sqrtBits)
  refine ⟨?_, ?_, ?_⟩
  · simp only [sqrtQ_eq]
    exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr hD'))
  · have h := sq_div_le hD hs1
    have e' : ((q.num.toNat * q.den * 4 ^ sqrtBits : Nat) : Rat) /
        ((sqrtDen q : Rat) * (sqrtDen q : Rat)) = q := e
    rw [e'] at h; exact h
  · have h := lt_sq_div (r := (q.num.toNat * q.den * 4 ^ sqrtBits).sqrt) hD hs2
    have e' : ((q.num.toNat * q.den * 4 ^ sqrtBits : Nat) : Rat) /
        ((sqrtDen q : Rat) * (sqrtDen q : Rat)) = q := e
    rw [e'] at h; exact h

/-- **Relative precision.** For `q > 0` the absolute error bound `1/D` of `sqrtQ_spec` is at
most `s / 2^20`: `s ≤ √q < s·(1 + 2⁻²⁰)`. -/
theorem sqrtQ_rel (q : Rat) (hq : 0 < q) :
    1 / (sqrtDen q : Rat) ≤ sqrtQ q / ((2 ^ sqrtBits : Nat) : Rat) := by
  have hn : 1 ≤ q.num.toNat := by
    have h0 : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
    have h1 : q.num ≠ 0 := fun h => Rat.ne_of_gt hq (Rat.num_eq_zero.mp h)
    omega
  -- `N ≥ 4^K`, so `⌊√N⌋ ≥ 2^K`.
  have hN : 4 ^ sqrtBits ≤ q.num.toNat * q.den * 4 ^ sqrtBits :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hn q.den_pos)
  have hr : 2 ^ sqrtBits ≤ (q.num.toNat * q.den * 4 ^ sqrtBits).sqrt := by
    have h2 := Nat.lt_succ_sqrt (q.num.toNat * q.den * 4 ^ sqrtBits)
    generalize q.num.toNat * q.den * 4 ^ sqrtBits = N at hN h2
    generalize N.sqrt = r at h2
    have h4 : (4 : Nat) ^ sqrtBits = 2 ^ sqrtBits * 2 ^ sqrtBits := by
      rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
    rw [h4] at hN
    generalize 2 ^ sqrtBits = t at hN ⊢
    refine Nat.le_of_not_lt fun hlt => ?_
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans this hN))
  have hD : 0 < sqrtDen q := Nat.mul_pos q.den_pos (Nat.two_pow_pos _)
  have hD' : (0 : Rat) < (sqrtDen q : Rat) := Rat.natCast_lt_natCast.mpr hD
  have hP' : (0 : Rat) < ((2 ^ sqrtBits : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos _)
  have hr' : ((2 ^ sqrtBits : Nat) : Rat) ≤ ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) :=
    Rat.natCast_le_natCast.mpr hr
  simp only [sqrtQ_eq]
  generalize ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) = R at hr'
  generalize ((2 ^ sqrtBits : Nat) : Rat) = P at hP' hr'
  generalize (sqrtDen q : Rat) = D at hD'
  have : 1 / D * P ≤ R / D := by
    have := Rat.mul_le_mul_of_nonneg_right hr' (Rat.le_of_lt (Rat.inv_pos.mpr hD'))
    simp only [Rat.div_def] at this ⊢; grind
  have hPinv : 0 < P⁻¹ := Rat.inv_pos.mpr hP'
  have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hPinv)
  have hP0 : P ≠ 0 := Rat.ne_of_gt hP'
  simp only [Rat.div_def] at this ⊢; grind

/-! ## 2. Vectors and the frame grid -/

/-- Componentwise sum. -/
def padd (u v : Pt) : Pt := ⟨u.x + v.x, u.y + v.y⟩

/-- Scalar multiple. -/
def psc (k : Rat) (v : Pt) : Pt := ⟨k * v.x, k * v.y⟩

/-- The linear part of `m` applied to the vector `v` (row-vector convention, no translation). -/
def lin (m : Aff) (v : Pt) : Pt := ⟨m.a * v.x + m.c * v.y, m.b * v.x + m.d * v.y⟩

/-- Squared Euclidean length. -/
def norm2 (v : Pt) : Rat := v.x * v.x + v.y * v.y

/-- Rotation by +90°: the left normal direction. -/
def perp (v : Pt) : Pt := ⟨-v.y, v.x⟩

/-- A device point as an exact point (subpixel units). -/
def toPt (p : FPt) : Pt := ⟨p.x, p.y⟩

/-- Round to the nearest subpixel unit (halves up), clamped to `±lim` like 7.2a's points. -/
def rnd (lim : Int) (q : Rat) : Int := clampCoord (roundDivI q.num (q.den : Int)) lim

/-- An exact point rounded to a device point, clamped to `±lim`. -/
def fpt (lim : Int) (v : Pt) : FPt := ⟨rnd lim v.x, rnd lim v.y⟩

/-- Fractional bits of the stroke frame grid (task 7.2i): pen offsets, unit tangents, pen
circle points and dash centres are rounded to multiples of `2⁻¹⁶` (subpixel units, or unit
lengths) before they are combined. -/
def frameBits : Nat := 16

/-- `2^frameBits`. -/
def fone : Int := 65536

/-- `round(q · 2¹⁶)`, halves up (the grid coordinate of `q`). -/
def gridQ (q : Rat) : Int := roundDivI (q.num * fone) (q.den : Int)

/-- **Grid rounding error.** `gridQ q` is within `½` of `q · 2¹⁶`:
`−den < 2·(gridQ q · den − num · 2¹⁶) ≤ den`. -/
theorem gridQ_err (q : Rat) :
    -(q.den : Int) < 2 * (gridQ q * q.den - q.num * fone) ∧
      2 * (gridQ q * q.den - q.num * fone) ≤ q.den :=
  roundDivI_err _ _ (by have := q.den_pos; omega)

/-- `q` rounded to the frame grid, as a rational. -/
def gq (q : Rat) : Rat := (gridQ q : Rat) / (fone : Rat)

/-- A point rounded to the frame grid. -/
def gp (v : Pt) : Pt := ⟨gq v.x, gq v.y⟩

/-- `⌊(n + 2³¹) / 2³²⌋`: `n / 2³²` rounded to nearest, halves up (arithmetic shift). -/
@[inline] def rnd32 (n : Int64) : Int64 := (n + 2147483648) >>> 32

/-- `|v| ≤ b` for a 64-bit integer. -/
@[inline] def absLe64 (v b : Int64) : Bool := -b ≤ v && v ≤ b

/-! ## 3. The pen -/

/-- Miter limit used at the interior vertices of a flattened curve (where the true outline
is smooth); larger turns there (cusps) get a bevel. -/
def smoothMiterLimit : Rat := 4

/-- Search the least `m ∈ [m₀, m₀ + fuel]` with `r2 ≤ 4·tol²·m⁴`. -/
def arcCountGo (r2 : Rat) (tol : Nat) : Nat → Nat → Nat
  | m, 0 => m
  | m, fuel + 1 =>
    if r2 ≤ 4 * (tol : Rat) * tol * ((m : Rat) * m * m * m) then m
    else arcCountGo r2 tol (m + 1) fuel

/-- `arcCountGo` in integers (task 7.9: the `Rat` products normalised a fraction per step, per
stroke): `r2 ≤ k` for an integer `k` is `r2.num ≤ k · r2.den`. -/
def arcCountGoI (n : Int) (d : Nat) (tol : Nat) : Nat → Nat → Nat
  | m, 0 => m
  | m, fuel + 1 =>
    if n ≤ ((4 * tol * tol * (m * m * m * m) * d : Nat) : Int) then m
    else arcCountGoI n d tol (m + 1) fuel

/-- The integer test is the `Rat` test. -/
theorem arcCountGoI_eq (r2 : Rat) (tol : Nat) :
    ∀ m fuel, arcCountGoI r2.num r2.den tol m fuel = arcCountGo r2 tol m fuel := by
  intro m fuel
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    simp only [arcCountGoI, arcCountGo, ih]
    have hk : (4 * (tol : Rat) * tol * ((m : Rat) * m * m * m)) =
        ((4 * tol * tol * (m * m * m * m) : Nat) : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    have hle : (r2 ≤ ((4 * tol * tol * (m * m * m * m) : Nat) : Rat)) ↔
        r2.num ≤ ((4 * tol * tol * (m * m * m * m) * r2.den : Nat) : Int) := by
      rw [Rat.le_iff]
      simp only [Rat.num_natCast, Rat.den_natCast, Int.natCast_mul]
      simp
    rw [hk]
    by_cases h : r2 ≤ ((4 * tol * tol * (m * m * m * m) : Nat) : Rat)
    · simp only [h, hle.mp h, ↓reduceIte]
    · have h' : ¬ r2.num ≤ ((4 * tol * tol * (m * m * m * m) * r2.den : Nat) : Int) :=
        fun h' => h (hle.mpr h')
      simp only [h, h', ↓reduceIte]

/-- Chords per quarter for a pen whose device radius squared is at most `r2` (subpixel
units²): the least `m ≥ 1` with sagitta bound `√r2 / (2m²) ≤ tol`, capped at `cap`
(`Config.arcCap`). -/
def arcCount (cap : Nat) (r2 : Rat) (tol : Nat) : Nat :=
  min cap (arcCountGoI r2.num r2.den tol 1 (cap - 1))

/-- `arcCount` is the least-`m` search over `Rat` (`arcCountGo`). -/
theorem arcCount_eq (cap : Nat) (r2 : Rat) (tol : Nat) :
    arcCount cap r2 tol = min cap (arcCountGo r2 tol 1 (cap - 1)) := by
  rw [arcCount, arcCountGoI_eq]

/-- The `4·m` rational points on the unit circle used for the pen polygon, counter-clockwise
from `(1, 0)`: in each quarter, `((m² − j²)/(m² + j²), 2jm/(m² + j²))` for `j < m`
(rotated by the quarter), exactly on the circle; the angular step is at most `2/m`. -/
def circleTable (m : Nat) : Array Pt :=
  Array.ofFn (n := 4 * m) fun i =>
    let q := i.val / m
    let j : Rat := (i.val % m : Nat)
    let mm : Rat := m
    let den := mm * mm + j * j
    let c := (mm * mm - j * j) / den
    let s := 2 * j * mm / den
    match q with
    | 0 => ⟨c, s⟩
    | 1 => ⟨-s, c⟩
    | 2 => ⟨-c, -s⟩
    | _ => ⟨s, -c⟩

/-! ### 64-bit kernels for the chord geometry (task 7.9c)

`UInt64`/`Int64` arithmetic wraps modulo `2⁶⁴`. Each kernel below states the range under
which it computes the exact `Nat`/`Int` value (theorems `mulW_toNat`, `mul128_eq`,
`isqrtW_eq`, `gcd64_eq`, `rdiv36_eq`, `lin64_toInt`, `abs64_toNat`); the chord geometry `mkSeg` (section 4) checks those
ranges at run time and otherwise falls back to the exact `Int`/`Rat` path `mkSegExact`. -/

/-- `2⁶² − 1`: guarded 64-bit products stay at or below it. -/
def lim62 : UInt64 := 4611686018427387903

/-- `a · b ≤ 2⁶² − 1` (checked with one division; `b = 0` always passes). -/
@[inline] def mulOk (a b : UInt64) : Bool := b == 0 || a ≤ lim62 / b

/-- Under `mulOk` the 64-bit product is the `Nat` product (no wrap-around). -/
theorem mulW_toNat {a b : UInt64} (h : mulOk a b = true) :
    (a * b).toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat ≤ 4611686018427387903 := by
  simp only [mulOk, Bool.or_eq_true, beq_iff_eq] at h
  have hb : b = 0 ∨ a.toNat ≤ 4611686018427387903 / b.toNat := by
    rcases h with h | h
    · exact .inl h
    · right; have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
      simpa [lim62, UInt64.toNat_div] using this
  have hle : a.toNat * b.toNat ≤ 4611686018427387903 := by
    rcases hb with hb | hb
    · simp [hb]
    · by_cases h0 : b.toNat = 0
      · simp [h0]
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)).mp hb
  refine ⟨?_, hle⟩
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]

/-- The full 64 × 64 → 128-bit product `(hi, lo)`, from 32-bit halves (`mul128_eq`). -/
def mul128 (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a % 4294967296
  let a1 := a / 4294967296
  let b0 := b % 4294967296
  let b1 := b / 4294967296
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p00 / 4294967296 + p01 % 4294967296 + p10 % 4294967296
  (p11 + p01 / 4294967296 + p10 / 4294967296 + mid / 4294967296,
    mid * 4294967296 + p00 % 4294967296)

/-- One base-4 digit of the radicand `(hi·2⁶⁴ + lo) · 4²⁰` of `isqrtW`: digit `k` (`k = 0`
least significant). -/
@[inline] def sqDigit (hi lo : UInt64) (k : Nat) : UInt64 :=
  if k < 20 then 0
  else if k < 52 then (lo >>> (2 * (k - 20)).toUInt64) % 4
  else (hi >>> (2 * (k - 52)).toUInt64) % 4

/-- Digit-by-digit integer square root: `k` more base-4 digits of the radicand to bring down,
`root = ⌊√Z⌋` and `rem = Z − root²` for the digits `Z` consumed so far. -/
def isqLoop (hi lo : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, root, _ => root
  | k + 1, root, rem =>
    let r4 := rem * 4 + sqDigit hi lo k
    let t := root * 4 + 1
    if t ≤ r4 then isqLoop hi lo k (root * 2 + 1) (r4 - t) else isqLoop hi lo k (root * 2) r4

/-- `⌊√(Y · 2⁴⁰)⌋` for the 128-bit `Y = hi·2⁶⁴ + lo`, in 64-bit arithmetic, exact for
`hi < 2¹⁸` (`Y < 2⁸²`, `isqrtW_eq`): the root stays below `2⁶¹` and the remainder below
`2⁶²`, so no step wraps. -/
def isqrtW (hi lo : UInt64) : UInt64 := isqLoop hi lo (if hi = 0 then 52 else 61) 0 0

/-- Euclid's algorithm on `UInt64` with fuel (`0` when the fuel runs out; 96 steps suffice
for 64-bit inputs). -/
def gcd64 : Nat → UInt64 → UInt64 → UInt64
  | 0, _, _ => 0
  | f + 1, a, b => if b = 0 then a else gcd64 f b (a % b)

/-- The rounding step of `rdiv36`: `q + 1` when the remainder is at least half the divisor
(`neg`: more than half), negated for `neg`. -/
@[inline] def rdivFin (B : UInt64) (neg : Bool) (q r : UInt64) : Int64 :=
  if neg then -((q + (if B < 2 * r then 1 else 0)).toInt64)
  else (q + (if B ≤ 2 * r then 1 else 0)).toInt64

/-- Long division by `B` in chunks of `c` bits: `n` more chunks to shift in, partial quotient
`q`, remainder `r < B`; then `rdivFin`. Needs `B · 2^c ≤ 2⁶⁴`. -/
def shLoop (B c : UInt64) (neg : Bool) : Nat → UInt64 → UInt64 → Int64
  | 0, q, r => rdivFin B neg q r
  | n + 1, q, r =>
    let t := r <<< c
    shLoop B c neg n ((q <<< c) + t / B) (t % B)

/-- The range of `rdiv36`: `0 < B ≤ 2⁶²` and `A / B < 2²⁶` (so the quotient is below
`2⁶²`). -/
@[inline] def rfit (A B : UInt64) : Bool := B != 0 && B ≤ 4611686018427387904 && A / B < 67108864

/-- `roundDivI (±A · 2³⁶) B` in 64-bit arithmetic (`rdiv36_eq`, under `rfit A B`): the
quotient of `A` is shifted by 36 bits in chunks small enough that `remainder · 2^c` fits. -/
def rdiv36 (neg : Bool) (A B : UInt64) : Int64 :=
  let q := A / B
  let r := A % B
  if B ≤ 268435456 then shLoop B 36 neg 1 q r
  else if B ≤ 70368744177664 then shLoop B 18 neg 2 q r
  else if B ≤ 4503599627370496 then shLoop B 12 neg 3 q r
  else if B ≤ 36028797018963968 then shLoop B 9 neg 4 q r
  else if B ≤ 288230376151711744 then shLoop B 6 neg 6 q r
  else if B ≤ 1152921504606846976 then shLoop B 4 neg 9 q r
  else if B ≤ 2305843009213693952 then shLoop B 3 neg 12 q r
  else shLoop B 2 neg 18 q r

/-- `|x|` of a 64-bit integer as an unsigned value (exact unless `x = −2⁶³`). -/
@[inline] def abs64 (x : Int64) : UInt64 := if x < 0 then (-x).toUInt64 else x.toUInt64

/-! #### Kernel correctness -/
/-- `gcd64` computes `Nat.gcd` whenever it returns a non-zero value (fuel not exhausted). -/
theorem gcd64_eq : ∀ (f : Nat) (a b : UInt64), gcd64 f a b ≠ 0 →
    (gcd64 f a b).toNat = Nat.gcd a.toNat b.toNat
  | 0, _, _, h => absurd rfl h
  | f + 1, a, b, h => by
    simp only [gcd64] at h ⊢
    split
    · next hb => subst hb; simp
    · next hb =>
      simp only [hb, ↓reduceIte] at h
      rw [gcd64_eq f b (a % b) h, UInt64.toNat_mod, Nat.gcd_comm a.toNat b.toNat,
        Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- Invariant of the digit-by-digit square root: `s = ⌊√Z⌋` and `r = Z − s²`. -/
def SqInv (Z s r : Nat) : Prop := s * s ≤ Z ∧ Z < (s + 1) * (s + 1) ∧ r + s * s = Z

/-- One digit step of the square root keeps the invariant. -/
theorem sqInv_step (Z s r d : Nat) (h : SqInv Z s r) (hd : d < 4) :
    (4 * s + 1 ≤ 4 * r + d → SqInv (4 * Z + d) (2 * s + 1) (4 * r + d - (4 * s + 1))) ∧
    (¬ 4 * s + 1 ≤ 4 * r + d → SqInv (4 * Z + d) (2 * s) (4 * r + d)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by grind
  have e2 : (2 * s + 1 + 1) * (2 * s + 1 + 1) = 4 * (s * s) + 8 * s + 4 := by grind
  have e3 : (2 * s) * (2 * s) = 4 * (s * s) := by grind
  have e4 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by grind
  refine ⟨fun hc => ⟨?_, ?_, ?_⟩, fun hc => ⟨?_, ?_, ?_⟩⟩ <;> omega

/-- The invariant determines `Nat.sqrt`. -/
theorem sqInv_sqrt {Z s r : Nat} (h : SqInv Z s r) : s = Nat.sqrt Z := by
  obtain ⟨h1, h2, _⟩ := h
  have a1 := Nat.sqrt_le Z
  have a2 := Nat.lt_succ_sqrt Z
  rcases Nat.lt_trichotomy s (Nat.sqrt Z) with hl | he | hg
  · have : (s + 1) * (s + 1) ≤ Nat.sqrt Z * Nat.sqrt Z := Nat.mul_le_mul hl hl
    omega
  · exact he
  · have : (Nat.sqrt Z + 1) * (Nat.sqrt Z + 1) ≤ s * s := Nat.mul_le_mul hg hg
    simp only [Nat.succ_eq_add_one] at a2
    omega

/-- `mul128` is the exact product. -/
theorem mul128_eq (a b : UInt64) :
    (mul128 a b).1.toNat * 2 ^ 64 + (mul128 a b).2.toNat = a.toNat * b.toNat := by
  have ha := Nat.div_add_mod a.toNat 4294967296
  have hb := Nat.div_add_mod b.toNat 4294967296
  have ha0 := Nat.mod_lt a.toNat (show 0 < 4294967296 by decide)
  have hb0 := Nat.mod_lt b.toNat (show 0 < 4294967296 by decide)
  have ha1 : a.toNat / 4294967296 < 4294967296 := by
    have := a.toNat_lt; omega
  have hb1 : b.toNat / 4294967296 < 4294967296 := by
    have := b.toNat_lt; omega
  simp only [mul128]
  generalize hA0 : a.toNat % 4294967296 = A0 at *
  generalize hA1 : a.toNat / 4294967296 = A1 at *
  generalize hB0 : b.toNat % 4294967296 = B0 at *
  generalize hB1 : b.toNat / 4294967296 = B1 at *
  have m : ∀ x y : Nat, x < 4294967296 → y < 4294967296 → x * y ≤ 18446744065119617025 := by
    intro x y hx hy
    have := Nat.mul_le_mul (show x ≤ 4294967295 by omega) (show y ≤ 4294967295 by omega)
    omega
  have e00 := m A0 B0 ha0 hb0
  have e01 := m A0 B1 ha0 hb1
  have e10 := m A1 B0 ha1 hb0
  have e11 := m A1 B1 ha1 hb1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.reduceToNat, hA0, hA1, hB0, hB1]
  rw [Nat.mod_eq_of_lt (a := A0 * B0) (by omega), Nat.mod_eq_of_lt (a := A0 * B1) (by omega),
    Nat.mod_eq_of_lt (a := A1 * B0) (by omega), Nat.mod_eq_of_lt (a := A1 * B1) (by omega)]
  have q00 := Nat.div_add_mod (A0 * B0) 4294967296
  have q01 := Nat.div_add_mod (A0 * B1) 4294967296
  have q10 := Nat.div_add_mod (A1 * B0) 4294967296
  have r00 := Nat.mod_lt (A0 * B0) (show 0 < 4294967296 by decide)
  have r01 := Nat.mod_lt (A0 * B1) (show 0 < 4294967296 by decide)
  have r10 := Nat.mod_lt (A1 * B0) (show 0 < 4294967296 by decide)
  generalize A0 * B0 / 4294967296 = d00 at *
  generalize A0 * B1 / 4294967296 = d01 at *
  generalize A1 * B0 / 4294967296 = d10 at *
  generalize A0 * B0 % 4294967296 = m00 at *
  generalize A0 * B1 % 4294967296 = m01 at *
  generalize A1 * B0 % 4294967296 = m10 at *
  have hd00 : d00 < 4294967296 := by omega
  have hd01 : d01 < 4294967296 := by omega
  have hd10 : d10 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt (a := d00 + m01) (by omega), Nat.mod_eq_of_lt (a := d00 + m01 + m10) (by omega)]
  have qm := Nat.div_add_mod (d00 + m01 + m10) 4294967296
  have rm := Nat.mod_lt (d00 + m01 + m10) (show 0 < 4294967296 by decide)
  generalize hmid : d00 + m01 + m10 = mid at *
  have hmd : mid / 4294967296 ≤ 2 := by omega
  generalize mid / 4294967296 = mh at *
  generalize mid % 4294967296 = ml at *
  -- low word
  have hlo : (mid * 4294967296 % 18446744073709551616 + m00) % 18446744073709551616 =
      ml * 4294967296 + m00 := by
    rw [← qm]
    have : (4294967296 * mh + ml) * 4294967296 = mh * 18446744073709551616 + ml * 4294967296 := by
      grind
    rw [this]; omega
  rw [hlo]
  rw [Nat.mod_eq_of_lt (a := A1 * B1 + d01) (by omega),
    Nat.mod_eq_of_lt (a := A1 * B1 + d01 + d10) (by omega),
    Nat.mod_eq_of_lt (a := A1 * B1 + d01 + d10 + mh) (by omega)]
  rw [← ha, ← hb]
  grind

private theorem shr_toNat (x : UInt64) (j : Nat) (hj : j < 32) :
    ((x >>> (2 * j).toUInt64) % 4).toNat = x.toNat / 2 ^ (2 * j) % 4 := by
  have hs : (2 * j).toUInt64.toNat % 64 = 2 * j := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  rw [UInt64.toNat_mod, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
  rfl

/-- `sqDigit hi lo k` is base-4 digit `k` of `(hi·2⁶⁴ + lo) · 2⁴⁰` (for `k ≤ 60`). -/
theorem sqDigit_toNat (hi lo : UInt64) (k : Nat) (hk : k ≤ 60) :
    (sqDigit hi lo k).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * k) % 4 := by
  unfold sqDigit
  split
  · next h =>
    have : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * k) =
        (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ (38 - 2 * k) * 4 := by
      have e : 2 ^ 40 = 2 ^ (2 * k) * (2 ^ (38 - 2 * k) * 4) := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [e, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (2 * k)), Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_assoc]
    rw [this, Nat.mul_mod_left]
    rfl
  have hY : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * k) =
      (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (2 * (k - 20)) := by
    have : 2 ^ (2 * k) = 2 ^ 40 * 2 ^ (2 * (k - 20)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_comm _ (2 ^ 40), Nat.mul_div_mul_left _ _ (by decide)]
  rw [hY]
  split
  · next h' =>
    rw [shr_toNat lo (k - 20) (by omega)]
    have e : hi.toNat * 2 ^ 64 =
        2 ^ (2 * (k - 20)) * (4 * (hi.toNat * 2 ^ (62 - 2 * (k - 20)))) := by
      have : 2 ^ 64 = 2 ^ (2 * (k - 20)) * (4 * 2 ^ (62 - 2 * (k - 20))) := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [this]; grind
    rw [e, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod]
  · next h' =>
    rw [shr_toNat hi (k - 52) (by omega)]
    have : 2 ^ (2 * (k - 20)) = 2 ^ 64 * 2 ^ (2 * (k - 52)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lo.toNat_lt, Nat.add_zero]

/-- The digit loop computes `Nat.sqrt (Y · 2⁴⁰)`, `Y = hi·2⁶⁴ + lo < 2⁸²`, from a state
satisfying the invariant (no step wraps: root `< 2⁶¹`, remainder `≤ 2·root`). -/
theorem isqLoop_eq (hi lo : UInt64) (hy : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 < 2 ^ 122) :
    ∀ (k : Nat) (root rem : UInt64), k ≤ 61 →
    SqInv ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * k)) root.toNat rem.toNat →
    (isqLoop hi lo k root rem).toNat = Nat.sqrt ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40)
  | 0, root, rem, _, h => by simpa [isqLoop] using sqInv_sqrt h
  | k + 1, root, rem, hk, h => by
    have ih := isqLoop_eq hi lo hy k
    have hd := sqDigit_toNat hi lo k (by omega)
    generalize hYd : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 = Y at *
    have hZ : Y / 2 ^ (2 * (k + 1)) ≤ Y := Nat.div_le_self _ _
    obtain ⟨h1, h2, h3⟩ := h
    have hs : root.toNat < 2 ^ 61 := by
      false_or_by_contra
      have : 2 ^ 61 * 2 ^ 61 ≤ root.toNat * root.toNat := Nat.mul_le_mul (by omega) (by omega)
      rw [← Nat.pow_add] at this
      omega
    have e4 : (root.toNat + 1) * (root.toNat + 1) =
        root.toNat * root.toNat + 2 * root.toNat + 1 := by
      grind
    have hr : rem.toNat ≤ 2 * root.toNat := by omega
    have hd4 : (sqDigit hi lo k).toNat < 4 := by rw [hd]; exact Nat.mod_lt _ (by decide)
    have hsplit : Y / 2 ^ (2 * k) = 4 * (Y / 2 ^ (2 * (k + 1))) + (sqDigit hi lo k).toNat := by
      rw [hd, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ 4).symm
    have hr4 : (rem * 4 + sqDigit hi lo k).toNat = rem.toNat * 4 + (sqDigit hi lo k).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ht : (root * 4 + 1).toNat = 4 * root.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have st := sqInv_step _ _ _ _ ⟨h1, h2, h3⟩ hd4
    simp only [isqLoop]
    split
    · next hc =>
      have hc' : 4 * root.toNat + 1 ≤ 4 * rem.toNat + (sqDigit hi lo k).toNat := by
        have := UInt64.le_iff_toNat_le.mp hc; rw [hr4, ht] at this; omega
      apply ih _ _ (by omega)
      have hs1 : (root * 2 + 1).toNat = 2 * root.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_mul]
        simp only [UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hs2 : (rem * 4 + sqDigit hi lo k - (root * 4 + 1)).toNat =
          4 * rem.toNat + (sqDigit hi lo k).toNat - (4 * root.toNat + 1) := by
        rw [UInt64.toNat_sub_of_le _ _ hc, hr4, ht]; omega
      rw [hs1, hs2, hsplit]
      exact st.1 hc'
    · next hc =>
      have hc' : ¬ 4 * root.toNat + 1 ≤ 4 * rem.toNat + (sqDigit hi lo k).toNat := by
        intro h'; apply hc; apply UInt64.le_iff_toNat_le.mpr; rw [hr4, ht]; omega
      apply ih _ _ (by omega)
      have hs1 : (root * 2).toNat = 2 * root.toNat := by
        rw [UInt64.toNat_mul]
        simp only [UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hs1, hr4, hsplit, show rem.toNat * 4 = 4 * rem.toNat by omega]
      exact st.2 hc'

/-- **64-bit square root.** For `Y = hi·2⁶⁴ + lo` with `hi < 2¹⁸`,
`isqrtW hi lo = ⌊√(Y · 2⁴⁰)⌋`. -/
theorem isqrtW_eq (hi lo : UInt64) (hy : hi.toNat < 2 ^ 18) :
    (isqrtW hi lo).toNat = Nat.sqrt ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40) := by
  have hl := lo.toNat_lt
  have hY : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 < 2 ^ 122 := by
    have : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 82 := by omega
    have := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos 40)
    rwa [← Nat.pow_add] at this
  unfold isqrtW
  split
  · next h0 =>
    have h0' : hi.toNat = 0 := by simp [h0]
    apply isqLoop_eq hi lo hY 52 0 0 (by omega)
    have : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * 52) = 0 := by
      apply Nat.div_eq_of_lt
      have := Nat.mul_lt_mul_of_pos_right hl (Nat.two_pow_pos 40)
      rw [h0', Nat.zero_mul, Nat.zero_add, show 2 * 52 = 64 + 40 from rfl, Nat.pow_add]
      exact this
    rw [this]; simp [SqInv]
  · apply isqLoop_eq hi lo hY 61 0 0 (Nat.le_refl _)
    have : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 40 / 2 ^ (2 * 61) = 0 := Nat.div_eq_of_lt hY
    rw [this]; simp [SqInv]

private theorem ediv_of {a b q r : Int} (hb : 0 < b) (h : r + b * q = a) (h0 : 0 ≤ r) (h1 : r < b) :
    a / b = q := ((Int.ediv_emod_unique hb).mpr ⟨h, h0, h1⟩).1

/-- `roundDivI` of `±(Q·B + R)` with `0 ≤ R < B`: `Q` plus one when `2R ≥ B` (resp. minus one
more when `2R > B` for the negative value; halves round up). -/
theorem roundDivI_qr (Q R B : Nat) (hB : 0 < B) (hR : R < B) :
    roundDivI ((Q * B + R : Nat) : Int) B = ((Q + (if B ≤ 2 * R then 1 else 0) : Nat) : Int) ∧
    roundDivI (-((Q * B + R : Nat) : Int)) B = -((Q + (if B < 2 * R then 1 else 0) : Nat) : Int) := by
  unfold roundDivI
  have hB' : (0 : Int) < 2 * B := by omega
  constructor
  · split
    · next h => exact ediv_of (r := 2 * R - B) hB' (by push_cast; grind) (by omega) (by omega)
    · next h => exact ediv_of (r := 2 * R + B) hB' (by push_cast; grind) (by omega) (by omega)
  · split
    · next h => exact ediv_of (r := 3 * B - 2 * R) hB' (by push_cast; grind) (by omega) (by omega)
    · next h => exact ediv_of (r := B - 2 * R) hB' (by push_cast; grind) (by omega) (by omega)

private theorem toInt64_toInt (u : UInt64) (h : u.toNat < 2 ^ 63) : u.toInt64.toInt = u.toNat := by
  have : u.toInt64 = Int64.ofNat u.toNat := by
    conv => lhs; rw [← UInt64.ofNat_toNat (x := u)]
    rfl
  rw [this]; exact Int64.toInt_ofNat_of_lt h

private theorem neg_toInt64_toInt (u : UInt64) (h : u.toNat < 2 ^ 63) :
    (-u.toInt64).toInt = -(u.toNat : Int) := by
  have : u.toInt64 = Int64.ofNat u.toNat := by
    conv => lhs; rw [← UInt64.ofNat_toNat (x := u)]
    rfl
  rw [this]; exact Int64.toInt_neg_ofNat_of_le (by omega)

/-- The signed value `±x`. -/
def sgnI (neg : Bool) (x : Nat) : Int := if neg then -(x : Int) else x

/-- The final rounding step of `rdiv36` is `roundDivI` of `±(q·B + r)`. -/
theorem rdivFin_eq (B : UInt64) (neg : Bool) (q r : UInt64) (hB0 : 0 < B.toNat)
    (hB : B.toNat ≤ 2 ^ 62) (hr : r.toNat < B.toNat) (hq : q.toNat + 1 ≤ 2 ^ 62) :
    (rdivFin B neg q r).toInt = roundDivI (sgnI neg (q.toNat * B.toNat + r.toNat)) B.toNat := by
  have h2r : (2 * r).toNat = 2 * r.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hadd : ∀ (b : Bool), (q + (if b then 1 else 0)).toNat = q.toNat + (if b then 1 else 0) := by
    intro b; rw [UInt64.toNat_add]; split <;> simp only [UInt64.reduceToNat] <;> omega
  have hrd := roundDivI_qr q.toNat r.toNat B.toNat hB0 hr
  unfold rdivFin sgnI
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrd.1]
    have e := hadd (decide (B ≤ 2 * r))
    simp only [decide_eq_true_eq] at e
    rw [toInt64_toInt _ (by rw [e]; split <;> omega), e]
    simp only [UInt64.le_iff_toNat_le, h2r]
  · simp only [↓reduceIte]
    rw [hrd.2]
    have e := hadd (decide (B < 2 * r))
    simp only [decide_eq_true_eq] at e
    rw [neg_toInt64_toInt _ (by rw [e]; split <;> omega), e]
    simp only [UInt64.lt_iff_toNat_lt, h2r]

/-- The chunked long division: with `B·2^c ≤ 2⁶⁴`, `r < B` and `(q + 1)·2^(c·n) ≤ 2⁶²`, no
shift or sum wraps and the result is `roundDivI (±(q·2^(cn)·B + r·2^(cn))) B`. -/
theorem shLoop_eq (B c : UInt64) (neg : Bool) (hB0 : 0 < B.toNat) (hB : B.toNat ≤ 2 ^ 62)
    (hc : c.toNat < 64) (hBc : B.toNat * 2 ^ c.toNat ≤ 2 ^ 64) :
    ∀ (n : Nat) (q r : UInt64), r.toNat < B.toNat → (q.toNat + 1) * 2 ^ (c.toNat * n) ≤ 2 ^ 62 →
    (shLoop B c neg n q r).toInt = roundDivI (sgnI neg
      (q.toNat * 2 ^ (c.toNat * n) * B.toNat + r.toNat * 2 ^ (c.toNat * n))) B.toNat
  | 0, q, r, hr, hq => by
    simp only [shLoop, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hq ⊢
    exact rdivFin_eq B neg q r hB0 hB hr hq
  | n + 1, q, r, hr, hq => by
    have hP : 0 < 2 ^ c.toNat := Nat.two_pow_pos _
    have hPn : 1 ≤ 2 ^ (c.toNat * n) := Nat.two_pow_pos _
    have hpow : 2 ^ (c.toNat * (n + 1)) = 2 ^ c.toNat * 2 ^ (c.toNat * n) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ]; omega
    rw [hpow] at hq
    have hqP : (q.toNat + 1) * 2 ^ c.toNat ≤ 2 ^ 62 := by
      have := Nat.mul_le_mul_left ((q.toNat + 1) * 2 ^ c.toNat) hPn
      rw [Nat.mul_one] at this
      have e : (q.toNat + 1) * (2 ^ c.toNat * 2 ^ (c.toNat * n)) =
          (q.toNat + 1) * 2 ^ c.toNat * 2 ^ (c.toNat * n) := by rw [Nat.mul_assoc]
      omega
    have hrP : r.toNat * 2 ^ c.toNat < B.toNat * 2 ^ c.toNat := Nat.mul_lt_mul_of_pos_right hr hP
    have ht : (r <<< c).toNat = r.toNat * 2 ^ c.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hqs : (q <<< c).toNat = q.toNat * 2 ^ c.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        rw [Nat.add_mul] at hqP; omega)]
    have hdiv : r.toNat * 2 ^ c.toNat / B.toNat < 2 ^ c.toNat :=
      Nat.div_lt_of_lt_mul hrP
    have hq' : ((q <<< c) + (r <<< c) / B).toNat =
        q.toNat * 2 ^ c.toNat + r.toNat * 2 ^ c.toNat / B.toNat := by
      rw [UInt64.toNat_add, hqs, UInt64.toNat_div, ht, Nat.mod_eq_of_lt (by
        rw [Nat.add_mul] at hqP; omega)]
    have hr' : ((r <<< c) % B).toNat = r.toNat * 2 ^ c.toNat % B.toNat := by
      rw [UInt64.toNat_mod, ht]
    simp only [shLoop]
    rw [shLoop_eq B c neg hB0 hB hc hBc n _ _ (by rw [hr']; exact Nat.mod_lt _ hB0) (by
      rw [hq']
      have : q.toNat * 2 ^ c.toNat + r.toNat * 2 ^ c.toNat / B.toNat + 1 ≤
          (q.toNat + 1) * 2 ^ c.toNat := by rw [Nat.add_mul]; omega
      have := Nat.mul_le_mul_right (2 ^ (c.toNat * n)) this
      rw [Nat.mul_assoc] at this; omega)]
    rw [hq', hr', hpow]
    congr 2
    have e := Nat.div_add_mod (r.toNat * 2 ^ c.toNat) B.toNat
    generalize r.toNat * 2 ^ c.toNat / B.toNat = a at e
    generalize r.toNat * 2 ^ c.toNat % B.toNat = b at e
    grind

/-- **64-bit rounded division.** Under `rfit A B`,
`rdiv36 neg A B = roundDivI (±(A · 2³⁶)) B`. -/
theorem rdiv36_eq (neg : Bool) (A B : UInt64) (h : rfit A B = true) :
    (rdiv36 neg A B).toInt = roundDivI (sgnI neg (A.toNat * 2 ^ 36)) B.toNat := by
  simp only [rfit, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hB0, hB⟩, hq⟩ := h
  have hB0' : 0 < B.toNat := by
    have : B.toNat ≠ 0 := fun e => hB0 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  have hB' : B.toNat ≤ 2 ^ 62 := UInt64.le_iff_toNat_le.mp hB
  have hq' : A.toNat / B.toNat < 2 ^ 26 := by
    have := UInt64.lt_iff_toNat_lt.mp hq; rwa [UInt64.toNat_div] at this
  have key : ∀ (c : UInt64) (n : Nat), c.toNat * n = 36 → c.toNat < 64 →
      B.toNat * 2 ^ c.toNat ≤ 2 ^ 64 →
      (shLoop B c neg n (A / B) (A % B)).toInt = roundDivI (sgnI neg (A.toNat * 2 ^ 36)) B.toNat := by
    intro c n hcn hc hBc
    rw [shLoop_eq B c neg hB0' hB' hc hBc n _ _ (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hB0')
      (by rw [hcn, UInt64.toNat_div]
          have := Nat.mul_le_mul_right (2 ^ 36) (show A.toNat / B.toNat + 1 ≤ 2 ^ 26 by omega)
          omega)]
    rw [hcn, UInt64.toNat_div, UInt64.toNat_mod]
    congr 2
    have e := Nat.div_add_mod A.toNat B.toNat
    generalize A.toNat / B.toNat = a at e
    generalize A.toNat % B.toNat = b at e
    rw [← e]
    grind
  unfold rdiv36
  simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  split
  · exact key 36 1 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 18 2 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 12 3 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 9 4 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 6 6 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 4 9 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 3 12 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  · exact key 2 18 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)

/-! #### Rounded division by a product (task 13.20)

`mkSegW`'s divisors are `S · f` with `S < 2⁶¹` (the square root) and a small factor `f` (the
pen radius denominator, times the normal map's denominator; or the inverse map's
denominator). Their product often exceeds `2⁶⁴` while the quotient is small, so `rdiv36f`
divides by `S` first (`⌊A·2³⁶ / S⌋ = q₁`, remainder `r₁`, by `rdiv36`'s chunked long
division) and then `q₁` by `f` (`q₁ = Q·f + r₂`): `Q = ⌊A·2³⁶ / (S·f)⌋` and the remainder is
`r₂·S + r₁ < S·f`, compared with half of `S·f` without forming `S·f` (`rdivFin2`). -/

/-- The rounding step of `rdiv36f`: `±(q·B + r) / (B·f)` rounded as `roundDivI`, for `r < B`
(`rdivFin2_eq`). With `q = Q·f + r₂` the remainder is `R = r₂·B + r`; `B·f ≤ 2R` holds iff
`f < 2r₂`, or `f = 2r₂`, or `f = 2r₂ + 1` and `B ≤ 2r` (for the negative value `B·f < 2R`:
`f < 2r₂`, or `f = 2r₂` and `r ≠ 0`, or `f = 2r₂ + 1` and `B < 2r`). -/
@[inline] def rdivFin2 (B f : UInt64) (neg : Bool) (q r : UInt64) : Int64 :=
  let Q := q / f
  let t := 2 * (q % f)
  let up : Bool :=
    if f < t then true
    else if f = t then (if neg then decide (0 < r) else true)
    else if f = t + 1 then (if neg then decide (B < 2 * r) else decide (B ≤ 2 * r))
    else false
  if neg then -((Q + (if up then 1 else 0)).toInt64) else (Q + (if up then 1 else 0)).toInt64

/-- `rdivFin2` is `roundDivI (±(q·B + r)) (B·f)`. -/
theorem rdivFin2_eq (B f : UInt64) (neg : Bool) (q r : UInt64) (hB0 : 0 < B.toNat)
    (hB : B.toNat ≤ 2 ^ 62) (hf0 : 0 < f.toNat) (hf : f.toNat ≤ 2 ^ 62) (hr : r.toNat < B.toNat)
    (hq : q.toNat + 1 ≤ 2 ^ 62) :
    (rdivFin2 B f neg q r).toInt =
      roundDivI (sgnI neg (q.toNat * B.toNat + r.toNat)) ((B.toNat * f.toNat : Nat) : Int) := by
  have hQ : (q / f).toNat = q.toNat / f.toNat := UInt64.toNat_div q f
  have hR2 : (q % f).toNat = q.toNat % f.toNat := UInt64.toNat_mod q f
  have hr2 : q.toNat % f.toNat < f.toNat := Nat.mod_lt _ hf0
  have hdm := Nat.div_add_mod q.toNat f.toNat
  have hQle : q.toNat / f.toNat ≤ q.toNat := Nat.div_le_self _ _
  generalize q.toNat / f.toNat = Q at *
  generalize q.toNat % f.toNat = R2 at *
  have ht : (2 * (q % f)).toNat = 2 * R2 := by
    rw [UInt64.toNat_mul, hR2]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have ht1 : (2 * (q % f) + 1).toNat = 2 * R2 + 1 := by
    rw [UInt64.toNat_add, ht]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have h2r : (2 * r).toNat = 2 * r.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  -- the value as quotient and remainder modulo `B·f`
  have hval : q.toNat * B.toNat + r.toNat = Q * (B.toNat * f.toNat) + (R2 * B.toNat + r.toNat) := by
    rw [← hdm]; grind
  have hRlt : R2 * B.toNat + r.toNat < B.toNat * f.toNat := by
    have := Nat.mul_le_mul_right B.toNat (show R2 + 1 ≤ f.toNat by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm f.toNat] at this
    omega
  have hrd := roundDivI_qr Q (R2 * B.toNat + r.toNat) (B.toNat * f.toNat)
    (Nat.mul_pos hB0 hf0) hRlt
  -- the rounding conditions in terms of `f` and `2·r₂`
  have cpos : (B.toNat * f.toNat ≤ 2 * (R2 * B.toNat + r.toNat)) ↔
      (f.toNat < 2 * R2 ∨ f.toNat = 2 * R2 ∨ (f.toNat = 2 * R2 + 1 ∧ B.toNat ≤ 2 * r.toNat)) := by
    have e : 2 * (R2 * B.toNat + r.toNat) = B.toNat * (2 * R2) + 2 * r.toNat := by grind
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge f.toNat (2 * R2) with h1 | h1
      · exact .inl h1
      rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · exact .inr (.inl h2.symm)
      rcases Nat.eq_or_lt_of_le (show 2 * R2 + 1 ≤ f.toNat by omega) with h3 | h3
      · refine .inr (.inr ⟨h3.symm, ?_⟩)
        rw [← h3, Nat.mul_add, Nat.mul_one] at h; omega
      · have := Nat.mul_le_mul_left B.toNat (show 2 * R2 + 2 ≤ f.toNat by omega)
        rw [Nat.mul_add] at this; omega
    · intro h
      rcases h with h | h | ⟨h, hb⟩
      · have := Nat.mul_le_mul_left B.toNat (show f.toNat ≤ 2 * R2 by omega); omega
      · rw [h]; omega
      · rw [h, Nat.mul_add, Nat.mul_one]; omega
  have cneg : (B.toNat * f.toNat < 2 * (R2 * B.toNat + r.toNat)) ↔
      (f.toNat < 2 * R2 ∨ (f.toNat = 2 * R2 ∧ r.toNat ≠ 0) ∨
        (f.toNat = 2 * R2 + 1 ∧ B.toNat < 2 * r.toNat)) := by
    have e : 2 * (R2 * B.toNat + r.toNat) = B.toNat * (2 * R2) + 2 * r.toNat := by grind
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge f.toNat (2 * R2) with h1 | h1
      · exact .inl h1
      rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · refine .inr (.inl ⟨h2.symm, ?_⟩)
        rw [← h2] at h; omega
      rcases Nat.eq_or_lt_of_le (show 2 * R2 + 1 ≤ f.toNat by omega) with h3 | h3
      · refine .inr (.inr ⟨h3.symm, ?_⟩)
        rw [← h3, Nat.mul_add, Nat.mul_one] at h; omega
      · have := Nat.mul_le_mul_left B.toNat (show 2 * R2 + 2 ≤ f.toNat by omega)
        rw [Nat.mul_add] at this; omega
    · intro h
      rcases h with h | ⟨h, h0⟩ | ⟨h, hb⟩
      · have := Nat.mul_le_mul_left B.toNat (show f.toNat + 1 ≤ 2 * R2 by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · rw [h]; omega
      · rw [h, Nat.mul_add, Nat.mul_one]; omega
  have hadd : ∀ (b : Bool), (q / f + (if b then 1 else 0)).toNat = Q + (if b then 1 else 0) := by
    intro b; rw [UInt64.toNat_add, hQ]; split <;> simp only [UInt64.reduceToNat] <;> omega
  have hb : ∀ (b : Bool), (Q + (if b then 1 else 0)) < 2 ^ 63 := by
    intro b; cases b <;> simp <;> omega
  unfold rdivFin2 sgnI
  rw [hval]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrd.1]
    have hc : ((if f < 2 * (q % f) then true else if f = 2 * (q % f) then true
        else if f = 2 * (q % f) + 1 then decide (B ≤ 2 * r) else false) = true) ↔
        B.toNat * f.toNat ≤ 2 * (R2 * B.toNat + r.toNat) := by
      rw [cpos]
      simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, ht, ht1, h2r]
      by_cases a1 : f.toNat < 2 * R2 <;> by_cases a2 : f.toNat = 2 * R2 <;>
        by_cases a3 : f.toNat = 2 * R2 + 1 <;> by_cases a4 : B.toNat ≤ 2 * r.toNat <;>
        simp [a1, a2, a3, a4] <;> omega
    generalize (if f < 2 * (q % f) then true else if f = 2 * (q % f) then true
      else if f = 2 * (q % f) + 1 then decide (B ≤ 2 * r) else false) = u at hc ⊢
    rw [toInt64_toInt _ (by rw [hadd u]; exact hb u), hadd u]
    by_cases hP : B.toNat * f.toNat ≤ 2 * (R2 * B.toNat + r.toNat)
    · simp only [hc.mpr hP, hP, ↓reduceIte]
    · have hu : u = false := by
        cases u
        · rfl
        · exact absurd (hc.mp rfl) hP
      simp only [hu, hP, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [hrd.2]
    have hc : ((if f < 2 * (q % f) then true else if f = 2 * (q % f) then decide (0 < r)
        else if f = 2 * (q % f) + 1 then decide (B < 2 * r) else false) = true) ↔
        B.toNat * f.toNat < 2 * (R2 * B.toNat + r.toNat) := by
      rw [cneg]
      simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, ht, ht1, h2r, UInt64.reduceToNat]
      by_cases a1 : f.toNat < 2 * R2 <;> by_cases a2 : f.toNat = 2 * R2 <;>
        by_cases a3 : f.toNat = 2 * R2 + 1 <;> by_cases a4 : B.toNat < 2 * r.toNat <;>
        by_cases a5 : r.toNat = 0 <;> simp [a1, a2, a3, a4, a5] <;> omega
    generalize (if f < 2 * (q % f) then true else if f = 2 * (q % f) then decide (0 < r)
      else if f = 2 * (q % f) + 1 then decide (B < 2 * r) else false) = u at hc ⊢
    rw [neg_toInt64_toInt _ (by rw [hadd u]; exact hb u), hadd u]
    by_cases hP : B.toNat * f.toNat < 2 * (R2 * B.toNat + r.toNat)
    · simp only [hc.mpr hP, hP, ↓reduceIte]
    · have hu : u = false := by
        cases u
        · rfl
        · exact absurd (hc.mp rfl) hP
      simp only [hu, hP, Bool.false_eq_true, ↓reduceIte]

/-- `shLoop` with `rdivFin2` as its last step: long division by `B` in chunks of `c` bits,
then the rounded division of the result by `f` (`shLoop2_eq`). -/
def shLoop2 (B c f : UInt64) (neg : Bool) : Nat → UInt64 → UInt64 → Int64
  | 0, q, r => rdivFin2 B f neg q r
  | n + 1, q, r =>
    let t := r <<< c
    shLoop2 B c f neg n ((q <<< c) + t / B) (t % B)

/-- As `shLoop_eq`, with divisor `B·f` (`0 < f ≤ 2⁶²`). -/
theorem shLoop2_eq (B c f : UInt64) (neg : Bool) (hB0 : 0 < B.toNat) (hB : B.toNat ≤ 2 ^ 62)
    (hf0 : 0 < f.toNat) (hf : f.toNat ≤ 2 ^ 62)
    (hc : c.toNat < 64) (hBc : B.toNat * 2 ^ c.toNat ≤ 2 ^ 64) :
    ∀ (n : Nat) (q r : UInt64), r.toNat < B.toNat → (q.toNat + 1) * 2 ^ (c.toNat * n) ≤ 2 ^ 62 →
    (shLoop2 B c f neg n q r).toInt = roundDivI (sgnI neg
      (q.toNat * 2 ^ (c.toNat * n) * B.toNat + r.toNat * 2 ^ (c.toNat * n)))
      ((B.toNat * f.toNat : Nat) : Int)
  | 0, q, r, hr, hq => by
    simp only [shLoop2, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hq ⊢
    exact rdivFin2_eq B f neg q r hB0 hB hf0 hf hr hq
  | n + 1, q, r, hr, hq => by
    have hP : 0 < 2 ^ c.toNat := Nat.two_pow_pos _
    have hPn : 1 ≤ 2 ^ (c.toNat * n) := Nat.two_pow_pos _
    have hpow : 2 ^ (c.toNat * (n + 1)) = 2 ^ c.toNat * 2 ^ (c.toNat * n) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ]; omega
    rw [hpow] at hq
    have hqP : (q.toNat + 1) * 2 ^ c.toNat ≤ 2 ^ 62 := by
      have := Nat.mul_le_mul_left ((q.toNat + 1) * 2 ^ c.toNat) hPn
      rw [Nat.mul_one] at this
      have e : (q.toNat + 1) * (2 ^ c.toNat * 2 ^ (c.toNat * n)) =
          (q.toNat + 1) * 2 ^ c.toNat * 2 ^ (c.toNat * n) := by rw [Nat.mul_assoc]
      omega
    have hrP : r.toNat * 2 ^ c.toNat < B.toNat * 2 ^ c.toNat := Nat.mul_lt_mul_of_pos_right hr hP
    have ht : (r <<< c).toNat = r.toNat * 2 ^ c.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hqs : (q <<< c).toNat = q.toNat * 2 ^ c.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        rw [Nat.add_mul] at hqP; omega)]
    have hdiv : r.toNat * 2 ^ c.toNat / B.toNat < 2 ^ c.toNat :=
      Nat.div_lt_of_lt_mul hrP
    have hq' : ((q <<< c) + (r <<< c) / B).toNat =
        q.toNat * 2 ^ c.toNat + r.toNat * 2 ^ c.toNat / B.toNat := by
      rw [UInt64.toNat_add, hqs, UInt64.toNat_div, ht, Nat.mod_eq_of_lt (by
        rw [Nat.add_mul] at hqP; omega)]
    have hr' : ((r <<< c) % B).toNat = r.toNat * 2 ^ c.toNat % B.toNat := by
      rw [UInt64.toNat_mod, ht]
    simp only [shLoop2]
    rw [shLoop2_eq B c f neg hB0 hB hf0 hf hc hBc n _ _ (by rw [hr']; exact Nat.mod_lt _ hB0) (by
      rw [hq']
      have : q.toNat * 2 ^ c.toNat + r.toNat * 2 ^ c.toNat / B.toNat + 1 ≤
          (q.toNat + 1) * 2 ^ c.toNat := by rw [Nat.add_mul]; omega
      have := Nat.mul_le_mul_right (2 ^ (c.toNat * n)) this
      rw [Nat.mul_assoc] at this; omega)]
    rw [hq', hr', hpow]
    congr 2
    have e := Nat.div_add_mod (r.toNat * 2 ^ c.toNat) B.toNat
    generalize r.toNat * 2 ^ c.toNat / B.toNat = a at e
    generalize r.toNat * 2 ^ c.toNat % B.toNat = b at e
    grind

/-- The range of `rdiv36f`: `rfit A S` and `0 < f ≤ 2⁶²`. -/
@[inline] def rfitf (A S f : UInt64) : Bool := rfit A S && f != 0 && f ≤ 4611686018427387904

/-- `roundDivI (±A · 2³⁶) (S · f)` in 64-bit arithmetic (`rdiv36f_eq`, under `rfitf A S f`),
without forming `S · f`. -/
def rdiv36f (neg : Bool) (A S f : UInt64) : Int64 :=
  let q := A / S
  let r := A % S
  if S ≤ 268435456 then shLoop2 S 36 f neg 1 q r
  else if S ≤ 70368744177664 then shLoop2 S 18 f neg 2 q r
  else if S ≤ 4503599627370496 then shLoop2 S 12 f neg 3 q r
  else if S ≤ 36028797018963968 then shLoop2 S 9 f neg 4 q r
  else if S ≤ 288230376151711744 then shLoop2 S 6 f neg 6 q r
  else if S ≤ 1152921504606846976 then shLoop2 S 4 f neg 9 q r
  else if S ≤ 2305843009213693952 then shLoop2 S 3 f neg 12 q r
  else shLoop2 S 2 f neg 18 q r

/-- **64-bit rounded division by a product.** Under `rfitf A S f`,
`rdiv36f neg A S f = roundDivI (±(A · 2³⁶)) (S · f)`. -/
theorem rdiv36f_eq (neg : Bool) (A S f : UInt64) (h : rfitf A S f = true) :
    (rdiv36f neg A S f).toInt = roundDivI (sgnI neg (A.toNat * 2 ^ 36)) ((S.toNat * f.toNat : Nat) : Int) := by
  simp only [rfitf, rfit, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hB0, hB⟩, hq⟩, hf0⟩, hf⟩ := h
  have hB0' : 0 < S.toNat := by
    have : S.toNat ≠ 0 := fun e => hB0 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  have hf0' : 0 < f.toNat := by
    have : f.toNat ≠ 0 := fun e => hf0 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  have hf' : f.toNat ≤ 2 ^ 62 := UInt64.le_iff_toNat_le.mp hf
  have hB' : S.toNat ≤ 2 ^ 62 := UInt64.le_iff_toNat_le.mp hB
  have hq' : A.toNat / S.toNat < 2 ^ 26 := by
    have := UInt64.lt_iff_toNat_lt.mp hq; rwa [UInt64.toNat_div] at this
  have key : ∀ (c : UInt64) (n : Nat), c.toNat * n = 36 → c.toNat < 64 →
      S.toNat * 2 ^ c.toNat ≤ 2 ^ 64 →
      (shLoop2 S c f neg n (A / S) (A % S)).toInt =
        roundDivI (sgnI neg (A.toNat * 2 ^ 36)) ((S.toNat * f.toNat : Nat) : Int) := by
    intro c n hcn hc hBc
    rw [shLoop2_eq S c f neg hB0' hB' hf0' hf' hc hBc n _ _
      (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hB0')
      (by rw [hcn, UInt64.toNat_div]
          have := Nat.mul_le_mul_right (2 ^ 36) (show A.toNat / S.toNat + 1 ≤ 2 ^ 26 by omega)
          omega)]
    rw [hcn, UInt64.toNat_div, UInt64.toNat_mod]
    congr 2
    have e := Nat.div_add_mod A.toNat S.toNat
    generalize A.toNat / S.toNat = a at e
    generalize A.toNat % S.toNat = b at e
    rw [← e]
    grind
  unfold rdiv36f
  simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  split
  · exact key 36 1 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 18 2 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 12 3 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 9 4 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 6 6 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 4 9 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  split
  · exact key 3 12 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)
  · exact key 2 18 rfl (by decide) (by simp only [UInt64.reduceToNat]; omega)

/-- A 64-bit product of a factor below `2³¹` and one at most `2³⁰` does not wrap. -/
theorem mul64_toInt (a x : Int64) (ha : a.toInt.natAbs < 2 ^ 31) (hx : x.toInt.natAbs ≤ 2 ^ 30) :
    (a * x).toInt = a.toInt * x.toInt ∧ (a.toInt * x.toInt).natAbs < 2 ^ 61 := by
  have hb : (a.toInt * x.toInt).natAbs < 2 ^ 61 := by
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul (show a.toInt.natAbs ≤ 2 ^ 31 - 1 by omega) hx
    omega
  refine ⟨?_, hb⟩
  rw [Int64.toInt_mul]
  apply Int.bmod_eq_of_le <;> omega

/-- **64-bit linear form.** `a·x + c·y` does not wrap for `|a|, |c| < 2³¹`, `|x|, |y| ≤ 2³⁰`
(the `IMatW.ok` and chord guards of `mkSegW`). -/
theorem lin64_toInt (a c x y : Int64) (ha : a.toInt.natAbs < 2 ^ 31) (hc : c.toInt.natAbs < 2 ^ 31)
    (hx : x.toInt.natAbs ≤ 2 ^ 30) (hy : y.toInt.natAbs ≤ 2 ^ 30) :
    (a * x + c * y).toInt = a.toInt * x.toInt + c.toInt * y.toInt ∧
      (a.toInt * x.toInt + c.toInt * y.toInt).natAbs < 2 ^ 62 := by
  obtain ⟨h1, b1⟩ := mul64_toInt a x ha hx
  obtain ⟨h2, b2⟩ := mul64_toInt c y hc hy
  have hb : (a.toInt * x.toInt + c.toInt * y.toInt).natAbs < 2 ^ 62 := by omega
  refine ⟨?_, hb⟩
  rw [Int64.toInt_add, h1, h2]
  apply Int.bmod_eq_of_le <;> omega

/-- `abs64 x = |x|` for `x ≠ −2⁶³`. -/
theorem abs64_toNat (x : Int64) (hx : x.toInt.natAbs < 2 ^ 63) :
    (abs64 x).toNat = x.toInt.natAbs := by
  unfold abs64
  split
  · next h =>
    have hlt : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp h
    have hn : (-x).toInt = -x.toInt := by
      rw [Int64.toInt_neg]; apply Int.bmod_eq_of_le <;> omega
    have h0 : 0 ≤ -x := by apply Int64.le_iff_toInt_le.mpr; rw [hn]; simp; omega
    rw [Int64.toNat_toUInt64_of_le h0, Int64.toNatClampNeg, hn]; omega
  · next h =>
    have hge : 0 ≤ x := by
      apply Int64.le_iff_toInt_le.mpr
      have : ¬ x.toInt < (0 : Int64).toInt := fun h' => h (Int64.lt_iff_toInt_lt.mpr h')
      simp at this ⊢; omega
    have : 0 ≤ x.toInt := by have := Int64.le_iff_toInt_le.mp hge; simpa using this
    rw [Int64.toNat_toUInt64_of_le hge, Int64.toNatClampNeg]; omega

/-- `|x| < 2³¹` (as a range test on `Int`, done once per pen). -/
def fits31 (x : Int) : Bool := decide (-2147483648 < x ∧ x < 2147483648)

/-- The 64-bit copy of an `IMat` (meaningful when `ok`: entries and `den` below `2³¹`, so
`den² < 2⁶²` and `a·dx + c·dy` cannot wrap for `|dx|, |dy| ≤ 2³⁰`). -/
structure IMatW where
  /-- `IMat.a`. -/
  a : Int64
  /-- `IMat.b`. -/
  b : Int64
  /-- `IMat.c`. -/
  c : Int64
  /-- `IMat.d`. -/
  d : Int64
  /-- `IMat.den`. -/
  den : UInt64
  /-- `den²`. -/
  den2 : UInt64
  /-- All of the above are exact copies within the stated ranges. -/
  ok : Bool
  deriving Inhabited

/-- The 64-bit copy of the matrix `(a, b, c, d) / den`. -/
def IMatW.of (a b c d : Int) (den : Nat) : IMatW :=
  let ok := fits31 a && fits31 b && fits31 c && fits31 d && decide (0 < den) &&
    decide (den < 2147483648)
  if ok then ⟨a.toInt64, b.toInt64, c.toInt64, d.toInt64, den.toUInt64,
    den.toUInt64 * den.toUInt64, true⟩
  else default

/-- When `IMatW.of` reports `ok`, its fields are exact copies (`|entries| < 2³¹`,
`0 < den < 2³¹`, `den2 = den²`). -/
theorem IMatW.of_ok (a b c d : Int) (den : Nat) (h : (IMatW.of a b c d den).ok = true) :
    (IMatW.of a b c d den).a.toInt = a ∧ (IMatW.of a b c d den).b.toInt = b ∧
    (IMatW.of a b c d den).c.toInt = c ∧ (IMatW.of a b c d den).d.toInt = d ∧
    (IMatW.of a b c d den).den.toNat = den ∧ (IMatW.of a b c d den).den2.toNat = den * den ∧
    a.natAbs < 2 ^ 31 ∧ b.natAbs < 2 ^ 31 ∧ c.natAbs < 2 ^ 31 ∧ d.natAbs < 2 ^ 31 ∧
    0 < den ∧ den < 2 ^ 31 := by
  unfold IMatW.of at h ⊢
  dsimp only at h ⊢
  by_cases hok : (fits31 a && fits31 b && fits31 c && fits31 d && decide (0 < den) &&
      decide (den < 2147483648)) = true
  · simp only [hok, ↓reduceIte]
    simp only [fits31, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, hc1, hc2⟩, hd1, hd2⟩, h0⟩, h1⟩ := hok
    have cv : ∀ x : Int, -2147483648 < x → x < 2147483648 → x.toInt64.toInt = x := fun x h1 h2 =>
      Int64.toInt_ofInt_of_le (by omega) (by omega)
    have hden : den.toUInt64.toNat = den := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
    refine ⟨cv a ha1 ha2, cv b hb1 hb2, cv c hc1 hc2, cv d hd1 hd2, hden, ?_, by omega, by omega,
      by omega, by omega, h0, by omega⟩
    rw [UInt64.toNat_mul, hden, Nat.mod_eq_of_lt]
    have := Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h1)
    omega
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (by decide)

/-- A linear map over a common denominator: `x' = (a·x + c·y)/den`, `y' = (b·x + d·y)/den`
(row-vector convention, as `lin`), `den > 0`. Lets the stroker evaluate `lin m v` on integer
vectors without normalising intermediate fractions. -/
structure IMat where
  /-- `m.a · den`. -/
  a : Int
  /-- `m.b · den`. -/
  b : Int
  /-- `m.c · den`. -/
  c : Int
  /-- `m.d · den`. -/
  d : Int
  /-- The common denominator (lcm of the four denominators). -/
  den : Nat
  /-- The 64-bit copy (task 7.9c; `IMatW.of`, unusable unless `w.ok`). -/
  w : IMatW := default
  deriving Inhabited

/-- The linear part of `m` over the lcm of its four denominators. -/
def IMat.ofAff (m : Aff) : IMat :=
  let dm : Nat := Nat.lcm m.a.den (Nat.lcm m.b.den (Nat.lcm m.c.den m.d.den))
  let sc := fun (q : Rat) => q.num * ((dm / q.den : Nat) : Int)
  let a := sc m.a
  let b := sc m.b
  let c := sc m.c
  let d := sc m.d
  { a, b, c, d, den := dm, w := IMatW.of a b c d dm }

/-- The linear map `v ↦ lin m (perp (lin inv v))` as an `Aff` (rows: images of the unit
vectors; no translation). -/
def normalMap (m inv : Aff) : Aff :=
  let e1 := lin m (perp (lin inv ⟨1, 0⟩))
  let e2 := lin m (perp (lin inv ⟨0, 1⟩))
  ⟨e1.x, e1.y, e2.x, e2.y, 0, 0⟩

/-- The pen: a linear map from pen space to device subpixel units with its inverse, the pen
radius in pen units, the sampled unit circle, and the caps it was made with. -/
structure Pen where
  /-- Pen space → device subpixel units (linear part only). -/
  map : Aff
  /-- The inverse of `map`. -/
  inv : Aff
  /-- Radius (half the line width) in pen units. -/
  r : Rat
  /-- Chords per quarter of the unit-circle samples (`circleTable circM`, see `Pen.circle`). -/
  circM : Nat
  /-- Upper bound on the vertices of an emitted polygon (`Config.polyCap`). -/
  polyCap : Nat := 4 * Limits.default.arcSegCap
  /-- Device points are clamped to `±lim` subpixel units (`Config.coordLimit`). -/
  lim : Int := (Limits.default.coordLimit : Int)
  /-- `0 < det map` (orientation of the pen map). -/
  detPos : Bool := true
  /-- `circle` on the frame grid (`gridQ` of each coordinate). -/
  circI : Array (Int × Int) := #[]
  /-- `inv` over a common denominator. -/
  invI : IMat := default
  /-- `normalMap map inv` (`d ↦ L·J·L⁻¹·d`) over a common denominator. -/
  nrmI : IMat := default
  /-- `r.num` as a 64-bit value (meaningful when `rOk`). -/
  rN : UInt64 := 0
  /-- `r.den` as a 64-bit value (meaningful when `rOk`). -/
  rD : UInt64 := 0
  /-- `0 ≤ r.num < 2³¹` and `r.den < 2³¹` (task 7.9c's 64-bit chord geometry applies). -/
  rOk : Bool := false
  deriving Inhabited

/-- How dash lengths are measured: in pen space (the usual case, pen = user space), through a
separate inverse map (zero-width lines with an invertible CTM), or not at all (degenerate
CTM: no dashes). -/
inductive Metric where
  /-- User space is the pen space. -/
  | pen
  /-- Device subpixel units → user space (`im` = `IMat.ofAff inv`). -/
  | user (inv : Aff) (im : IMat)
  /-- No user-space lengths: dashes are ignored. -/
  | none
  deriving Inhabited

/-- Unit-circle sample points of the pen (`circleTable`; used by the reference stroker only,
so not computed when the pen is made). -/
def Pen.circle (p : Pen) : Array Pt := circleTable p.circM

/-- `circleTable m` on the frame grid, in integers (task 7.9: the `Rat` table and its rounding
cost ~20 µs per stroke): `gridQ (a / d) = roundDivI (a · 2¹⁶) d` for the unreduced fraction,
since rounding the exact quotient does not depend on the representation (`#guard` below for
every `m ≤ 64`). -/
def circleTableI (m : Nat) : Array (Int × Int) :=
  Array.ofFn (n := 4 * m) fun i =>
    let q := i.val / m
    let j : Int := (i.val % m : Nat)
    let mm : Int := m
    let den := mm * mm + j * j
    let g := fun (a : Int) => roundDivI (a * fone) den
    match q with
    | 0 => (g (mm * mm - j * j), g (2 * j * mm))
    | 1 => (g (-(2 * j * mm)), g (mm * mm - j * j))
    | 2 => (g (-(mm * mm - j * j)), g (-(2 * j * mm)))
    | _ => (g (2 * j * mm), g (-(mm * mm - j * j)))

/-- Make a pen from its map and radius (tolerance and caps from `cfg`). -/
def Pen.make (map : Aff) (r : Rat) (cfg : Config) : Pen :=
  let fro := map.a * map.a + map.b * map.b + map.c * map.c + map.d * map.d
  let circM := arcCount cfg.arcCap (r * r * fro) cfg.tol
  let inv := map.inv
  { map, inv, r, circM, polyCap := cfg.polyCap, lim := cfg.coordLimit,
    detPos := decide (0 < map.det), circI := circleTableI circM,
    invI := IMat.ofAff inv, nrmI := IMat.ofAff (normalMap map inv),
    rN := r.num.toNat.toUInt64, rD := r.den.toUInt64,
    rOk := decide (0 ≤ r.num ∧ r.num < 2147483648 ∧ r.den < 2147483648) }

/-- The hairline pen: a device circle of diameter one pixel. -/
def hairPen (cfg : Config) : Pen := Pen.make Aff.id (subUnit / 2 : Int) cfg

/-! ## 4. Segments -/

/-- The 64-bit copy of a segment's integer frame (valid when `SegG.small`). -/
structure Frame64 where
  /-- `SegG.ax`. -/
  ax : Int64
  /-- `SegG.ay`. -/
  ay : Int64
  /-- `SegG.nx`. -/
  nx : Int64
  /-- `SegG.ny`. -/
  ny : Int64
  /-- `SegG.tx`. -/
  tx : Int64
  /-- `SegG.ty`. -/
  ty : Int64
  /-- `q.x − p.x`. -/
  dx : Int64
  /-- `q.y − p.y`. -/
  dy : Int64
  deriving Inhabited

/-- A non-degenerate device chord with its stroke geometry. The pen frame (`A`, `B` of the
module doc) and the pen-space unit tangent are kept **on the frame grid** (`gridQ`, units of
`2⁻¹⁶` subpixel units resp. `2⁻¹⁶`): every later step is exact integer arithmetic on them. -/
structure SegG where
  /-- Start (device subpixel units). -/
  p : FPt
  /-- End. -/
  q : FPt
  /-- `q − p`, exact. -/
  d : Pt
  /-- Approximate user-space length (for dashes). -/
  len : Rat
  /-- `gridQ` of the x part of the offset `A` (pen-space length `r` along the chord). -/
  ax : Int
  /-- `gridQ` of `A.y`. -/
  ay : Int
  /-- `gridQ` of the x part of the offset `B` (pen-space length `r` along the left normal). -/
  nx : Int
  /-- `gridQ` of `B.y`. -/
  ny : Int
  /-- `gridQ` of the pen-space unit tangent `u/|u|`, x part. -/
  tx : Int
  /-- `gridQ` of the pen-space unit tangent, y part. -/
  ty : Int
  /-- `p` is an interior vertex of a flattened curve. -/
  smooth : Bool
  /-- Clamp for device points (the pen's `lim`). -/
  lim : Int
  /-- The frame fits the 64-bit paths: `|ax|, |ay|, |nx|, |ny| ≤ 2⁴⁴`, `|tx|, |ty| ≤ 2²⁰`,
  `|q − p| ≤ 2³⁰` per coordinate. -/
  small : Bool
  /-- 64-bit copy of the frame (meaningful when `small`). -/
  f : Frame64
  deriving Inhabited

/-- `2⁴⁴`, the 64-bit bound on frame offsets. Out of line (`noinline`): a function that
used the inlined literal parsed `"17592186044416"` through GMP on every call (task 13.18). -/
@[noinline] def bound44 : Nat := 17592186044416

/-- `2⁴⁰`, the 64-bit bound on the miter quantity `dm` (out of line, like `bound44`). -/
@[noinline] def bound40 : Nat := 1099511627776

/-- **Reference** geometry of the chord `p → q` (plain `Rat` arithmetic): with `L` the pen map, `u = L⁻¹·d`, `ℓ = sqrtQ |u|²`,
`A = (r/ℓ)·d`, `B = (r/ℓ)·L·J·u`, all exact, then rounded to the frame grid. -/
def mkSegSpec (pen : Pen) (metric : Metric) (p q : FPt) (smooth : Bool) : SegG :=
  let d : Pt := ⟨q.x - p.x, q.y - p.y⟩
  let u := lin pen.inv d
  let pl := sqrtQ (norm2 u)
  let h := pen.r / pl
  let len := match metric with
    | .pen => pl
    | .user inv _ => sqrtQ (norm2 (lin inv d))
    | .none => pl
  let a := psc h d
  let b := psc h (lin pen.map (perp u))
  let ax := gridQ a.x
  let ay := gridQ a.y
  let nx := gridQ b.x
  let ny := gridQ b.y
  let tx := gridQ (u.x / pl)
  let ty := gridQ (u.y / pl)
  let dx := q.x - p.x
  let dy := q.y - p.y
  let small := absLe ax bound44 && absLe ay bound44 && absLe nx bound44 && absLe ny bound44 &&
    absLe tx 1048576 && absLe ty 1048576 && absLe dx 1073741824 && absLe dy 1073741824
  { p, q, d, len, ax, ay, nx, ny, tx, ty, smooth, lim := pen.lim, small,
    f := if small then ⟨ax.toInt64, ay.toInt64, nx.toInt64, ny.toInt64, tx.toInt64,
      ty.toInt64, dx.toInt64, dy.toInt64⟩ else default }

/-- `gridQ (n / d)` for `d > 0`, without normalising the fraction (`roundDivI` only depends
on the value of `n / d`). -/
@[inline] def gridND (n d : Int) : Int := roundDivI (n * fone) d

/-- A segment from its grid frame (computes the 64-bit copy and the `small` flag). -/
def mkFrame (p q : FPt) (len : Rat) (smooth : Bool) (lim : Int)
    (ax ay nx ny tx ty : Int) : SegG :=
  let dx := q.x - p.x
  let dy := q.y - p.y
  let small := absLe ax bound44 && absLe ay bound44 && absLe nx bound44 && absLe ny bound44 &&
    absLe tx 1048576 && absLe ty 1048576 && absLe dx 1073741824 && absLe dy 1073741824
  { p, q, d := ⟨dx, dy⟩, len, ax, ay, nx, ny, tx, ty, smooth, lim, small,
    f := if small then ⟨ax.toInt64, ay.toInt64, nx.toInt64, ny.toInt64, tx.toInt64,
      ty.toInt64, dx.toInt64, dy.toInt64⟩ else default }

/-- `sqrtQ |lin m d|²` for an integer vector `d`, normalising the square once. -/
def lenI (m : IMat) (dx dy : Int) : Rat :=
  let ux := m.a * dx + m.c * dy
  let uy := m.b * dx + m.d * dy
  sqrtQ (mkRat (ux * ux + uy * uy) (m.den * m.den))

/-- The exact geometry of the chord `p → q` (the path of task 7.2i, now `mkSeg`'s fallback):
the values of `mkSegSpec` (equal by construction — the same exact rationals — and tested in
`raster-stroke-spec`), computed on common-denominator integer forms: `u = L⁻¹·d` via
`pen.invI`, `L·J·u` via `pen.nrmI`. Only `|u|²` is normalised (for `sqrtQ`), and each grid
value is one rounded division (`gridND`). -/
def mkSegExact (pen : Pen) (metric : Metric) (p q : FPt) (smooth : Bool) : SegG :=
  let dx := q.x - p.x
  let dy := q.y - p.y
  let m := pen.invI
  let ux := m.a * dx + m.c * dy
  let uy := m.b * dx + m.d * dy
  let pl := sqrtQ (mkRat (ux * ux + uy * uy) (m.den * m.den))
  let len := match metric with
    | .pen => pl
    | .user _ im => lenI im dx dy
    | .none => pl
  if pl.num ≤ 0 then mkFrame p q len smooth pen.lim 0 0 0 0 0 0
  else
    -- h = r / pl = hn / hd with hd > 0
    let hn := pen.r.num * (pl.den : Int)
    let hd := (pen.r.den : Int) * pl.num
    let k := pen.nrmI
    let bx := k.a * dx + k.c * dy
    let by' := k.b * dx + k.d * dy
    let hk := hd * (k.den : Int)
    let td := (m.den : Int) * pl.num
    mkFrame p q len smooth pen.lim (gridND (hn * dx) hd) (gridND (hn * dy) hd)
      (gridND (hn * bx) hk) (gridND (hn * by') hk)
      (gridND (ux * (pl.den : Int)) td) (gridND (uy * (pl.den : Int)) td)

/-- `sqrtQ (mkRat N D2)` in 64-bit arithmetic, as `(S, P)` with value `S / P`: `g = gcd(N, D2)`
normalises the fraction (as `mkRat` does), `Y = (N/g)·(D2/g)` (128 bits, `mul128`, guarded
below `2⁸²`), `S = ⌊√(Y·2⁴⁰)⌋ < 2⁶¹` (`isqrtW`), `P = (D2/g)·2²⁰` (the `sqrtDen`). `(0, 0)` when a guard fails
(`N = 0` included). -/
@[inline] def sqrtW (N D2 : UInt64) : UInt64 × UInt64 :=
  let g := gcd64 96 N D2
  if N == 0 || g == 0 then (0, 0) else
  let qn := N / g
  let qd := D2 / g
  if qd < 8796093022208 then
    let (hi, lo) := mul128 qn qd
    if hi < 262144 then (isqrtW hi lo, qd * 1048576) else (0, 0)
  else (0, 0)

/-- `S / P` as a normalised `Rat`, the gcd taken in 64 bits (`ratW_eq`: it is `mkRat S P`). -/
def ratW (S P : UInt64) : Rat :=
  if h : gcd64 96 S P ≠ 0 ∧ P.toNat ≠ 0 then
    { num := ((S / gcd64 96 S P).toNat : Int), den := (P / gcd64 96 S P).toNat
      den_nz := by
        rw [UInt64.toNat_div, gcd64_eq 96 S P h.1]
        exact Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_right _ (Nat.pos_of_ne_zero h.2))
          (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h.2)))
      reduced := by
        rw [Int.natAbs_natCast, UInt64.toNat_div, UInt64.toNat_div, gcd64_eq 96 S P h.1]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h.2)) }
  else mkRat (S.toNat : Int) P.toNat

/-- `ratW` is `mkRat`. -/
theorem ratW_eq (S P : UInt64) : ratW S P = mkRat (S.toNat : Int) P.toNat := by
  unfold ratW
  split
  · next h =>
    have hg := gcd64_eq 96 S P h.1
    simp only [Rat.mkRat_def, h.2, ↓reduceDIte, Rat.normalize_eq, UInt64.toNat_div, hg,
      Int.natAbs_natCast]
    congr 1
  · rfl

/-- `|lin m d|²` numerator `ux² + uy²` (over `den²`) in 64 bits, `0` when it does not fit
(`|ux|, |uy| < 2³¹`). -/
@[inline] def norm2W (w : IMatW) (dx dy : Int64) : UInt64 :=
  let ux := abs64 (w.a * dx + w.c * dy)
  let uy := abs64 (w.b * dx + w.d * dy)
  if ux < 2147483648 && uy < 2147483648 then ux * ux + uy * uy else 0

/-- The 64-bit fast path of `mkSeg` (task 7.9c), `none` when a range guard fails. Every
product is guarded by `mulOk`, every rounded division by `rfitf`, the square root by
`sqrtW`'s `Y < 2⁸²`, the linear maps by `IMatW.ok` and `|dx|, |dy| ≤ 2³⁰`; within those
ranges no `UInt64`/`Int64` operation wraps (theorems `mulW_toNat`, `mul128_eq`,
`isqrtW_eq`, `gcd64_eq`, `rdiv36f_eq`, `lin64_toInt`, `abs64_toNat`, `IMatW.of_ok`,
`ratW_eq`), so the values are those of `mkSegExact`: with `pl = S / P` (`P = qd·2²⁰`),
`ax = roundDivI(2¹⁶·r·P·dx, r.den·S) = roundDivI(±(r.num·qd·|dx|)·2³⁶, S·r.den)` (`roundDivI`
depends only on the value of the fraction), likewise `nx` (divisor `·k.den`) and
`tx = roundDivI(±(|ux|·qd/g')·2³⁶, S·(m.den/g'))` with `g' = gcd(qd, m.den)`. The divisors
are not formed (task 13.20: `S ≈ |u|·qd·2²⁰` and `r.den` up to `2·10⁶` for a `Fixed` line
width, so `S·r.den` exceeded `2⁶⁴` on most chords of plots); `rdiv36f` divides by `S`, then by
the factor. Tested against `mkSegExact` and `mkSegSpec` in `raster-stroke-spec`. -/
def mkSegW (pen : Pen) (metric : Metric) (p q : FPt) (smooth : Bool) : Option SegG :=
  let dx := q.x - p.x
  let dy := q.y - p.y
  let m := pen.invI.w
  let k := pen.nrmI.w
  if !(m.ok && k.ok && pen.rOk && -1073741824 ≤ dx && dx ≤ 1073741824 &&
      -1073741824 ≤ dy && dy ≤ 1073741824) then none else
  let dx6 := dx.toInt64
  let dy6 := dy.toInt64
  let ux := m.a * dx6 + m.c * dy6
  let uy := m.b * dx6 + m.d * dy6
  let N := norm2W m dx6 dy6
  let (S, P) := sqrtW N m.den2
  if S == 0 then none else
  let len? : Option Rat := match metric with
    | .pen => some (ratW S P)
    | .none => some (ratW S P)
    | .user _ im =>
      let (S', P') := if im.w.ok then sqrtW (norm2W im.w dx6 dy6) im.w.den2 else (0, 0)
      if S' == 0 then none else some (ratW S' P')
  match len? with
  | none => none
  | some len =>
  let qd := P / 1048576
  let bx := k.a * dx6 + k.c * dy6
  let by' := k.b * dx6 + k.d * dy6
  let adx := abs64 dx6
  let ady := abs64 dy6
  let abx := abs64 bx
  let aby := abs64 by'
  let aux := abs64 ux
  let auy := abs64 uy
  let rq := pen.rN * qd
  -- The divisors are `S·r.den`, `S·r.den·k.den` and `S·(den/g')`: `rdiv36f` divides by `S`
  -- and by the small factor in turn (task 13.20; their products often exceed `2⁶⁴`).
  let fk := pen.rD * k.den
  -- `tx = roundDivI(2³⁶·ux·qd, den·S)`; `qd ≈ den²` (the gcd `g` is small), so cancel
  -- `gcd(qd, den)` first to keep the numerator small.
  let g' := gcd64 96 qd m.den
  let qd' := qd / g'
  let fm := m.den / g'
  if !(g' != 0 && mulOk pen.rN qd && mulOk rq adx && mulOk rq ady && mulOk rq abx &&
      mulOk rq aby && mulOk aux qd' && mulOk auy qd' && mulOk pen.rD k.den) then
    none else
  let Ax := rq * adx
  let Ay := rq * ady
  let Bx := rq * abx
  let By := rq * aby
  let Tx := aux * qd'
  let Ty := auy * qd'
  if !(rfitf Ax S pen.rD && rfitf Ay S pen.rD && rfitf Bx S fk && rfitf By S fk &&
      rfitf Tx S fm && rfitf Ty S fm) then
    none else
  some (mkFrame p q len smooth pen.lim (rdiv36f (dx6 < 0) Ax S pen.rD).toInt
    (rdiv36f (dy6 < 0) Ay S pen.rD).toInt (rdiv36f (bx < 0) Bx S fk).toInt
    (rdiv36f (by' < 0) By S fk).toInt (rdiv36f (ux < 0) Tx S fm).toInt
    (rdiv36f (uy < 0) Ty S fm).toInt)

/-- The geometry of the chord `p → q`: the 64-bit path `mkSegW` when its range guards hold,
else the exact `mkSegExact` (task 7.9c; the two agree — see `mkSegW`). -/
def mkSeg (pen : Pen) (metric : Metric) (p q : FPt) (smooth : Bool) : SegG :=
  match mkSegW pen metric p q smooth with
  | some g => g
  | none => mkSegExact pen metric p q smooth

/-- The point at user length `s` along the segment. -/
def along (g : SegG) (s : Rat) : Pt := padd (toPt g.p) (psc (s / g.len) g.d)

/-- A centre point on the frame grid: `(x + fx/2¹⁶, y + fy/2¹⁶)` subpixel units, with
`0 ≤ fx, fy < 2¹⁶`. -/
structure Ctr where
  /-- Integer part of x. -/
  x : Int
  /-- Integer part of y. -/
  y : Int
  /-- Fractional part of x, in `2⁻¹⁶` units. -/
  fx : Int
  /-- Fractional part of y, in `2⁻¹⁶` units. -/
  fy : Int
  deriving Inhabited

/-- A device point as a centre (no fraction). -/
def Ctr.ofFPt (p : FPt) : Ctr := ⟨p.x, p.y, 0, 0⟩

/-- An exact point rounded to the frame grid (`gp`). -/
def Ctr.ofPt (c : Pt) : Ctr :=
  let gx := gridQ c.x
  let gy := gridQ c.y
  ⟨gx / fone, gy / fone, gx % fone, gy % fone⟩

/-- One coordinate of `c + fc/2¹⁶ + (α·a + β·n)/2³²` rounded to nearest (halves up) and
clamped to `±lim`; the 64-bit path when the frame is `small` and `|α|, |β| ≤ 2¹⁷` (then every
term is below `2⁶¹`). -/
@[inline] def offCoord (small : Bool) (lim c fc α β a n : Int) (a6 n6 : Int64) : Int :=
  if small && absLe α 131072 && absLe β 131072 then
    clampCoord (c + (rnd32 (fc.toInt64 * 65536 + α.toInt64 * a6 + β.toInt64 * n6)).toInt) lim
  else clampCoord (c + roundDivI (fc * fone + α * a + β * n) (fone * fone)) lim

/-- `c + α·A + β·B` rounded, with the grid coefficients `α`, `β` (units of `2⁻¹⁶`). -/
def off (g : SegG) (c : Ctr) (α β : Int) : FPt :=
  ⟨offCoord g.small g.lim c.x c.fx α β g.ax g.nx g.f.ax g.f.nx,
    offCoord g.small g.lim c.y c.fy α β g.ay g.ny g.f.ay g.f.ny⟩

/-! ## 5. Emitting polygons -/

/-- Twice the signed (shoelace) area of a closed polygon. -/
def area2 (pts : Array FPt) : Int :=
  match pts.back? with
  | none => 0
  | some l =>
    (pts.foldl (fun (acc : Int × FPt) q => (acc.1 + (acc.2.x * q.y - q.x * acc.2.y), q))
      (0, l)).1

/-- `area2 pts < 0`. For at most 256 vertices within `2²⁶` of the first one, the shoelace
sum is taken over coordinates relative to it (the sum is translation invariant) in 64 bits;
otherwise `area2` itself. -/
def areaNeg (pts : Array FPt) : Bool :=
  match pts[0]?, pts.back? with
  | some o, some l =>
    if pts.size ≤ 256 && pts.all (fun p => absLe (p.x - o.x) 67108864 && absLe (p.y - o.y) 67108864)
    then
      let ox := o.x.toInt64
      let oy := o.y.toInt64
      let r := pts.foldl (fun (acc : Int64 × Int64 × Int64) q =>
        let qx := q.x.toInt64 - ox
        let qy := q.y.toInt64 - oy
        (acc.1 + (acc.2.1 * qy - qx * acc.2.2), qx, qy)) (0, l.x.toInt64 - ox, l.y.toInt64 - oy)
      r.1 < 0
    else area2 pts < 0
  | _, _ => false

/-- Append the edges of the closed polygon `pts`. -/
def pushPoly (es : Array Edge) (pts : Array FPt) : Array Edge :=
  match pts.back? with
  | none => es
  | some l => (pts.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q, q)) (es, l)).1

/-- Emit a polygon with the common orientation (non-negative shoelace area); polygons with
more than `pen.polyCap` vertices are dropped (never produced by this module). -/
def emit (pen : Pen) (es : Array Edge) (pts : Array FPt) : Array Edge :=
  if pts.size ≤ pen.polyCap then pushPoly es (if areaNeg pts then pts.reverse else pts) else es

/-- The parallelogram of the segment `g` between the centre points `c0` and `c1`. -/
def quadPts (g : SegG) (c0 c1 : Ctr) : Array FPt :=
  #[off g c0 0 fone, off g c1 0 fone, off g c1 0 (-fone), off g c0 0 (-fone)]

/-- The pen polygon centred at `c` (parametrised by the frame `A`, `B` of `g`). -/
def penPts (pen : Pen) (g : SegG) (c : Ctr) : Array FPt :=
  pen.circI.map fun cs => off g c cs.1 cs.2

/-- Cap at the start of a dash or open subpath (pointing backwards along `g`). -/
def capStart (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c (-fone) (-fone), off g c (-fone) fone, off g c 0 fone, off g c 0 (-fone)]

/-- Cap at the end of a dash or open subpath. -/
def capEnd (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c 0 (-fone), off g c 0 fone, off g c fone fone, off g c fone (-fone)]

/-- A zero-length dash (or degenerate subpath) at `c`, oriented along `g`. -/
def dot (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c (-fone) (-fone), off g c (-fone) fone, off g c fone fone,
      off g c fone (-fone)]

/-- The miter threshold of a miter limit `ml ≥ 1`: `⌈2·2³²/ml²⌉`. With
`D = 2³² + t₁·t₂` (grid unit tangents), `dminOf ml ≤ D` iff `2 ≤ (1 + cos θ)·ml²` for the
grid cosine `cos θ = t₁·t₂ / 2³²`. -/
def dminOf (ml : Rat) : Int := max 1 ((2 * (fone : Rat) * fone / (ml * ml)).ceil)

/-- `dminOf smoothMiterLimit = 2²⁹`. -/
def smoothDmin : Int := 536870912

/-- The sign (`−1`, `0`, `1`) of `cross(d₁, d₂)`. -/
def crossSign (g1 g2 : SegG) : Int :=
  if g1.small && g2.small then
    let c := g1.f.dx * g2.f.dy - g1.f.dy * g2.f.dx
    if c < 0 then -1 else if c = 0 then 0 else 1
  else
    let c := (g1.q.x - g1.p.x) * (g2.q.y - g2.p.y) - (g1.q.y - g1.p.y) * (g2.q.x - g2.p.x)
    if c < 0 then -1 else if c = 0 then 0 else 1

/-- `dm ≤ 2³² + t₁·t₂` (the miter test, see `dminOf`). -/
def miterOK (dm : Int) (g1 g2 : SegG) : Bool :=
  if g1.small && g2.small && absLe dm bound40 then
    dm.toInt64 ≤ 4294967296 + g1.f.tx * g2.f.tx + g1.f.ty * g2.f.ty
  else dm ≤ fone * fone + g1.tx * g2.tx + g1.ty * g2.ty

/-- The miter tip at `v = g2.p`: `v + σ·s·(B₁ + B₂)` rounded, with
`s = gridQ(1/(1 + cos θ))/2¹⁶ = round(2⁴⁸/D)/2¹⁶`, `D = 2³² + t₁·t₂ > 0`. -/
def tipPt (g1 g2 : SegG) (σ : Int) : FPt :=
  let v := g2.p
  let lim := g2.lim
  let slow : Unit → FPt := fun _ =>
    let D := fone * fone + g1.tx * g2.tx + g1.ty * g2.ty
    let si := roundDivI (fone * fone * fone) D
    ⟨clampCoord (v.x + roundDivI (σ * si * (g1.nx + g2.nx)) (fone * fone)) lim,
      clampCoord (v.y + roundDivI (σ * si * (g1.ny + g2.ny)) (fone * fone)) lim⟩
  if g1.small && g2.small then
    let D := 4294967296 + g1.f.tx * g2.f.tx + g1.f.ty * g2.f.ty
    if 0 < D then
      let si := (562949953421312 + D) / (2 * D)
      let sx := g1.f.nx + g2.f.nx
      let sy := g1.f.ny + g2.f.ny
      if si ≤ 4194304 && absLe64 sx 549755813888 && absLe64 sy 549755813888 then
        let s := if σ < 0 then -si else si
        ⟨clampCoord (v.x + (rnd32 (s * sx)).toInt) lim,
          clampCoord (v.y + (rnd32 (s * sy)).toInt) lim⟩
      else slow ()
    else slow ()
  else slow ()

/-- The join at the vertex `g2.p` between `g1` and `g2` (`dm`: the path's miter threshold,
`dminOf`). -/
def join (jn : LineJoin) (dm : Int) (pen : Pen) (es : Array Edge) (g1 g2 : SegG) : Array Edge :=
  let v := Ctr.ofFPt g2.p
  let jn := if g2.smooth then LineJoin.miter else jn
  let dm := if g2.smooth then smoothDmin else dm
  match jn with
  | .round => emit pen es (penPts pen g1 v)
  | _ =>
    let cs := crossSign g1 g2
    if cs = 0 then es
    else
      let σ : Int := if decide (0 < cs) = pen.detPos then -1 else 1
      let p1 := off g1 v 0 (σ * fone)
      let p2 := off g2 v 0 (σ * fone)
      let pv : FPt := ⟨clampCoord g2.p.x g2.lim, clampCoord g2.p.y g2.lim⟩
      if jn = .miter ∧ miterOK dm g1 g2 = true then
        emit pen es #[pv, p1, tipPt g1 g2 σ, p2]
      else emit pen es #[pv, p1, p2]

/-! ## 6. Centre line: subpaths of points -/

/-- A flattened subpath: its points (each with its `smooth` flag), whether it was closed
(the start point is then repeated at the end), and whether any drawing operator touched it. -/
structure Sub where
  /-- Points with the "interior vertex of a curve" flag. -/
  pts : Array (FPt × Bool) := #[]
  /-- Closed by `h`. -/
  closed : Bool := false
  /-- A `lineTo`, `curveTo` or `closePath` belongs to it. -/
  drawn : Bool := false
  deriving Inhabited

/-- Subpath construction state. -/
structure PState where
  /-- Finished subpaths. -/
  done : Array Sub := #[]
  /-- The current subpath. -/
  cur : Sub := {}
  /-- Start of the current subpath. -/
  start : FPt := ⟨0, 0⟩
  /-- Current point. -/
  last : FPt := ⟨0, 0⟩
  deriving Inhabited

/-- Append the subdivision points `B(k/n)` for `fuel` steps (the last is `p3` exactly);
all but the last are interior (`smooth`). -/
def cubicPts (n : Nat) (p0 p1 p2 p3 : FPt) : (fuel k : Nat) → Array (FPt × Bool) →
    Array (FPt × Bool)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    let q := if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)
    cubicPts n p0 p1 p2 p3 fuel (k + 1) (acc.push q)

/-- One path segment. The last point of a curve is not smooth. -/
def pSeg (cfg : Config) (st : PState) : DSeg → PState
  | .moveTo p => ⟨st.done.push st.cur, ⟨#[(p, false)], false, false⟩, p, p⟩
  | .lineTo p => ⟨st.done, ⟨st.cur.pts.push (p, false), st.cur.closed, true⟩, st.start, p⟩
  | .curveTo c1 c2 p =>
    let n := segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol
    ⟨st.done, ⟨cubicPts n st.last c1 c2 p n 1 st.cur.pts, st.cur.closed, true⟩, st.start, p⟩
  | .closePath =>
    ⟨st.done.push ⟨st.cur.pts.push (st.start, false), true, true⟩,
      ⟨#[(st.start, false)], false, false⟩, st.start, st.start⟩

/-- The flattened subpaths of a device path. -/
def subpaths (cfg : Config) (p : DPath) : Array Sub :=
  let st := p.foldl (pSeg cfg) {}
  st.done.push st.cur

/-- The non-degenerate chords of a subpath (consecutive duplicate points dropped). -/
def mkSegs (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) : Array SegG :=
  match pts[0]? with
  | none => #[]
  | some (p0, s0) =>
    (pts.foldl (fun (acc : Array SegG × FPt × Bool) (q : FPt × Bool) =>
      if q.1 = acc.2.1 then acc else (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q))
      (#[], p0, s0)).1

/-! ## 7. Solid and dashed subpaths -/

/-- Stroke a subpath without dashes: parallelograms, joins at the vertices, then caps (open)
or the closing join (closed). -/
def solidSub (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (closed : Bool)
    (es : Array Edge) : Array Edge :=
  let r := segs.foldl (fun (acc : Array Edge × Option SegG) g =>
    (emit pen (match acc.2 with
      | none => acc.1
      | some g0 => join line.join dm pen acc.1 g0 g) (quadPts g (.ofFPt g.p) (.ofFPt g.q)), some g))
    (es, none)
  match segs[0]?, segs.back? with
  | some g0, some gl =>
    if closed then join line.join dm pen r.1 gl g0
    else capEnd line.cap pen (capStart line.cap pen r.1 g0 (.ofFPt g0.p)) gl (.ofFPt gl.q)
  | _, _ => r.1

/-- Dash walking state. -/
structure DashSt where
  /-- Current segment. -/
  i : Nat := 0
  /-- User length already walked in segment `i`. -/
  s : Rat := 0
  /-- Current dash element (even: on, odd: off). -/
  idx : Nat := 0
  /-- Remaining user length of the element. -/
  rem : Rat := 0
  /-- The current "on" element has drawn nothing yet. -/
  fresh : Bool := true
  deriving Inhabited

/-- The current "on" element ends inside `g` at user length `s + rem`: its piece with caps,
or a dot for a zero-length dash. -/
def dashEnd (line : LineStyle) (pen : Pen) (es : Array Edge) (g : SegG) (d : DashSt) :
    Array Edge :=
  if d.fresh ∧ d.rem = 0 then dot line.cap pen es g (.ofPt (along g d.s))
  else
    let c0 := Ctr.ofPt (along g d.s)
    let c1 := Ctr.ofPt (along g (d.s + d.rem))
    let es1 := if d.fresh then capStart line.cap pen es g c0 else es
    capEnd line.cap pen (emit pen es1 (quadPts g c0 c1)) g c1

/-- The current "on" element runs past the end of `g`: the rest of `g`, then the join to the
next segment or the end cap. -/
def dashThrough (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (es : Array Edge)
    (g : SegG) (d : DashSt) : Array Edge :=
  let c0 := Ctr.ofPt (along g d.s)
  let es1 := if d.fresh then capStart line.cap pen es g c0 else es
  let es2 := emit pen es1 (quadPts g c0 (.ofFPt g.q))
  match segs[d.i + 1]? with
  | some g2 => join line.join dm pen es2 g g2
  | none => capEnd line.cap pen es2 g (.ofFPt g.q)

/-- Walk the dash pattern `arr` (even length, non-negative entries) along `segs`. -/
def dashLoop (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (arr : Array Rat) :
    Nat → DashSt → Array Edge → Array Edge
  | 0, _, es => es
  | fuel + 1, d, es =>
    match segs[d.i]? with
    | none => es
    | some g =>
      let left := g.len - d.s
      if d.rem ≤ left then
        let es' := if d.idx % 2 = 0 then dashEnd line pen es g d else es
        let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
        dashLoop line dm pen segs arr fuel
          { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true } es'
      else if left ≤ 0 then
        dashLoop line dm pen segs arr fuel { d with i := d.i + 1, s := 0 } es
      else
        let es' := if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es
        dashLoop line dm pen segs arr fuel
          { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false } es'

/-- A validated dash pattern: the element array (doubled when odd), its period and the
phase reduced to `[0, period)`; `none` means solid (empty array, a negative element, or a
zero period). -/
def dashSetup (dp : DashPattern) : Option (Array Rat × Rat × Rat) :=
  let a := (dp.array.map Fixed.toRat).toArray
  if a.isEmpty || a.any (· < 0) then none
  else
    let a := if a.size % 2 = 1 then a ++ a else a
    let per := a.foldl (· + ·) 0
    if per ≤ 0 then none
    else
      let ph := Fixed.toRat dp.phase
      some (a, per, ph - per * ((ph / per).floor : Rat))

/-- Locate the phase `ph ∈ [0, period)`: the element containing it and the length left in
it. A zero-length element exactly at `ph` is chosen (so phase 0 on `[0 …]` starts with a
dot). -/
def dashStartGo (arr : Array Rat) (ph : Rat) : (fuel idx : Nat) → Rat → Nat × Rat
  | 0, _, _ => (0, arr[0]?.getD 0)
  | fuel + 1, idx, cum =>
    match arr[idx]? with
    | none => (0, arr[0]?.getD 0)
    | some a =>
      if ph < cum + a ∨ (a = 0 ∧ ph = cum) then (idx, cum + a - ph)
      else dashStartGo arr ph fuel (idx + 1) (cum + a)

/-- Total user length of a list of segments. -/
def totalLen (segs : Array SegG) : Rat := segs.foldl (fun t g => t + g.len) 0

/-- Upper estimate of the element steps of a dash walk over `segs`: every period of length
`per` consumes `arr.size` elements, and the walk touches at most `⌊T/per⌋ + 2` periods. -/
def dashEstimate (arr : Array Rat) (per : Rat) (segs : Array SegG) : Nat :=
  arr.size * (((totalLen segs / per).floor).toNat + 2) + 2

/-- Stroke one subpath. `est` is the dash step budget (unused when solid). -/
def strokeSub (line : LineStyle) (dm : Int) (pen : Pen) (dash : Option (Array Rat × Rat × Rat))
    (segs : Array SegG) (sub : Sub) (est : Nat) (es : Array Edge) : Array Edge :=
  if segs.size = 0 then
    match sub.pts[0]?, line.cap with
    | some (p, _), .round =>
      if sub.drawn then dot .round pen es (mkSeg pen .pen p ⟨p.x + 1, p.y⟩ false) (.ofFPt p)
      else es
    | _, _ => es
  else
    match dash with
    | none => solidSub line dm pen segs sub.closed es
    | some (arr, _, ph) =>
      let st := dashStartGo arr ph arr.size 0 0
      dashLoop line dm pen segs arr (segs.size + est + 1) { idx := st.1, rem := st.2 } es

/-- Stroke all subpaths (with their chords and dash budgets). -/
def strokeSubs (line : LineStyle) (dm : Int) (pen : Pen) (dash : Option (Array Rat × Rat × Rat)) :
    List (Array SegG × Sub × Nat) → Array Edge → Array Edge
  | [], es => es
  | (segs, sub, est) :: rest, es =>
    strokeSubs line dm pen dash rest (strokeSub line dm pen dash segs sub est es)

/-! ## 8. The stroker -/

/-- Stroke geometry for a path: the pen and how dash lengths are measured. -/
structure Geo where
  /-- The pen. -/
  pen : Pen
  /-- Dash length metric. -/
  metric : Metric
  deriving Inhabited

/-- The stroke geometry for line width `w` (user units) and the user → device-subpixel map
`L` (only its linear part matters): the elliptic pen `L(disc of radius w/2)`, or the hairline
pen for `w = 0` or a degenerate `L` (see the module doc). -/
def Geo.make (L : Aff) (w : Rat) (cfg : Config := {}) : Geo :=
  let w := if w < 0 then -w else w
  if L.det = 0 then { pen := hairPen cfg, metric := .none }
  else if w = 0 then { pen := hairPen cfg, metric := .user L.inv (IMat.ofAff L.inv) }
  else { pen := Pen.make L (w / 2) cfg, metric := .pen }

/-- The pen of `Geo.make` has the configuration's polygon cap. -/
theorem Geo.make_polyCap (L : Aff) (w : Rat) (cfg : Config) :
    (Geo.make L w cfg).pen.polyCap = cfg.polyCap := by
  unfold Geo.make; dsimp only
  repeat' split
  all_goals rfl

/-- The miter limit of a line style, at least 1. -/
def miterOf (line : LineStyle) : Rat := max 1 (Fixed.toRat line.miterLimit)

/-- **Stroke a device path** into polygon edges (for the nonzero rule). -/
def strokeDPath (cfg : Config) (geo : Geo) (line : LineStyle) (p : DPath) : Array Edge :=
  let subs := (subpaths cfg p).toList
  let sg := subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)
  let dm := dminOf (miterOf line)
  let dash := match geo.metric with
    | .none => none
    | _ => dashSetup line.dash
  match dash with
  | none => strokeSubs line dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]
  | some dp =>
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubs line dm geo.pen (some dp) ests #[]
    else strokeSubs line dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]

/-- The user → device-subpixel map of a stroke: `CTM × view × 256`. -/
def userToSub (view : Aff) (ctm : Content.Matrix) : Aff :=
  Aff.ofMatrix ctm * view * Aff.scale subUnit subUnit

/-- **Stroke a page-space path** (a `DisplayList` `strokePath` item) through the page →
device matrix `view`: polygon edges for the nonzero rule. -/
def strokeEdges (view : Aff) (path : Content.Path) (style : Content.StrokeStyle)
    (cfg : Config := {}) : Array Edge :=
  let geo := Geo.make (userToSub view style.ctm) (Fixed.toRat style.line.width) cfg
  strokeDPath cfg geo style.line (ofContentPath view path cfg)

/-- **Stroke coverage**: the stroke of a page-space path as a coverage mask over
(bounding box ∩ `clip`). -/
def strokePath (view : Aff) (path : Content.Path) (style : Content.StrokeStyle) (clip : IRect)
    (cfg : Config := {}) : Mask :=
  fillEdges (strokeEdges view path style cfg) .nonzero clip cfg

/-! ### Stroke geometry table (task 7.9)

`Geo.make` (pen map and inverse, normal map, chord count, all over `Rat`) costs ~10 µs per
stroke; plots with 10⁵ strokes spend most of their time there. The geometry depends only on
the **linear part** of `userToSub view ctm` (every use goes through `lin`, `IMat.ofAff`, `det`;
the translation of the CTM never enters) and on the line width, so a page precomputes it for
the distinct `(a, b, c, d, width)` of its strokes (`GeoTable.build`, at most `geoTableCap`
entries, first seen first) and `strokePathT` looks it up; a miss, another view or another
configuration computes it as before. Same edges as `strokePath` (suite `raster-stroke-spec`,
translated copies). -/

/-- What the stroke geometry depends on in a stroke style: the CTM's linear part and the line
width. -/
abbrev GeoKey := Content.Fixed × Content.Fixed × Content.Fixed × Content.Fixed × Content.Fixed

/-- The geometry key of a stroke style. -/
def geoKey (s : Content.StrokeStyle) : GeoKey := (s.ctm.a, s.ctm.b, s.ctm.c, s.ctm.d, s.line.width)

/-- The stroke geometry of a style under `view` (as `strokeEdges`). -/
def geoOf (view : Aff) (s : Content.StrokeStyle) (cfg : Config) : Geo :=
  Geo.make (userToSub view s.ctm) (Fixed.toRat s.line.width) cfg

/-- Most distinct geometries a page precomputes. -/
def geoTableCap : Nat := 64

/-- Precomputed stroke geometries of a page: the view and configuration they were made for. -/
structure GeoTable where
  /-- Page → device matrix the table was made for. -/
  view : Aff
  /-- Raster configuration the table was made for. -/
  cfg : Config
  /-- Geometry per key (at most `geoTableCap`). -/
  entries : Array (GeoKey × Geo) := #[]

/-- Add a style's geometry unless its key is present or the table is full. -/
def GeoTable.add (t : GeoTable) (s : Content.StrokeStyle) : GeoTable :=
  let k := geoKey s
  if t.entries.size < geoTableCap ∧ (t.entries.find? (·.1 == k)).isNone then
    { t with entries := t.entries.push (k, geoOf t.view s t.cfg) }
  else t

/-- The configuration fields `Geo.make` reads agree. -/
def sameGeoCfg (a b : Config) : Bool :=
  a.tol == b.tol && a.arcSegCap == b.arcSegCap && a.coordLimit == b.coordLimit &&
    a.polyCap == b.polyCap

/-- The geometry of a style: from the table when it was made for this view and configuration
and holds the key, else `geoOf`. -/
def GeoTable.geo (t : GeoTable) (view : Aff) (s : Content.StrokeStyle) (cfg : Config) : Geo :=
  if view == t.view && sameGeoCfg cfg t.cfg then
    match t.entries.find? (·.1 == geoKey s) with
    | some e => e.2
    | none => geoOf view s cfg
  else geoOf view s cfg

/-- **Stroke coverage** with precomputed geometries (`strokePath`'s mask). -/
def strokePathT (t : GeoTable) (view : Aff) (path : Content.Path) (style : Content.StrokeStyle)
    (clip : IRect) (cfg : Config := {}) : Mask :=
  fillEdges (strokeDPath cfg (t.geo view style cfg) style.line (ofContentPath view path cfg))
    .nonzero clip cfg

/-- With an empty table, `strokePathT` is `strokePath`. -/
theorem strokePathT_empty (view v : Aff) (c : Config) (path : Content.Path)
    (style : Content.StrokeStyle) (clip : IRect) (cfg : Config) :
    strokePathT { view := v, cfg := c } view path style clip cfg = strokePath view path style clip cfg := by
  simp only [strokePathT, GeoTable.geo, strokePath, strokeEdges, geoOf]
  split
  · split
    · rename_i e h
      simp at h
    · rfl
  · rfl

/-! ## 9. Work bound (S3) -/

private theorem pushPoly_fold (pts : List FPt) : ∀ (es : Array Edge) (l : FPt),
    (pts.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q, q)) (es, l)).1.size ≤
      es.size + pts.length := by
  induction pts with
  | nil => intro es l; simp
  | cons q rest ih =>
    intro es l
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (pushLine es l q) q
    have h2 := pushLine_size es l q
    omega

/-- A polygon of `n` vertices adds at most `n` edges. -/
theorem pushPoly_size (es : Array Edge) (pts : Array FPt) :
    (pushPoly es pts).size ≤ es.size + pts.size := by
  unfold pushPoly
  split
  · omega
  · next l _ =>
    rw [← Array.foldl_toList]
    have := pushPoly_fold pts.toList es l
    simp only [Array.length_toList] at this
    exact this

/-- Every emitted polygon adds at most `pen.polyCap` edges. -/
theorem emit_size (pen : Pen) (es : Array Edge) (pts : Array FPt) :
    (emit pen es pts).size ≤ es.size + pen.polyCap := by
  unfold emit
  split
  · rename_i h
    have := pushPoly_size es (if areaNeg pts = true then pts.reverse else pts)
    have hs : (if areaNeg pts = true then pts.reverse else pts).size = pts.size := by
      split <;> simp
    omega
  · omega

/-- A start cap adds at most `pen.polyCap` edges. -/
theorem capStart_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (capStart cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold capStart; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- An end cap adds at most `pen.polyCap` edges. -/
theorem capEnd_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (capEnd cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold capEnd; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- A dot adds at most `pen.polyCap` edges. -/
theorem dot_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (dot cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold dot; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- A join adds at most `pen.polyCap` edges. -/
theorem join_size (jn : LineJoin) (dm : Int) (pen : Pen) (es : Array Edge) (g1 g2 : SegG) :
    (join jn dm pen es g1 g2).size ≤ es.size + pen.polyCap := by
  unfold join
  dsimp only
  repeat' split
  all_goals first | exact emit_size _ _ _ | omega

/-- The end of a dash adds at most `3·pen.polyCap` edges. -/
theorem dashEnd_size (line : LineStyle) (pen : Pen) (es : Array Edge) (g : SegG) (d : DashSt) :
    (dashEnd line pen es g d).size ≤ es.size + 3 * pen.polyCap := by
  unfold dashEnd
  split
  · have := dot_size line.cap pen es g (.ofPt (along g d.s)); omega
  · dsimp only
    have h1 : (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es).size ≤
        es.size + pen.polyCap := by
      split
      · exact capStart_size _ _ _ _ _
      · omega
    have h2 := emit_size pen (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es)
      (quadPts g (.ofPt (along g d.s)) (.ofPt (along g (d.s + d.rem))))
    have h3 := capEnd_size line.cap pen
      (emit pen (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es)
        (quadPts g (.ofPt (along g d.s)) (.ofPt (along g (d.s + d.rem))))) g (.ofPt (along g (d.s + d.rem)))
    omega

/-- A dash running through a vertex adds at most `3·pen.polyCap` edges. -/
theorem dashThrough_size (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (es : Array Edge) (g : SegG) (d : DashSt) :
    (dashThrough line dm pen segs es g d).size ≤ es.size + 3 * pen.polyCap := by
  unfold dashThrough
  dsimp only
  generalize hE1 : (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es) = e1
  have h1 : e1.size ≤ es.size + pen.polyCap := by
    rw [← hE1]; split
    · exact capStart_size _ _ _ _ _
    · omega
  generalize hE2 : emit pen e1 (quadPts g (.ofPt (along g d.s)) (.ofFPt g.q)) = e2
  have h2 : e2.size ≤ e1.size + pen.polyCap := by rw [← hE2]; exact emit_size _ _ _
  split
  · have := join_size line.join dm pen e2 g (by assumption); omega
  · have := capEnd_size line.cap pen e2 g (.ofFPt g.q); omega

/-- **Dash walk bound.** Each fuel step adds at most `3·pen.polyCap` edges. -/
theorem dashLoop_size (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge),
    (dashLoop line dm pen segs arr fuel d es).size ≤ es.size + 3 * pen.polyCap * fuel
  | 0, _, es => by simp [dashLoop]
  | fuel + 1, d, es => by
    simp only [dashLoop]
    split
    · omega
    · rename_i g _
      split
      · generalize hE : (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1
        have h1 : e1.size ≤ es.size + 3 * pen.polyCap := by
          rw [← hE]; split
          · exact dashEnd_size _ _ _ _ _
          · omega
        refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ e1) ?_
        rw [Nat.mul_succ]; omega
      · split
        · refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ es) ?_
          rw [Nat.mul_succ]; omega
        · generalize hE : (if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es) = e1
          have h1 : e1.size ≤ es.size + 3 * pen.polyCap := by
            rw [← hE]; split
            · exact dashThrough_size _ _ _ _ _ _ _
            · omega
          refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ e1) ?_
          rw [Nat.mul_succ]; omega

private theorem solid_fold (jn : LineJoin) (dm : Int) (pen : Pen) : ∀ (l : List SegG)
    (es : Array Edge) (o : Option SegG),
    (l.foldl (fun (acc : Array Edge × Option SegG) g =>
      (emit pen (match acc.2 with
        | none => acc.1
        | some g0 => join jn dm pen acc.1 g0 g) (quadPts g (.ofFPt g.p) (.ofFPt g.q)), some g))
      (es, o)).1.size ≤
      es.size + 2 * pen.polyCap * l.length
  | [], es, o => by simp
  | g :: rest, es, o => by
    simp only [List.foldl_cons, List.length_cons]
    generalize hE : (match o with
      | none => es
      | some g0 => join jn dm pen es g0 g) = e1
    have h1 : e1.size ≤ es.size + pen.polyCap := by
      rw [← hE]; split
      · omega
      · exact join_size _ _ _ _ _ _
    have h2 := emit_size pen e1 (quadPts g (.ofFPt g.p) (.ofFPt g.q))
    have h3 := solid_fold jn dm pen rest (emit pen e1 (quadPts g (.ofFPt g.p) (.ofFPt g.q))) (some g)
    rw [Nat.mul_succ]; omega

/-- A solid subpath of `k` chords adds at most `pen.polyCap·(2k + 2)` edges. -/
theorem solidSub_size (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) :
    (solidSub line dm pen segs closed es).size ≤ es.size + pen.polyCap * (2 * segs.size + 2) := by
  unfold solidSub
  dsimp only
  have h0 := solid_fold line.join dm pen segs.toList es none
  rw [Array.foldl_toList, Array.length_toList] at h0
  generalize segs.foldl _ (es, none) = r at h0
  have e : pen.polyCap * (2 * segs.size + 2) = 2 * pen.polyCap * segs.size + 2 * pen.polyCap := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm pen.polyCap 2]
  split
  · next g0 gl _ _ =>
    split
    · have := join_size line.join dm pen r.1 gl g0; omega
    · have h1 := capStart_size line.cap pen r.1 g0 (.ofFPt g0.p)
      have h2 := capEnd_size line.cap pen (capStart line.cap pen r.1 g0 (.ofFPt g0.p)) gl (.ofFPt gl.q)
      omega
  · omega

/-- One subpath adds at most `3·pen.polyCap·(k + est + 1)` edges (`k` chords, dash budget
`est`). -/
theorem strokeSub_size (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (est : Nat)
    (es : Array Edge) :
    (strokeSub line dm pen dash segs sub est es).size ≤
      es.size + 3 * pen.polyCap * (segs.size + est + 1) := by
  unfold strokeSub
  have hp : pen.polyCap ≤ 3 * pen.polyCap * (segs.size + est + 1) := by
    have : 3 * pen.polyCap * 1 ≤ 3 * pen.polyCap * (segs.size + est + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  split
  · split
    · split
      · exact Nat.le_trans (dot_size _ _ _ _ _) (by omega)
      · omega
    · omega
  · split
    · have := solidSub_size line dm pen segs sub.closed es
      have : pen.polyCap * (2 * segs.size + 2) ≤ 3 * pen.polyCap * (segs.size + est + 1) := by
        rw [Nat.mul_comm 3 pen.polyCap, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    · exact dashLoop_size line dm pen segs _ _ _ _

/-- The cost measure of a list of planned subpaths: `Σ (k + est + 1)`. -/
def planCost (l : List (Array SegG × Sub × Nat)) : Nat :=
  (l.map fun x => x.1.size + x.2.2 + 1).sum

/-- All subpaths: at most `3·pen.polyCap·planCost` edges. -/
theorem strokeSubs_size (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    ∀ (l : List (Array SegG × Sub × Nat)) (es : Array Edge),
    (strokeSubs line dm pen dash l es).size ≤ es.size + 3 * pen.polyCap * planCost l
  | [], es => by simp [strokeSubs, planCost]
  | (segs, sub, est) :: rest, es => by
    simp only [strokeSubs, planCost, List.map_cons, List.sum_cons]
    have h1 := strokeSub_size line dm pen dash segs sub est es
    have h2 := strokeSubs_size line dm pen dash rest (strokeSub line dm pen dash segs sub est es)
    simp only [planCost] at h2
    rw [Nat.mul_add]; omega

private theorem mkSegs_fold (pen : Pen) (metric : Metric) : ∀ (l : List (FPt × Bool))
    (acc : Array SegG × FPt × Bool),
    (l.foldl (fun (acc : Array SegG × FPt × Bool) (q : FPt × Bool) =>
      if q.1 = acc.2.1 then acc else (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q))
      acc).1.size ≤ acc.1.size + l.length
  | [], acc => by simp
  | q :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := mkSegs_fold pen metric rest acc; omega
    · have := mkSegs_fold pen metric rest (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q)
      simp only [Array.size_push] at this; omega

/-- A subpath of `n` points has at most `n` chords. -/
theorem mkSegs_size (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) :
    (mkSegs pen metric pts).size ≤ pts.size := by
  unfold mkSegs
  split
  · simp
  · next p0 s0 _ =>
    rw [← Array.foldl_toList]
    have := mkSegs_fold pen metric pts.toList (#[], p0, s0)
    simp only [Array.length_toList, List.size_toArray, List.length_nil] at this
    simpa using this

/-- Total number of flattened points of a list of subpaths. -/
def ptCount (l : List Sub) : Nat := (l.map fun s => s.pts.size).sum

private theorem planCost_le (pen : Pen) (metric : Metric) (f : Array SegG × Sub → Nat) :
    ∀ l : List Sub,
    planCost ((l.map fun s => (mkSegs pen metric s.pts, s)).map fun x => (x.1, x.2, f x)) ≤
      ptCount l + (l.map fun s => f (mkSegs pen metric s.pts, s)).sum + l.length
  | [] => by simp [planCost, ptCount]
  | s :: rest => by
    have ih := planCost_le pen metric f rest
    have h := mkSegs_size pen metric s.pts
    simp only [planCost, ptCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem sum_ests (pen : Pen) (metric : Metric) (f : Array SegG × Sub → Nat)
    (l : List Sub) :
    (((l.map fun s => (mkSegs pen metric s.pts, s)).map
      fun x => (x.1, x.2, f x)).map (·.2.2)).sum =
      (l.map fun s => f (mkSegs pen metric s.pts, s)).sum := by
  induction l with
  | nil => simp
  | cons s rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]

/-- **S3 work bound for stroking (flattened form).** For the subpaths `subs` of a device
path, the stroke has at most `3·pen.polyCap·(P + cfg.maxDashSteps + S)` edges, with `P` the
number of flattened points and `S` the number of subpaths. -/
theorem strokeDPath_size_le (cfg : Config) (geo : Geo) (line : LineStyle) (p : DPath) :
    (strokeDPath cfg geo line p).size ≤
      3 * geo.pen.polyCap * (ptCount (subpaths cfg p).toList + cfg.maxDashSteps +
        (subpaths cfg p).toList.length) := by
  unfold strokeDPath
  dsimp only
  generalize (subpaths cfg p).toList = subs
  have hz : (subs.map fun (_ : Sub) => (0 : Nat)).sum = 0 := by
    induction subs with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]
  have hsolid := planCost_le geo.pen geo.metric (fun _ => 0) subs
  rw [hz] at hsolid
  have hmono : ∀ c, c ≤ ptCount subs + subs.length →
      3 * geo.pen.polyCap * c ≤
        3 * geo.pen.polyCap * (ptCount subs + cfg.maxDashSteps + subs.length) :=
    fun c hc => Nat.mul_le_mul_left _ (by omega)
  split
  · have := strokeSubs_size line (dminOf (miterOf line)) geo.pen none
      ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
    have := hmono _ (by omega)
    simp only [List.size_toArray, List.length_nil] at *
    omega
  · rename_i dp _
    split
    · rename_i hb
      have hd := planCost_le geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      have hs := sum_ests geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      rw [hs] at hb
      have := strokeSubs_size line (dminOf (miterOf line)) geo.pen (some dp)
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
          fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)) #[]
      have := Nat.mul_le_mul_left (3 * geo.pen.polyCap)
        (show planCost ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
          fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)) ≤
            ptCount subs + cfg.maxDashSteps + subs.length by omega)
      simp only [List.size_toArray, List.length_nil] at *
      omega
    · have := strokeSubs_size line (dminOf (miterOf line)) geo.pen none
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
      have := hmono _ (by omega)
      simp only [List.size_toArray, List.length_nil] at *
      omega

private theorem cubicPts_size (n : Nat) (p0 p1 p2 p3 : FPt) : ∀ (fuel k : Nat)
    (acc : Array (FPt × Bool)), (cubicPts n p0 p1 p2 p3 fuel k acc).size ≤ acc.size + fuel
  | 0, _, _ => by simp [cubicPts]
  | fuel + 1, k, acc => by
    simp only [cubicPts]
    have := cubicPts_size n p0 p1 p2 p3 fuel (k + 1)
      (acc.push (if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)))
    simp only [Array.size_push] at this
    omega

private theorem ptCount_push (a : Array Sub) (x : Sub) :
    ptCount (a.push x).toList = ptCount a.toList + x.pts.size := by
  simp [ptCount, Array.toList_push, List.map_append, List.sum_append]

/-- The size measure of a subpath construction state: all points so far. -/
private def pMeasure (st : PState) : Nat := ptCount st.done.toList + st.cur.pts.size

private theorem pSeg_measure (cfg : Config) (st : PState) (sg : DSeg) :
    pMeasure (pSeg cfg st sg) ≤ pMeasure st + max 2 cfg.segCap ∧
      (pSeg cfg st sg).done.size ≤ st.done.size + 1 := by
  have hc : 2 ≤ max 2 cfg.segCap := Nat.le_max_left _ _
  have hc' : cfg.segCap ≤ max 2 cfg.segCap := Nat.le_max_right _ _
  cases sg with
  | moveTo p =>
    simp only [pSeg, pMeasure, ptCount_push, Array.size_push]
    simp; omega
  | lineTo p => simp only [pSeg, pMeasure, Array.size_push]; omega
  | curveTo c1 c2 q =>
    simp only [pSeg, pMeasure]
    have h1 := cubicPts_size (segCount cfg.segCap (flatness st.last c1 c2 q) cfg.tol) st.last
      c1 c2 q (segCount cfg.segCap (flatness st.last c1 c2 q) cfg.tol) 1 st.cur.pts
    have h2 := (segCount_spec cfg.segCap (flatness st.last c1 c2 q) cfg.tol
      cfg.one_le_segCap).2.1
    omega
  | closePath =>
    simp only [pSeg, pMeasure, ptCount_push, Array.size_push]
    simp; omega

private theorem pFold_measure (cfg : Config) : ∀ (l : List DSeg) (st : PState),
    pMeasure (l.foldl (pSeg cfg) st) ≤ pMeasure st + max 2 cfg.segCap * l.length ∧
      (l.foldl (pSeg cfg) st).done.size ≤ st.done.size + l.length
  | [], st => by simp
  | sg :: rest, st => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := pFold_measure cfg rest (pSeg cfg st sg)
    have h2 := pSeg_measure cfg st sg
    rw [Nat.mul_succ]; omega

/-- **Flattened size.** A device path of `n` segments flattens to at most
`max 2 cfg.segCap · n` points in at most `n + 1` subpaths (`cfg.segCap` chords per curve; a
`closePath` adds 2 points). -/
theorem subpaths_bound (cfg : Config) (p : DPath) :
    ptCount (subpaths cfg p).toList ≤ max 2 cfg.segCap * p.size ∧
      (subpaths cfg p).toList.length ≤ p.size + 1 := by
  simp only [subpaths]
  rw [← Array.foldl_toList]
  have h := pFold_measure cfg p.toList {}
  have h0 : pMeasure ({} : PState) = 0 := by simp [pMeasure, ptCount]
  simp only [Array.length_toList] at h
  constructor
  · rw [ptCount_push]
    simp only [pMeasure] at h h0
    omega
  · simp only [Array.length_toList, Array.size_push]
    have h3 := h.2
    simp only [List.size_toArray, List.length_nil] at h3
    omega

/-- **S3 work bound for stroking.** The stroke of a page-space path of `n` segments has at
most `3·polyCap·(max 2 segCap·n + maxDashSteps + n + 1)` edges (all caps from `cfg`, i.e.
`Limits.arcSegCap`, `Limits.curveSegCap`, `Limits.maxDashSteps`), whatever the style, CTM,
view or dash pattern. (The fill of these edges is then bounded by
`Fill.fillEdgesCounted_steps_le`.) -/
theorem strokeEdges_size_le (view : Aff) (path : Content.Path) (style : Content.StrokeStyle)
    (cfg : Config) :
    (strokeEdges view path style cfg).size ≤
      3 * cfg.polyCap * (max 2 cfg.segCap * path.segs.size + cfg.maxDashSteps +
        path.segs.size + 1) := by
  unfold strokeEdges
  have h1 := strokeDPath_size_le cfg
    (Geo.make (userToSub view style.ctm) (Fixed.toRat style.line.width) cfg) style.line
    (ofContentPath view path cfg)
  rw [Geo.make_polyCap] at h1
  have h2 := subpaths_bound cfg (ofContentPath view path cfg)
  have hs : (ofContentPath view path cfg).size = path.segs.size := by simp [ofContentPath]
  rw [hs] at h2
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  omega

/-! ## 9b. Building the outline within a work allowance (task 13.54)

`strokeDPath` builds the whole outline before anything looks at it; the caller's fill
(`Clip.strokeFill`, task 13.46) is measured against the render work allowance only afterwards.
One stroked glyph run of 250,000 overlapping 700-pt glyphs held about 11 GB of outline edges
before the page stopped. `strokeDPathC` builds **the same outline in the same order** but
charges every edge as it is built and stops as soon as the charge exceeds the remaining room.
An edge is charged `S · max 1 rows` (`edgeCharge`): `rows` is the number of pixel rows of the
window on which the fill has the edge active (`⌊y0/256⌋ ≤ r < ⌈y1/256⌉`, as `Fill.fastSteps`
counts them), and an edge on no row of the window still costs one, since holding it costs
memory. The charge is updated after every chord of a solid subpath, every dash step, and the
end (caps, closing join or dot) of every subpath. Each of these adds at most `3·polyCap` edges.
So:

* `strokeDPathC_eq`: when the construction does not stop, the edges are exactly `strokeDPath`'s;
* `strokeDPathC_held_le`: the edges held at the stop (or at the end) satisfy
  `S · held ≤ room + S · 3·polyCap`, that is at most `room / S + 3·polyCap` edges
  (`strokeDPathC_held_le'`), whatever the path.

A solid path is flattened and its chords made one subpath at a time, as the path is walked
(`streamC`, `streamC_subpaths`). Before, every subpath was flattened (`subpaths`) and given its
chords (`mkSegs`) first. `strokeDPathC` itself still does both first for a dashed path, because it
needs every subpath's dash estimate. Since task 13.56 a solid subpath is not collected either:
`streamS` (below) makes and strokes each chord as its point arrives; since task 13.58 the compiled
code streams dashed paths as well (`streamD`, after a first pass for the estimates).

**Sharing.** The loops carry the edge count `n` next to the edges and never read the size of an
array after handing it to the next step: the compiler moves such a read to its use, after the
step, so the array was still referenced while the step pushed to it, and every push copied the
whole array (a first version took minutes on 32,000 glyphs). -/

/-- What a checked stroke may spend: the remaining room, the sample rows per pixel `S`, and the
window's pixel rows `[wy0, wy1)`. -/
structure Budget where
  /-- Remaining render work allowance. -/
  room : Nat
  /-- Sample rows per pixel (`Config.samples`). -/
  S : Nat
  /-- Top pixel row of the window. -/
  wy0 : Int
  /-- Bottom pixel row of the window (exclusive). -/
  wy1 : Int

/-- The budget of a stroke filled over the window `win` within `room`. -/
def Budget.ofWin (cfg : Config) (room : Nat) (win : IRect) : Budget :=
  ⟨room, cfg.samples, win.y0, win.y1⟩

/-- The charge of one outline edge: `S · max 1 rows` (see above). -/
@[inline] def edgeCharge (b : Budget) (e : Edge) : Nat :=
  b.S * max 1 (min ((e.y1 + 255) / 256) b.wy1 - max (e.y0 / 256) b.wy0).toNat

/-- `acc` plus the charges of the edges `es[i …]` (at most `fuel` of them). -/
def chargeFrom (b : Budget) (es : Array Edge) : (fuel i acc : Nat) → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < es.size then chargeFrom b es fuel (i + 1) (acc + edgeCharge b es[i]) else acc

/-- Every edge is charged at least `S`. -/
private theorem chargeFrom_ge (b : Budget) (es : Array Edge) :
    ∀ fuel i acc, acc + b.S * min fuel (es.size - i) ≤ chargeFrom b es fuel i acc
  | 0, i, acc => by simp [chargeFrom]
  | fuel + 1, i, acc => by
    simp only [chargeFrom]
    split
    · rename_i h
      have ih := chargeFrom_ge b es fuel (i + 1) (acc + edgeCharge b es[i])
      have hc : b.S ≤ edgeCharge b es[i] := Nat.le_mul_of_pos_right _ (by omega)
      have hm : min (fuel + 1) (es.size - i) = min fuel (es.size - (i + 1)) + 1 := by omega
      rw [hm, Nat.mul_add, Nat.mul_one]
      omega
    · have hm : min (fuel + 1) (es.size - i) = 0 := by omega
      rw [hm, Nat.mul_zero]
      omega

/-- A checked outline under construction: its edges, their number, their charge so far, and
whether the charge exceeded the room (the construction stopped). -/
structure Chk where
  /-- Edges so far. -/
  es : Array Edge
  /-- `es.size`, read when the state was made (see the section doc). -/
  n : Nat
  /-- Their charge (at least `S` per edge). -/
  est : Nat
  /-- Stopped: the charge exceeded the room. -/
  stop : Bool

/-- Charge the edges `es'[n …]` added since the last check (`n` edges then, charged `est`): the
new state, stopped when the charge exceeds the room. -/
@[inline] def Budget.step (b : Budget) (est n : Nat) (es' : Array Edge) : Chk :=
  let m := es'.size
  let est' := chargeFrom b es' (m - n) n est
  ⟨es', m, est', decide (b.room < est')⟩

/-- The invariant of a checked outline whose steps add at most `K` edges each: the count is the
size; the charge covers `S` per edge; while it runs the charge is within the room; once stopped,
`S · edges ≤ room + S · K`. -/
def Chk.Ok (b : Budget) (K : Nat) (c : Chk) : Prop :=
  c.n = c.es.size ∧ b.S * c.es.size ≤ c.est ∧ (c.stop = false → c.est ≤ b.room) ∧
    (c.stop = true → b.S * c.es.size ≤ b.room + b.S * K)

/-- A step of at most `K` edges from a running state keeps the invariant. -/
theorem Budget.step_ok (b : Budget) (K est n : Nat) (es' : Array Edge)
    (h0 : b.S * n ≤ est) (h1 : est ≤ b.room) (hs : es'.size ≤ n + K) :
    (b.step est n es').Ok b K := by
  have hc := chargeFrom_ge b es' (es'.size - n) n est
  rw [Nat.min_self] at hc
  have hm : b.S * es'.size ≤ b.S * n + b.S * (es'.size - n) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hk : b.S * es'.size ≤ b.S * n + b.S * K := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hs
  unfold Budget.step Chk.Ok
  dsimp only
  generalize chargeFrom b es' (es'.size - n) n est = E at *
  refine ⟨rfl, by omega, fun h => ?_, fun _ => by omega⟩
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  exact h

/-- A finished (not stopped) state within the room satisfies the invariant. -/
theorem Chk.ok_run (b : Budget) (K : Nat) (es : Array Edge) (n est : Nat) (hn : n = es.size)
    (h0 : b.S * es.size ≤ est) (h1 : est ≤ b.room) : (Chk.mk es n est false).Ok b K :=
  ⟨hn, h0, fun _ => h1, fun h => nomatch h⟩

/-- One chord of a solid subpath: the step of `solidSub`'s fold (the join to the previous
chord, then the chord's parallelogram). -/
def solidStep (jn : LineJoin) (dm : Int) (pen : Pen) (acc : Array Edge × Option SegG)
    (g : SegG) : Array Edge × Option SegG :=
  (emit pen (match acc.2 with
    | none => acc.1
    | some g0 => join jn dm pen acc.1 g0 g) (quadPts g (.ofFPt g.p) (.ofFPt g.q)), some g)

/-- A chord adds at most `2·pen.polyCap` edges. -/
theorem solidStep_size (jn : LineJoin) (dm : Int) (pen : Pen) (acc : Array Edge × Option SegG)
    (g : SegG) : (solidStep jn dm pen acc g).1.size ≤ acc.1.size + 2 * pen.polyCap := by
  unfold solidStep
  dsimp only
  generalize hE : (match acc.2 with
    | none => acc.1
    | some g0 => join jn dm pen acc.1 g0 g) = e1
  have h1 : e1.size ≤ acc.1.size + pen.polyCap := by
    rw [← hE]; split
    · omega
    · exact join_size _ _ _ _ _ _
  have h2 := emit_size pen e1 (quadPts g (.ofFPt g.p) (.ofFPt g.q))
  omega

/-- The end of a solid subpath: the closing join, or the two caps (the tail of `solidSub`). -/
def solidEnd (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (closed : Bool)
    (es : Array Edge) : Array Edge :=
  match segs[0]?, segs.back? with
  | some g0, some gl =>
    if closed then join line.join dm pen es gl g0
    else capEnd line.cap pen (capStart line.cap pen es g0 (.ofFPt g0.p)) gl (.ofFPt gl.q)
  | _, _ => es

/-- The end of a solid subpath adds at most `2·pen.polyCap` edges. -/
theorem solidEnd_size (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) :
    (solidEnd line dm pen segs closed es).size ≤ es.size + 2 * pen.polyCap := by
  unfold solidEnd
  split
  · next g0 gl _ _ =>
    split
    · have := join_size line.join dm pen es gl g0; omega
    · have h1 := capStart_size line.cap pen es g0 (.ofFPt g0.p)
      have h2 := capEnd_size line.cap pen (capStart line.cap pen es g0 (.ofFPt g0.p)) gl
        (.ofFPt gl.q)
      omega
  · omega

/-- `solidSub` is its fold of `solidStep` followed by `solidEnd`. -/
theorem solidSub_eq_end (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) :
    solidSub line dm pen segs closed es =
      solidEnd line dm pen segs closed
        (segs.toList.foldl (solidStep line.join dm pen) (es, none)).1 := by
  unfold solidSub solidEnd
  rw [Array.foldl_toList]
  rfl

/-- `solidSub`'s fold over the chords `l`, checked after every chord (`Budget.step`; `n` is the
number of edges in `acc`): the checked edges and the last chord. -/
def solidFoldC (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) :
    List SegG → Array Edge × Option SegG → Nat → Nat → Chk × Option SegG
  | [], acc, n, est => (⟨acc.1, n, est, false⟩, acc.2)
  | g :: rest, acc, n, est =>
    let acc' := solidStep jn dm pen acc g
    let c := b.step est n acc'.1
    if c.stop then (c, acc'.2) else solidFoldC b jn dm pen rest acc' c.n c.est

/-- Not stopped: the checked fold is the plain fold. -/
theorem solidFoldC_eq (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) :
    ∀ (l : List SegG) (acc : Array Edge × Option SegG) (n est : Nat),
    (solidFoldC b jn dm pen l acc n est).1.stop = false →
      ((solidFoldC b jn dm pen l acc n est).1.es, (solidFoldC b jn dm pen l acc n est).2) =
        l.foldl (solidStep jn dm pen) acc
  | [], acc, n, est, _ => rfl
  | g :: rest, acc, n, est, h => by
    simp only [solidFoldC, List.foldl_cons] at h ⊢
    by_cases hs : (b.step est n (solidStep jn dm pen acc g).1).stop = true
    · simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact solidFoldC_eq b jn dm pen rest _ _ _ h

/-- The checked fold keeps the invariant (each chord adds at most `2·pen.polyCap` edges). -/
theorem solidFoldC_ok (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (K : Nat)
    (hK : 2 * pen.polyCap ≤ K) :
    ∀ (l : List SegG) (acc : Array Edge × Option SegG) (n est : Nat), n = acc.1.size →
    b.S * acc.1.size ≤ est → est ≤ b.room → (solidFoldC b jn dm pen l acc n est).1.Ok b K
  | [], acc, n, est, hn, h0, h1 => Chk.ok_run b K acc.1 n est hn h0 h1
  | g :: rest, acc, n, est, hn, h0, h1 => by
    subst hn
    have hs := solidStep_size jn dm pen acc g
    have hok := b.step_ok K est acc.1.size (solidStep jn dm pen acc g).1 h0 h1 (by omega)
    simp only [solidFoldC]
    split
    · exact hok
    · rename_i hst
      exact solidFoldC_ok b jn dm pen K hK rest _ _ _ hok.1 hok.2.1
        (hok.2.2.1 (by simpa using hst))

/-- `solidSub`, checked after every chord and after the end (`solidEnd`). -/
def solidSubC (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) (n est : Nat) : Chk :=
  let r := solidFoldC b line.join dm pen segs.toList (es, none) n est
  if r.1.stop then r.1 else b.step r.1.est r.1.n (solidEnd line dm pen segs closed r.1.es)

/-- Not stopped: `solidSubC` gives `solidSub`'s edges. -/
theorem solidSubC_eq (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) (n est : Nat)
    (h : (solidSubC b line dm pen segs closed es n est).stop = false) :
    (solidSubC b line dm pen segs closed es n est).es = solidSub line dm pen segs closed es := by
  rw [solidSub_eq_end]
  unfold solidSubC at h ⊢
  dsimp only at h ⊢
  by_cases hs : (solidFoldC b line.join dm pen segs.toList (es, none) n est).1.stop = true
  · simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have he := solidFoldC_eq b line.join dm pen segs.toList (es, none) n est (by simpa using hs)
    rw [← he]
    rfl

/-- `solidSubC` keeps the invariant. -/
theorem solidSubC_ok (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) (n est : Nat) (K : Nat) (hK : 2 * pen.polyCap ≤ K)
    (hn : n = es.size) (h0 : b.S * es.size ≤ est) (h1 : est ≤ b.room) :
    (solidSubC b line dm pen segs closed es n est).Ok b K := by
  have hok := solidFoldC_ok b line.join dm pen K hK segs.toList (es, none) n est hn h0 h1
  unfold solidSubC
  dsimp only
  split
  · exact hok
  · rename_i hst
    have := solidEnd_size line dm pen segs closed
      (solidFoldC b line.join dm pen segs.toList (es, none) n est).1.es
    rw [hok.1]
    exact b.step_ok K _ _ _ hok.2.1 (hok.2.2.1 (by simpa using hst)) (by omega)

/-- `dashLoop`, checked after every step that draws (`Budget.step`; `n` is `es.size`). -/
def dashLoopC (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : Nat → DashSt → Array Edge → Nat → Nat → Chk
  | 0, _, es, n, est => ⟨es, n, est, false⟩
  | fuel + 1, d, es, n, est =>
    match segs[d.i]? with
    | none => ⟨es, n, est, false⟩
    | some g =>
      let left := g.len - d.s
      if d.rem ≤ left then
        let es' := if d.idx % 2 = 0 then dashEnd line pen es g d else es
        let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
        let c := b.step est n es'
        if c.stop then c else
        dashLoopC b line dm pen segs arr fuel
          { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true } es'
          c.n c.est
      else if left ≤ 0 then
        dashLoopC b line dm pen segs arr fuel { d with i := d.i + 1, s := 0 } es n est
      else
        let es' := if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es
        let c := b.step est n es'
        if c.stop then c else
        dashLoopC b line dm pen segs arr fuel
          { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false } es' c.n c.est

/-- Not stopped: `dashLoopC` gives `dashLoop`'s edges. -/
theorem dashLoopC_eq (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (n est : Nat),
    (dashLoopC b line dm pen segs arr fuel d es n est).stop = false →
      (dashLoopC b line dm pen segs arr fuel d es n est).es =
        dashLoop line dm pen segs arr fuel d es
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, d, es, n, est, h => by
    simp only [dashLoopC, dashLoop] at h ⊢
    cases hg : segs[d.i]? with
    | none => simp only [hg] at h ⊢
    | some g =>
      simp only [hg] at h ⊢
      by_cases h1 : d.rem ≤ g.len - d.s
      · simp only [h1, ↓reduceIte] at h ⊢
        generalize (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1 at h ⊢
        by_cases hs : (b.step est n e1).stop = true
        · simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact dashLoopC_eq b line dm pen segs arr fuel _ _ _ _ h
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases h2 : g.len - d.s ≤ 0
        · simp only [h2, ↓reduceIte] at h ⊢
          exact dashLoopC_eq b line dm pen segs arr fuel _ _ _ _ h
        · simp only [h2, ↓reduceIte] at h ⊢
          generalize (if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es) = e1 at h ⊢
          by_cases hs : (b.step est n e1).stop = true
          · simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact dashLoopC_eq b line dm pen segs arr fuel _ _ _ _ h

/-- `dashLoopC` keeps the invariant (each step adds at most `3·pen.polyCap` edges). -/
theorem dashLoopC_ok (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) (K : Nat) (hK : 3 * pen.polyCap ≤ K) :
    ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (n est : Nat), n = es.size →
    b.S * es.size ≤ est → est ≤ b.room →
      (dashLoopC b line dm pen segs arr fuel d es n est).Ok b K
  | 0, _, es, n, est, hn, h0, h1 => Chk.ok_run b K es n est hn h0 h1
  | fuel + 1, d, es, n, est, hn, h0, h1 => by
    subst hn
    simp only [dashLoopC]
    split
    · exact Chk.ok_run b K es _ est rfl h0 h1
    · rename_i g _
      split
      · generalize hE : (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1
        have hs : e1.size ≤ es.size + K := by
          rw [← hE]; split
          · have := dashEnd_size line pen es g d; omega
          · omega
        have hok := b.step_ok K est es.size e1 h0 h1 hs
        split
        · exact hok
        · rename_i hst
          exact dashLoopC_ok b line dm pen segs arr K hK fuel _ _ _ _ hok.1 hok.2.1
            (hok.2.2.1 (by simpa using hst))
      · split
        · exact dashLoopC_ok b line dm pen segs arr K hK fuel _ _ _ _ rfl h0 h1
        · generalize hE : (if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es) = e1
          have hs : e1.size ≤ es.size + K := by
            rw [← hE]; split
            · have := dashThrough_size line dm pen segs es g d; omega
            · omega
          have hok := b.step_ok K est es.size e1 h0 h1 hs
          split
          · exact hok
          · rename_i hst
            exact dashLoopC_ok b line dm pen segs arr K hK fuel _ _ _ _ hok.1 hok.2.1
              (hok.2.2.1 (by simpa using hst))

/-- The edges of a subpath without chords (the first branch of `strokeSub`): a round dot when
it was drawn and the cap is round. -/
def degenSub (line : LineStyle) (pen : Pen) (sub : Sub) (es : Array Edge) : Array Edge :=
  match sub.pts[0]?, line.cap with
  | some (p, _), .round =>
    if sub.drawn then dot .round pen es (mkSeg pen .pen p ⟨p.x + 1, p.y⟩ false) (.ofFPt p)
    else es
  | _, _ => es

/-- `strokeSub`, checked (`solidSubC`, `dashLoopC`; a subpath without chords after its dot;
`n` is `es.size`). -/
def strokeSubC (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (dest : Nat)
    (es : Array Edge) (n est : Nat) : Chk :=
  if segs.size = 0 then b.step est n (degenSub line pen sub es)
  else
    match dash with
    | none => solidSubC b line dm pen segs sub.closed es n est
    | some (arr, _, ph) =>
      let st := dashStartGo arr ph arr.size 0 0
      dashLoopC b line dm pen segs arr (segs.size + dest + 1) { idx := st.1, rem := st.2 } es
        n est

/-- Not stopped: `strokeSubC` gives `strokeSub`'s edges. -/
theorem strokeSubC_eq (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (dest : Nat)
    (es : Array Edge) (n est : Nat)
    (h : (strokeSubC b line dm pen dash segs sub dest es n est).stop = false) :
    (strokeSubC b line dm pen dash segs sub dest es n est).es =
      strokeSub line dm pen dash segs sub dest es := by
  unfold strokeSubC at h ⊢
  unfold strokeSub
  split
  · rfl
  · rename_i hz
    simp only [hz, ↓reduceIte] at h
    split
    · exact solidSubC_eq b line dm pen segs sub.closed es n est h
    · exact dashLoopC_eq b line dm pen segs _ _ _ _ _ _ h

/-- `strokeSubC` keeps the invariant with steps of `3·pen.polyCap` edges. -/
theorem strokeSubC_ok (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (dest : Nat)
    (es : Array Edge) (n est : Nat) (hn : n = es.size) (h0 : b.S * es.size ≤ est)
    (h1 : est ≤ b.room) :
    (strokeSubC b line dm pen dash segs sub dest es n est).Ok b (3 * pen.polyCap) := by
  unfold strokeSubC
  split
  · subst hn
    refine b.step_ok _ est es.size _ h0 h1 ?_
    unfold degenSub
    split
    · split
      · exact Nat.le_trans (dot_size _ _ _ _ _) (by omega)
      · omega
    · omega
  · split
    · exact solidSubC_ok b line dm pen segs sub.closed es n est _ (by omega) hn h0 h1
    · exact dashLoopC_ok b line dm pen segs _ _ (Nat.le_refl _) _ _ _ _ _ hn h0 h1

/-- `strokeSubs` over the planned subpaths `l.map f`, checked; `f` makes a subpath's chords,
so a solid path makes them one subpath at a time. -/
def strokeSubsC {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) :
    List α → Array Edge → Nat → Nat → Chk
  | [], es, n, est => ⟨es, n, est, false⟩
  | x :: rest, es, n, est =>
    let y := f x
    let c := strokeSubC b line dm pen dash y.1 y.2.1 y.2.2 es n est
    if c.stop then c else strokeSubsC b line dm pen dash f rest c.es c.n c.est

/-- Not stopped: `strokeSubsC` gives `strokeSubs`'s edges. -/
theorem strokeSubsC_eq {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) :
    ∀ (l : List α) (es : Array Edge) (n est : Nat),
    (strokeSubsC b line dm pen dash f l es n est).stop = false →
      (strokeSubsC b line dm pen dash f l es n est).es = strokeSubs line dm pen dash (l.map f) es
  | [], _, _, _, _ => rfl
  | x :: rest, es, n, est, h => by
    simp only [strokeSubsC, List.map_cons, strokeSubs] at h ⊢
    by_cases hs : (strokeSubC b line dm pen dash (f x).1 (f x).2.1 (f x).2.2 es n est).stop = true
    · simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [strokeSubsC_eq b line dm pen dash f rest _ _ _ h,
        strokeSubC_eq b line dm pen dash _ _ _ es n est (by simpa using hs)]

/-- `strokeSubsC` keeps the invariant. -/
theorem strokeSubsC_ok {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) :
    ∀ (l : List α) (es : Array Edge) (n est : Nat), n = es.size → b.S * es.size ≤ est →
      est ≤ b.room → (strokeSubsC b line dm pen dash f l es n est).Ok b (3 * pen.polyCap)
  | [], es, n, est, hn, h0, h1 => Chk.ok_run b _ es n est hn h0 h1
  | x :: rest, es, n, est, hn, h0, h1 => by
    have hok := strokeSubC_ok b line dm pen dash (f x).1 (f x).2.1 (f x).2.2 es n est hn h0 h1
    simp only [strokeSubsC]
    split
    · exact hok
    · rename_i hst
      exact strokeSubsC_ok b line dm pen dash f rest _ _ _ hok.1 hok.2.1
        (hok.2.2.1 (by simpa using hst))

/-- `strokeSubsC` over an appended list: the first part, then (unless stopped) the second. -/
theorem strokeSubsC_append {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) (l2 : List α) :
    ∀ (l1 : List α) (es : Array Edge) (n est : Nat),
    strokeSubsC b line dm pen dash f (l1 ++ l2) es n est =
      (let c := strokeSubsC b line dm pen dash f l1 es n est
       if c.stop then c else strokeSubsC b line dm pen dash f l2 c.es c.n c.est)
  | [], es, n, est => rfl
  | x :: rest, es, n, est => by
    simp only [List.cons_append, strokeSubsC]
    split
    · rfl
    · exact strokeSubsC_append b line dm pen dash f l2 rest _ _ _

/-- A path segment touches the finished subpaths only by pushing to them. -/
theorem pSeg_done (cfg : Config) (st : PState) (sg : DSeg) :
    pSeg cfg st sg = { pSeg cfg { st with done := #[] } sg with
      done := st.done ++ (pSeg cfg { st with done := #[] } sg).done } := by
  cases sg <;> simp [pSeg]

/-- The subpaths finished by a fold are the ones before it followed by those of the fold from no
finished subpaths; the rest of the state does not depend on them. -/
theorem foldl_pSeg_done (cfg : Config) : ∀ (l : List DSeg) (st : PState),
    l.foldl (pSeg cfg) st = { l.foldl (pSeg cfg) { st with done := #[] } with
      done := st.done ++ (l.foldl (pSeg cfg) { st with done := #[] }).done }
  | [], st => by simp
  | sg :: rest, st => by
    simp only [List.foldl_cons]
    rw [pSeg_done cfg st sg, foldl_pSeg_done cfg rest, foldl_pSeg_done cfg rest
      (pSeg cfg { st with done := #[] } sg)]
    simp [Array.append_assoc]

/-- **Solid strokes, streamed**: the subpaths of the device path (`l`, its segments) are made as
the path is walked (`pSeg`) and each is stroked (`strokeSubsC`) as soon as it is finished, so
the flattened points of the whole path are never held at once. Same result as stroking
`subpaths` (`streamC_subpaths`). -/
def streamC (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : Sub → Array SegG × Sub × Nat) :
    List DSeg → PState → Array Edge → Nat → Nat → Chk
  | [], st, es, n, est => strokeSubsC b line dm pen dash f (st.done.toList ++ [st.cur]) es n est
  | sg :: rest, st, es, n, est =>
    let st' := pSeg cfg st sg
    let c := strokeSubsC b line dm pen dash f st'.done.toList es n est
    if c.stop then c
    else streamC cfg b line dm pen dash f rest { st' with done := #[] } c.es c.n c.est

/-- `streamC` strokes the subpaths of the fold, finished ones then the current one. -/
theorem streamC_eq (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : Sub → Array SegG × Sub × Nat) :
    ∀ (l : List DSeg) (st : PState) (es : Array Edge) (n est : Nat),
    streamC cfg b line dm pen dash f l st es n est =
      strokeSubsC b line dm pen dash f
        ((l.foldl (pSeg cfg) st).done.toList ++ [(l.foldl (pSeg cfg) st).cur]) es n est
  | [], st, es, n, est => rfl
  | sg :: rest, st, es, n, est => by
    simp only [streamC, List.foldl_cons]
    rw [foldl_pSeg_done cfg rest (pSeg cfg st sg)]
    simp only [Array.toList_append, List.append_assoc]
    rw [strokeSubsC_append]
    dsimp only
    split
    · rfl
    · exact streamC_eq cfg b line dm pen dash f rest _ _ _ _

/-- Streaming a path's segments from the empty state strokes its `subpaths`. -/
theorem streamC_subpaths (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : Sub → Array SegG × Sub × Nat) (p : DPath)
    (es : Array Edge) (n est : Nat) :
    streamC cfg b line dm pen dash f p.toList {} es n est =
      strokeSubsC b line dm pen dash f (subpaths cfg p).toList es n est := by
  rw [streamC_eq]
  unfold subpaths
  rw [Array.toList_push, Array.foldl_toList]

/-- **Stroke a device path within a budget** (task 13.54): `strokeDPath`'s outline, built in the
same order, every edge charged as it is built (`edgeCharge`); the construction stops once the
charge exceeds `b.room` (`Chk.stop`). -/
def strokeDPathC (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle) (p : DPath) : Chk :=
  let dm := dminOf (miterOf line)
  let dash := match geo.metric with
    | .none => none
    | _ => dashSetup line.dash
  match dash with
  | none =>
    streamC cfg b line dm geo.pen none (fun s => (mkSegs geo.pen geo.metric s.pts, s, 0))
      p.toList {} #[] 0 0
  | some dp =>
    let subs := (subpaths cfg p).toList
    let sg := subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubsC b line dm geo.pen (some dp) id ests #[] 0 0
    else strokeSubsC b line dm geo.pen none id (sg.map fun x => (x.1, x.2, 0)) #[] 0 0

/-- **Same outline when not stopped**: a checked stroke that runs to the end has exactly
`strokeDPath`'s edges. -/
theorem strokeDPathC_eq (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle) (p : DPath)
    (h : (strokeDPathC cfg b geo line p).stop = false) :
    (strokeDPathC cfg b geo line p).es = strokeDPath cfg geo line p := by
  unfold strokeDPathC at h ⊢
  unfold strokeDPath
  dsimp only at h ⊢
  simp only [streamC_subpaths] at h ⊢
  generalize (subpaths cfg p).toList = subs at h ⊢
  have hsolid : ∀ mt : Metric, ((subs.map fun s => (mkSegs geo.pen mt s.pts, s)).map
      fun x => (x.1, x.2, 0)) = subs.map fun s => (mkSegs geo.pen mt s.pts, s, 0) := by
    intro mt; rw [List.map_map]; rfl
  cases hm : geo.metric <;> simp only [hm] at h ⊢
  rotate_left 2
  · rw [hsolid]
    exact strokeSubsC_eq b line _ geo.pen none _ subs #[] 0 0 h
  all_goals
    cases hd : dashSetup line.dash <;> simp only [hd] at h ⊢
    · rw [hsolid]
      exact strokeSubsC_eq b line _ geo.pen none _ subs #[] 0 0 h
    · split
      · rename_i hb
        simp only [hb, ↓reduceIte] at h
        have := strokeSubsC_eq b line _ geo.pen _ id _ #[] 0 0 h
        rw [List.map_id] at this
        exact this
      · rename_i hb
        simp only [hb, ↓reduceIte] at h
        have := strokeSubsC_eq b line _ geo.pen none id _ #[] 0 0 h
        rw [List.map_id] at this
        exact this

/-- The checked stroke keeps the invariant with steps of `3·pen.polyCap` edges. -/
theorem strokeDPathC_ok (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle) (p : DPath) :
    (strokeDPathC cfg b geo line p).Ok b (3 * geo.pen.polyCap) := by
  have h0 : b.S * (#[] : Array Edge).size ≤ 0 := by simp
  unfold strokeDPathC
  dsimp only
  split
  · rw [streamC_subpaths]
    exact strokeSubsC_ok b line _ geo.pen none _ _ #[] 0 0 rfl h0 (Nat.zero_le _)
  · split
    · exact strokeSubsC_ok b line _ geo.pen _ id _ #[] 0 0 rfl h0 (Nat.zero_le _)
    · exact strokeSubsC_ok b line _ geo.pen none id _ #[] 0 0 rfl h0 (Nat.zero_le _)

/-- **Held edges are bounded by the room**: whether the checked stroke stopped or not, its edges
satisfy `S · held ≤ room + S · 3·polyCap` (with `S = Config.samples ≥ 1` for `Budget.ofWin`). -/
theorem strokeDPathC_held_le (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle)
    (p : DPath) :
    b.S * (strokeDPathC cfg b geo line p).es.size ≤ b.room + b.S * (3 * geo.pen.polyCap) := by
  have h := strokeDPathC_ok cfg b geo line p
  cases hs : (strokeDPathC cfg b geo line p).stop
  · have h1 := h.2.1
    have h2 := h.2.2.1 hs
    omega
  · exact h.2.2.2 hs

/-- `Config.samples ≥ 1`. -/
theorem samples_pos (cfg : Config) : 0 < cfg.samples := by
  unfold Config.samples; omega

/-- **Held edges, counted**: a stroke checked against the window `win` and the room `room`
holds at most `room / S + 3·polyCap` edges (`S = Config.samples`). -/
theorem strokeDPathC_held_le' (cfg : Config) (room : Nat) (win : IRect) (geo : Geo)
    (line : LineStyle) (p : DPath) :
    (strokeDPathC cfg (.ofWin cfg room win) geo line p).es.size ≤
      room / cfg.samples + 3 * geo.pen.polyCap := by
  have h := strokeDPathC_held_le cfg (.ofWin cfg room win) geo line p
  have hS := samples_pos cfg
  generalize (strokeDPathC cfg (.ofWin cfg room win) geo line p).es.size = n at h ⊢
  simp only [Budget.ofWin] at h
  have h2 : cfg.samples * (n - 3 * geo.pen.polyCap) ≤ room := by
    rw [Nat.mul_sub]; omega
  have h3 := (Nat.le_div_iff_mul_le hS).2 (by rw [Nat.mul_comm]; exact h2)
  omega

/-! ### Solid strokes streamed point by point (task 13.56)

`streamC` strokes each subpath as soon as it is finished, but a subpath itself is still collected
whole first: its flattened points (`pSeg`), then all its chords (`mkSegs`), then the checked fold
over them. One subpath of a million segments (`long-stroke.pdf`) held both, about 260 MB more
than the fill of the same path, before its first edge was charged. `streamS` fuses the three: each
point is turned into its chord and that chord stroked and charged (`SolidS.push`) as the path is
walked, keeping only the first and last chord and the first and last point of the subpath
(`SolidS`), and the subpath's end (caps, closing join, or the dot of a subpath without chords)
comes from those (`SolidS.finish`). It builds the same checked outline: `streamS_eq` (against
`streamC`, from `SolidS.push_ofPts`, `SolidS.cubicS_ofPts`, `SolidS.finish_ofPts`), so
`strokeDPathS_eq` (`strokeDPathS` is `strokeDPathC`) and the `@[csimp]` lemma
`strokeDPathC_eq_strokeDPathS` make the compiler run it wherever `strokeDPathC` runs; every
theorem about `strokeDPathC` holds of it unchanged. Once stopped, a subpath's later points are
only compared with the last one (no chord is made) until the subpath ends. -/

/-- The step of `mkSegs`'s fold: the chord from the last point to `q`, unless `q` repeats it. -/
def segStep (pen : Pen) (metric : Metric) (acc : Array SegG × FPt × Bool) (q : FPt × Bool) :
    Array SegG × FPt × Bool :=
  if q.1 = acc.2.1 then acc else (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q)

/-- `mkSegs`'s fold with its last point (`(#[], 0, false)` without points). -/
def segAcc (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) : Array SegG × FPt × Bool :=
  match pts[0]? with
  | none => (#[], ⟨0, 0⟩, false)
  | some (p0, s0) => pts.foldl (segStep pen metric) (#[], p0, s0)

/-- `mkSegs` is the first component of `segAcc`. -/
theorem mkSegs_eq_segAcc (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) :
    mkSegs pen metric pts = (segAcc pen metric pts).1 := by
  unfold mkSegs segAcc
  split <;> rfl

/-- One more point: the first point starts the fold, any later one is a fold step. -/
theorem segAcc_push (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) (q : FPt × Bool) :
    segAcc pen metric (pts.push q) =
      if pts.size = 0 then (#[], q.1, q.2) else segStep pen metric (segAcc pen metric pts) q := by
  by_cases h : pts.size = 0
  · have he : pts = #[] := Array.eq_empty_of_size_eq_zero h
    subst he
    simp [segAcc, segStep]
  · simp only [h, ↓reduceIte]
    have h0 : 0 < pts.size := by omega
    obtain ⟨⟨p0, s0⟩, hp⟩ : ∃ p, pts[0]? = some p := ⟨pts[0], Array.getElem?_eq_getElem h0⟩
    have hp' : (pts.push q)[0]? = some (p0, s0) := by rw [Array.getElem?_push_lt h0, ← Array.getElem?_eq_getElem h0]; exact hp
    simp only [segAcc, hp, hp']
    exact Array.foldl_push

/-- The checked fold over appended chords: the first part, then (unless stopped) the second. -/
theorem solidFoldC_append (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (l2 : List SegG) :
    ∀ (l1 : List SegG) (acc : Array Edge × Option SegG) (n est : Nat),
    solidFoldC b jn dm pen (l1 ++ l2) acc n est =
      (let r := solidFoldC b jn dm pen l1 acc n est
       if r.1.stop then r else solidFoldC b jn dm pen l2 (r.1.es, r.2) r.1.n r.1.est)
  | [], acc, n, est => by simp [solidFoldC]
  | g :: rest, acc, n, est => by
    simp only [List.cons_append, solidFoldC]
    split
    · simp_all
    · exact solidFoldC_append b jn dm pen l2 rest _ _ _

/-- The checked fold over one chord is one checked step. -/
theorem solidFoldC_single (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (g : SegG)
    (acc : Array Edge × Option SegG) (n est : Nat) :
    solidFoldC b jn dm pen [g] acc n est =
      (b.step est n (solidStep jn dm pen acc g).1, (solidStep jn dm pen acc g).2) := by
  simp only [solidFoldC]
  split
  · rfl
  · rename_i hs
    simp only [Bool.not_eq_true] at hs
    simp only [Budget.step] at hs ⊢
    rw [hs]

/-- Not stopped, the checked fold ends on the last chord (or the one it started with). -/
theorem solidFoldC_snd (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) :
    ∀ (l : List SegG) (acc : Array Edge × Option SegG) (n est : Nat),
    (solidFoldC b jn dm pen l acc n est).1.stop = false →
      (solidFoldC b jn dm pen l acc n est).2 = (l.getLast?).or acc.2
  | [], acc, n, est, _ => by simp [solidFoldC]
  | g :: rest, acc, n, est, h => by
    simp only [solidFoldC] at h ⊢
    split
    · rename_i hs
      simp only [hs, ↓reduceIte, Bool.true_eq_false] at h
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      rw [solidFoldC_snd b jn dm pen rest _ _ _ h]
      cases rest with
      | nil => simp [solidStep]
      | cons x xs =>
        rw [List.getLast?_cons_cons]
        cases hl : (x :: xs).getLast? with
        | none => simp at hl
        | some v => rfl

/-- A solid subpath stroked as its points arrive: `solidFoldC`'s state (the checked edges and the
last chord), the first chord, the first point and the last point. -/
structure SolidS where
  /-- The checked edges so far. -/
  c : Chk
  /-- The last chord. -/
  gl : Option SegG
  /-- The first chord. -/
  g0 : Option SegG
  /-- The first point. -/
  p0 : Option (FPt × Bool)
  /-- The last point (`(0, false)` without points). -/
  lp : FPt × Bool

/-- What a streamed subpath of the points `pts` holds, started from the checked edges `es`
(`n` of them, charged `est`): the checked fold over its chords, its first chord, first point and
last point. -/
def SolidS.ofPts (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (metric : Metric)
    (pts : Array (FPt × Bool)) (es : Array Edge) (n est : Nat) : SolidS :=
  let A := segAcc pen metric pts
  let F := solidFoldC b jn dm pen A.1.toList (es, none) n est
  ⟨F.1, F.2, A.1[0]?, pts[0]?, A.2⟩

/-- One more point of the subpath: its chord stroked (`solidStep`) and charged (`Budget.step`),
unless it repeats the last point or the subpath stopped. -/
def SolidS.push (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (metric : Metric)
    (s : SolidS) (q : FPt × Bool) : SolidS :=
  match s with
  | ⟨c, gl, g0, p0, lp⟩ =>
    match p0 with
    | none => ⟨c, gl, g0, some q, q⟩
    | some p =>
      if q.1 = lp.1 then ⟨c, gl, g0, some p, lp⟩
      else if c.stop then ⟨c, gl, g0, some p, q⟩
      else
        let g := mkSeg pen metric lp.1 q.1 lp.2
        let g0' := match g0 with
          | none => some g
          | some x => some x
        match c with
        | ⟨es, n, est, _⟩ =>
          let acc' := solidStep jn dm pen (es, gl) g
          ⟨b.step est n acc'.1, acc'.2, g0', some p, q⟩

/-- The first point of an array with a first point is still first after a push. -/
private theorem getElem?_zero_push {α : Type} (a : Array α) (x : α) :
    (a.push x)[0]? = if a.size = 0 then some x else a[0]? := by
  by_cases h : a.size = 0
  · have he : a = #[] := Array.eq_empty_of_size_eq_zero h
    subst he; simp
  · simp only [h, ↓reduceIte]
    rw [Array.getElem?_push_lt (by omega), Array.getElem?_eq_getElem (by omega)]

/-- **Pushing a point to the streamed state is streaming the pushed points.** -/
theorem SolidS.push_ofPts (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (metric : Metric)
    (pts : Array (FPt × Bool)) (es : Array Edge) (n est : Nat) (q : FPt × Bool) :
    (SolidS.ofPts b jn dm pen metric pts es n est).push b jn dm pen metric q =
      SolidS.ofPts b jn dm pen metric (pts.push q) es n est := by
  unfold SolidS.ofPts SolidS.push
  rw [segAcc_push, getElem?_zero_push]
  by_cases h : pts.size = 0
  · have he : pts = #[] := Array.eq_empty_of_size_eq_zero h
    subst he
    simp [segAcc]
  · simp only [h, ↓reduceIte]
    have h0 : 0 < pts.size := by omega
    obtain ⟨p, hp⟩ : ∃ p, pts[0]? = some p := ⟨pts[0], Array.getElem?_eq_getElem h0⟩
    rw [hp]
    dsimp only
    generalize segAcc pen metric pts = A
    obtain ⟨segs, lq, ls⟩ := A
    unfold segStep
    dsimp only
    by_cases hq : q.1 = lq
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      rw [Array.toList_push, solidFoldC_append]
      dsimp only
      generalize hF : solidFoldC b jn dm pen segs.toList (es, none) n est = F
      obtain ⟨⟨fes, fn, fest, fstop⟩, fgl⟩ := F
      have hne : fstop = true → segs.size ≠ 0 := by
        intro hst hs
        have he : segs = #[] := Array.eq_empty_of_size_eq_zero hs
        subst he
        simp [solidFoldC] at hF
        rw [hF.1.2.2.2] at hst
        exact Bool.false_ne_true hst
      cases fstop
      · simp only [Bool.false_eq_true, ↓reduceIte, solidFoldC_single]
        rw [getElem?_zero_push]
        congr 1
        by_cases hs : segs.size = 0
        · have he : segs = #[] := Array.eq_empty_of_size_eq_zero hs
          subst he
          rfl
        · simp only [hs, ↓reduceIte]
          rw [Array.getElem?_eq_getElem (by omega)]
      · have hs := hne rfl
        simp only [↓reduceIte, getElem?_zero_push, hs]

/-- `cubicPts`, streamed: the same points pushed one by one (`SolidS.push`). -/
def SolidS.cubic (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (metric : Metric) (n : Nat)
    (p0 p1 p2 p3 : FPt) : (fuel k : Nat) → SolidS → SolidS
  | 0, _, s => s
  | fuel + 1, k, s =>
    let q := if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)
    SolidS.cubic b jn dm pen metric n p0 p1 p2 p3 fuel (k + 1) (s.push b jn dm pen metric q)

/-- Streaming a curve's points is streaming the points `cubicPts` appends. -/
theorem SolidS.cubic_ofPts (b : Budget) (jn : LineJoin) (dm : Int) (pen : Pen) (metric : Metric)
    (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) (m est : Nat) :
    ∀ (fuel k : Nat) (pts : Array (FPt × Bool)),
    SolidS.cubic b jn dm pen metric n p0 p1 p2 p3 fuel k (SolidS.ofPts b jn dm pen metric pts es m est) =
      SolidS.ofPts b jn dm pen metric (cubicPts n p0 p1 p2 p3 fuel k pts) es m est
  | 0, _, _ => rfl
  | fuel + 1, k, pts => by
    simp only [SolidS.cubic, cubicPts]
    rw [SolidS.push_ofPts]
    exact SolidS.cubic_ofPts b jn dm pen metric n p0 p1 p2 p3 es m est fuel (k + 1) _

/-- The edges of a subpath without chords from its first point (`degenSub`). -/
def degenAt (line : LineStyle) (pen : Pen) (p0 : Option (FPt × Bool)) (drawn : Bool)
    (es : Array Edge) : Array Edge :=
  match p0, line.cap with
  | some (p, _), .round =>
    if drawn then dot .round pen es (mkSeg pen .pen p ⟨p.x + 1, p.y⟩ false) (.ofFPt p)
    else es
  | _, _ => es

/-- `degenSub` reads only the first point and `drawn`. -/
theorem degenSub_eq_degenAt (line : LineStyle) (pen : Pen) (sub : Sub) (es : Array Edge) :
    degenSub line pen sub es = degenAt line pen sub.pts[0]? sub.drawn es := rfl

/-- The end of a streamed subpath (`strokeSubC` without dashes): the dot of a subpath without
chords, else (unless stopped) the closing join or the caps, from the first and last chord. -/
def SolidS.finish (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (s : SolidS)
    (closed drawn : Bool) : Chk :=
  match s with
  | ⟨c, gl, g0, p0, _⟩ =>
    match g0 with
    | none => b.step c.est c.n (degenAt line pen p0 drawn c.es)
    | some g0 =>
      if c.stop then c
      else
        match c, gl with
        | ⟨es, n, est, _⟩, some gl =>
          b.step est n (if closed then join line.join dm pen es gl g0
            else capEnd line.cap pen (capStart line.cap pen es g0 (.ofFPt g0.p)) gl (.ofFPt gl.q))
        | ⟨es, n, est, _⟩, none => b.step est n es

/-- **Ending the streamed state is stroking the collected subpath** (`strokeSubC`, solid). -/
theorem SolidS.finish_ofPts (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) (pts : Array (FPt × Bool)) (closed drawn : Bool) (es : Array Edge)
    (n est : Nat) :
    (SolidS.ofPts b line.join dm pen metric pts es n est).finish b line dm pen closed drawn =
      strokeSubC b line dm pen none (mkSegs pen metric pts) ⟨pts, closed, drawn⟩ 0 es n est := by
  unfold SolidS.ofPts SolidS.finish strokeSubC
  rw [mkSegs_eq_segAcc]
  generalize segAcc pen metric pts = A
  obtain ⟨segs, _, _⟩ := A
  dsimp only
  by_cases hs : segs.size = 0
  · have he : segs = #[] := Array.eq_empty_of_size_eq_zero hs
    subst he
    simp [solidFoldC, degenSub_eq_degenAt]
  · simp only [hs, ↓reduceIte]
    have h0 : 0 < segs.size := by omega
    obtain ⟨g0, hg0⟩ : ∃ g, segs[0]? = some g := ⟨segs[0], by simp [h0]⟩
    rw [hg0]
    dsimp only
    unfold solidSubC
    dsimp only
    generalize hF : solidFoldC b line.join dm pen segs.toList (es, none) n est = F
    obtain ⟨⟨fes, fn, fest, fstop⟩, fgl⟩ := F
    cases fstop
    · have hsnd := solidFoldC_snd b line.join dm pen segs.toList (es, none) n est
        (by rw [hF])
      rw [hF] at hsnd
      simp only at hsnd
      have hback : segs.back? = fgl := by
        rw [hsnd, Option.or_none]
        cases segs
        simp
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold solidEnd
      rw [hg0, hback]
      cases fgl <;> rfl
    · rfl

/-- A one-subpath plan is the stroke of that subpath. -/
theorem strokeSubsC_single {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) (x : α)
    (es : Array Edge) (n est : Nat) :
    strokeSubsC b line dm pen dash f [x] es n est =
      strokeSubC b line dm pen dash (f x).1 (f x).2.1 (f x).2.2 es n est := by
  simp only [strokeSubsC]
  split
  · rfl
  · rename_i hs
    generalize strokeSubC b line dm pen dash (f x).1 (f x).2.1 (f x).2.2 es n est = c at hs ⊢
    obtain ⟨_, _, _, stop⟩ := c
    simp only [Bool.not_eq_true] at hs
    rw [hs]

/-- **Solid strokes, streamed point by point**: `streamC` with the current subpath held as its
streamed state (`SolidS`) instead of its points; `start`, `last`, `closed`, `drawn` are the rest
of `PState`. Same result (`streamS_eq`). -/
def streamS (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) : List DSeg → SolidS → (start last : FPt) → (closed drawn : Bool) → Chk
  | [], s, _, _, closed, drawn => s.finish b line dm pen closed drawn
  | .moveTo p :: rest, s, _, _, closed, drawn =>
    let c := s.finish b line dm pen closed drawn
    if c.stop then c
    else streamS cfg b line dm pen metric rest
      (SolidS.ofPts b line.join dm pen metric #[(p, false)] c.es c.n c.est) p p false false
  | .lineTo p :: rest, s, start, _, closed, _ =>
    streamS cfg b line dm pen metric rest (s.push b line.join dm pen metric (p, false)) start p
      closed true
  | .curveTo c1 c2 p :: rest, s, start, last, closed, _ =>
    let k := segCount cfg.segCap (flatness last c1 c2 p) cfg.tol
    streamS cfg b line dm pen metric rest
      (SolidS.cubic b line.join dm pen metric k last c1 c2 p k 1 s) start p closed true
  | .closePath :: rest, s, start, _, _, _ =>
    let c := (s.push b line.join dm pen metric (start, false)).finish b line dm pen true true
    if c.stop then c
    else streamS cfg b line dm pen metric rest
      (SolidS.ofPts b line.join dm pen metric #[(start, false)] c.es c.n c.est) start start
      false false

/-- **`streamS` is `streamC`** (without dashes, chords by `mkSegs`), from a state without
finished subpaths. -/
theorem streamS_eq (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) :
    ∀ (l : List DSeg) (st : PState) (es : Array Edge) (n est : Nat), st.done = #[] →
    streamS cfg b line dm pen metric l (SolidS.ofPts b line.join dm pen metric st.cur.pts es n est)
        st.start st.last st.cur.closed st.cur.drawn =
      streamC cfg b line dm pen none (fun s => (mkSegs pen metric s.pts, s, 0)) l st es n est
  | [], st, es, n, est, hd => by
    simp only [streamS, streamC, hd, List.nil_append, Array.toList_empty, strokeSubsC_single]
    rw [SolidS.finish_ofPts]
  | .moveTo p :: rest, st, es, n, est, hd => by
    simp only [streamS, streamC, pSeg, hd, List.push_toArray, List.nil_append,
      strokeSubsC_single]
    rw [SolidS.finish_ofPts]
    split
    · rfl
    · exact streamS_eq cfg b line dm pen metric rest ⟨#[], ⟨#[(p, false)], false, false⟩, p, p⟩
        _ _ _ rfl
  | .lineTo p :: rest, st, es, n, est, hd => by
    simp only [streamS, streamC, pSeg, hd, Array.toList_empty, strokeSubsC]
    rw [SolidS.push_ofPts]
    exact streamS_eq cfg b line dm pen metric rest
      ⟨#[], ⟨st.cur.pts.push (p, false), st.cur.closed, true⟩, st.start, p⟩ _ _ _ rfl
  | .curveTo c1 c2 p :: rest, st, es, n, est, hd => by
    simp only [streamS, streamC, pSeg, hd, Array.toList_empty, strokeSubsC]
    rw [SolidS.cubic_ofPts]
    exact streamS_eq cfg b line dm pen metric rest
      ⟨#[], ⟨cubicPts (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) st.last c1 c2 p
        (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) 1 st.cur.pts, st.cur.closed,
        true⟩, st.start, p⟩ _ _ _ rfl
  | .closePath :: rest, st, es, n, est, hd => by
    simp only [streamS, streamC, pSeg, hd, List.push_toArray, List.nil_append,
      strokeSubsC_single]
    rw [SolidS.push_ofPts, SolidS.finish_ofPts]
    split
    · rfl
    · exact streamS_eq cfg b line dm pen metric rest
        ⟨#[], ⟨#[(st.start, false)], false, false⟩, st.start, st.start⟩ _ _ _ rfl

/-! ### Dashed strokes streamed chord by chord (task 13.58)

A dashed path used to be flattened whole (`subpaths`) and given every chord (`mkSegs`) before its
first edge was charged: the dash budget needs every subpath's estimate (`dashEstimate`, from its
total length) to choose between the dash walk and the solid stroke (a path whose estimates sum
above `Config.maxDashSteps`), and the walk of a subpath needs its fuel
(`segs.size + estimate + 1`) before its first step. A long dashed path held about as much as the
unstreamed solid stroke did (478 MB for a million segments). Now:

* **First pass** (`lenScan`): the sum of the subpaths' estimates, walking the path once and
  keeping only the current subpath's chord count, length and last point (`LenS`); no chord is
  stored. `lenScan_eq`: it is the sum `strokeDPathC` compares with `maxDashSteps`.
* **Fuel of a subpath** (`look`): when a subpath starts, the rest of it is scanned the same way
  (`LenS`), so its walk starts with exactly `strokeSubC`'s fuel.
* **Streamed dash walk** (`streamD`, `DashS`): each chord is made as its point arrives and the
  walk over the *previous* chord runs then (`chordD`), because a dash running past the end of a
  chord needs the next chord for its join (`dashThroughN`); the subpath's last chord is walked at
  its end with no next chord (`DashS.finish`). The steps on one chord are `dashOne`, the steps of
  `dashLoopC` while it stays on that chord (`dashLoopC_some`), so the walk over a subpath's
  chords is `dashLoopC` (`dashLoopC_walk`, `walkL_chords`, `DashS.finish_ofPts`).

`streamD_eq` (against `streamC` with dashes) and `strokeDPathS_eq` (now streaming both branches)
give the same checked outline as `strokeDPathC`; the `@[csimp]` lemma
`strokeDPathC_eq_strokeDPathS` runs it. Each chord's geometry is computed three times (first pass,
the subpath's fuel, the walk) instead of once; the memory held is the path, the current subpath's
few chords and the checked edges. -/

/-- `dashThrough` with the next chord given (`nx`) instead of read from the chord array. -/
def dashThroughN (line : LineStyle) (dm : Int) (pen : Pen) (nx : Option SegG) (es : Array Edge)
    (g : SegG) (d : DashSt) : Array Edge :=
  let c0 := Ctr.ofPt (along g d.s)
  let es1 := if d.fresh then capStart line.cap pen es g c0 else es
  let es2 := emit pen es1 (quadPts g c0 (.ofFPt g.q))
  match nx with
  | some g2 => join line.join dm pen es2 g g2
  | none => capEnd line.cap pen es2 g (.ofFPt g.q)

/-- `dashThrough` reads only the chord after the current one. -/
theorem dashThrough_eq_N (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (es : Array Edge) (g : SegG) (d : DashSt) :
    dashThrough line dm pen segs es g d = dashThroughN line dm pen segs[d.i + 1]? es g d := rfl

/-- A dash walk in progress: the fuel left, the walking state and the checked edges. -/
structure DW where
  /-- Fuel left (`dashLoopC`'s). -/
  fuel : Nat
  /-- The walking state. -/
  d : DashSt
  /-- The checked edges. -/
  c : Chk

/-- The steps of `dashLoopC` on the chord `g` (followed by the chord `nx`, if any): they run
until the walk moves on to the next chord, stops, or runs out of fuel. -/
def dashOne (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) (g : SegG)
    (nx : Option SegG) : Nat → DashSt → Array Edge → Nat → Nat → DW
  | 0, d, es, n, est => ⟨0, d, ⟨es, n, est, false⟩⟩
  | fuel + 1, d, es, n, est =>
    let left := g.len - d.s
    if d.rem ≤ left then
      let es' := if d.idx % 2 = 0 then dashEnd line pen es g d else es
      let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
      let c := b.step est n es'
      if c.stop then ⟨fuel, d, c⟩ else
      dashOne b line dm pen arr g nx fuel
        { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true } es'
        c.n c.est
    else if left ≤ 0 then ⟨fuel, { d with i := d.i + 1, s := 0 }, ⟨es, n, est, false⟩⟩
    else
      let es' := if d.idx % 2 = 0 then dashThroughN line dm pen nx es g d else es
      ⟨fuel, { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false },
        b.step est n es'⟩

/-- A checked step keeps the edges it was given. -/
theorem Budget.step_es (b : Budget) (est n : Nat) (es' : Array Edge) : (b.step est n es').es = es' :=
  rfl

/-- **`dashLoopC` on a chord**: the steps on the current chord (`dashOne`), then, unless they
stopped, the walk from where they left off. -/
theorem dashLoopC_some (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) (g : SegG) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (n est : Nat),
    segs[d.i]? = some g →
    dashLoopC b line dm pen segs arr fuel d es n est =
      (let r := dashOne b line dm pen arr g segs[d.i + 1]? fuel d es n est
       if r.c.stop then r.c else dashLoopC b line dm pen segs arr r.fuel r.d r.c.es r.c.n r.c.est)
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, d, es, n, est, hg => by
    simp only [dashLoopC, dashOne, hg]
    by_cases h1 : d.rem ≤ g.len - d.s
    · simp only [h1, ↓reduceIte]
      generalize (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1
      by_cases hs : (b.step est n e1).stop = true
      · simp only [hs, ↓reduceIte]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact dashLoopC_some b line dm pen segs arr g fuel _ _ _ _ hg
    · simp only [h1, ↓reduceIte]
      by_cases h2 : g.len - d.s ≤ 0
      · simp only [h2, ↓reduceIte, Bool.false_eq_true]
      · simp only [h2, ↓reduceIte, dashThrough_eq_N, Budget.step_es]
        rfl

/-- `dashOne` ends on the next chord, out of fuel, or stopped. -/
theorem dashOne_end (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat)
    (g : SegG) (nx : Option SegG) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (n est : Nat),
    (dashOne b line dm pen arr g nx fuel d es n est).d.i = d.i + 1 ∨
      (dashOne b line dm pen arr g nx fuel d es n est).fuel = 0 ∨
      (dashOne b line dm pen arr g nx fuel d es n est).c.stop = true
  | 0, _, _, _, _ => Or.inr (Or.inl rfl)
  | fuel + 1, d, es, n, est => by
    simp only [dashOne]
    by_cases h1 : d.rem ≤ g.len - d.s
    · simp only [h1, ↓reduceIte]
      generalize (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1
      by_cases hs : (b.step est n e1).stop = true
      · simp only [hs, ↓reduceIte, or_true]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact dashOne_end b line dm pen arr g nx fuel _ _ _ _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : g.len - d.s ≤ 0
      · simp only [h2, ↓reduceIte, true_or]
      · simp only [h2, ↓reduceIte, true_or]

/-- One chord of the walk, unless it stopped: `dashOne` from the walk's state. -/
def walkStep (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) (w : DW)
    (g : SegG) (nx : Option SegG) : DW :=
  if w.c.stop then w else dashOne b line dm pen arr g nx w.fuel w.d w.c.es w.c.n w.c.est

/-- The walk over a list of chords, each followed by the next. -/
def walkL (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) :
    List SegG → DW → DW
  | [], w => w
  | g :: rest, w => walkL b line dm pen arr rest (walkStep b line dm pen arr w g rest.head?)

/-- A stopped walk stays as it is. -/
theorem walkL_stop (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) :
    ∀ (l : List SegG) (w : DW), w.c.stop = true → walkL b line dm pen arr l w = w
  | [], _, _ => rfl
  | g :: rest, w, h => by
    simp only [walkL, walkStep, h, ↓reduceIte]
    exact walkL_stop b line dm pen arr rest w h

/-- A walk out of fuel stays as it is. -/
theorem walkL_fuel (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) :
    ∀ (l : List SegG) (w : DW), w.fuel = 0 → w.c.stop = false → walkL b line dm pen arr l w = w
  | [], _, _, _ => rfl
  | g :: rest, w, h0, hs => by
    obtain ⟨f, d, ⟨es, n, est, st⟩⟩ := w
    simp only at h0 hs
    subst h0 hs
    simp only [walkL, walkStep, Bool.false_eq_true, ↓reduceIte, dashOne]
    exact walkL_fuel b line dm pen arr rest _ rfl rfl

/-- **The walk over a subpath's chords is `dashLoopC`**: from chord `d.i` on, chord by chord. -/
theorem dashLoopC_walk (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : ∀ (gs : List SegG) (fuel : Nat) (d : DashSt) (es : Array Edge) (n est : Nat),
    segs.toList.drop d.i = gs →
    dashLoopC b line dm pen segs arr fuel d es n est =
      (walkL b line dm pen arr gs ⟨fuel, d, ⟨es, n, est, false⟩⟩).c
  | [], fuel, d, es, n, est, h => by
    have hn : segs[d.i]? = none := by
      rw [← Array.getElem?_toList, ← List.head?_drop, h]; rfl
    cases fuel with
    | zero => rfl
    | succ fuel => simp only [dashLoopC, hn, walkL]
  | g :: rest, fuel, d, es, n, est, h => by
    have hg : segs[d.i]? = some g := by
      rw [← Array.getElem?_toList, ← List.head?_drop, h]; rfl
    have hx : segs[d.i + 1]? = rest.head? := by
      rw [← Array.getElem?_toList, ← List.head?_drop, ← List.tail_drop, h]; rfl
    rw [dashLoopC_some b line dm pen segs arr g fuel d es n est hg, hx]
    simp only [walkL, walkStep, Bool.false_eq_true, ↓reduceIte]
    have hend := dashOne_end b line dm pen arr g rest.head? fuel d es n est
    generalize dashOne b line dm pen arr g rest.head? fuel d es n est = r at hend ⊢
    obtain ⟨rf, rd, ⟨res, rn, rest', rs⟩⟩ := r
    cases rs
    · simp only [Bool.false_eq_true, ↓reduceIte, or_false] at hend ⊢
      rcases hend with hi | h0
      · exact dashLoopC_walk b line dm pen segs arr rest rf rd res rn rest'
          (by rw [hi, ← List.tail_drop, h]; rfl)
      · subst h0
        rw [walkL_fuel b line dm pen arr rest _ rfl rfl]
        rfl
    · simp only [↓reduceIte]
      rw [walkL_stop b line dm pen arr rest _ rfl]

/-- A new chord of a streamed dashed subpath: the previous chord (if any) is walked now that its
successor is known, and the new one waits. Nothing happens once stopped. -/
def chordD (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat)
    (s : DW × Option SegG) (g : SegG) : DW × Option SegG :=
  if s.1.c.stop then s
  else
    match s.2 with
    | none => (s.1, some g)
    | some g1 => (walkStep b line dm pen arr s.1 g1 (some g), some g)

/-- Chords added to a stopped walk change nothing. -/
theorem foldl_chordD_stop (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (arr : Array Rat) : ∀ (l : List SegG) (s : DW × Option SegG), s.1.c.stop = true →
    l.foldl (chordD b line dm pen arr) s = s
  | [], _, _ => rfl
  | g :: rest, s, h => by
    simp only [List.foldl_cons, chordD, h, ↓reduceIte]
    exact foldl_chordD_stop b line dm pen arr rest s h

/-- **Walking the waiting chord and the new ones** is walking the chords as they arrive
(`chordD`), then the one still waiting. -/
theorem walkL_chords (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat) :
    ∀ (l : List SegG) (w : DW) (pend : Option SegG),
    walkL b line dm pen arr (pend.toList ++ l) w =
      walkL b line dm pen arr (l.foldl (chordD b line dm pen arr) (w, pend)).2.toList
        (l.foldl (chordD b line dm pen arr) (w, pend)).1
  | [], w, pend => by simp
  | g :: rest, w, pend => by
    by_cases hs : w.c.stop = true
    · rw [walkL_stop b line dm pen arr _ w hs,
        foldl_chordD_stop b line dm pen arr _ (w, pend) hs, walkL_stop b line dm pen arr _ w hs]
    · simp only [Bool.not_eq_true] at hs
      cases pend with
      | none =>
        simp only [List.foldl_cons, chordD, hs, Bool.false_eq_true, ↓reduceIte]
        rw [← walkL_chords b line dm pen arr rest w (some g)]
        rfl
      | some g1 =>
        simp only [List.foldl_cons, chordD, hs, Bool.false_eq_true, ↓reduceIte]
        rw [← walkL_chords b line dm pen arr rest _ (some g)]
        rfl

/-- After chords were added, none waits only if none waited before and either no chord came or
the walk had stopped. -/
theorem foldl_chordD_none (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (arr : Array Rat) : ∀ (l : List SegG) (s : DW × Option SegG),
    (l.foldl (chordD b line dm pen arr) s).2 = none → s.2 = none ∧ (l = [] ∨ s.1.c.stop = true)
  | [], s, h => ⟨h, Or.inl rfl⟩
  | g :: rest, s, h => by
    simp only [List.foldl_cons] at h
    have ih := foldl_chordD_none b line dm pen arr rest _ h
    by_cases hs : s.1.c.stop = true
    · simp only [chordD, hs, ↓reduceIte] at ih
      exact ⟨ih.1, Or.inr hs⟩
    · simp only [Bool.not_eq_true] at hs
      simp only [chordD, hs, Bool.false_eq_true, ↓reduceIte] at ih
      cases h2 : s.2 <;> simp [h2] at ih

/-- A dashed subpath walked as its points arrive: the walk, the chord waiting for its successor,
the first point and the last point. -/
structure DashS where
  /-- The walk over the chords before the waiting one. -/
  w : DW
  /-- The last chord, not walked yet. -/
  pend : Option SegG
  /-- The first point. -/
  p0 : Option (FPt × Bool)
  /-- The last point (`(0, false)` without points). -/
  lp : FPt × Bool

/-- What a streamed dashed subpath of the points `pts` holds, started with fuel `F` and walking
state `d0` from the checked edges `es` (`n` of them, charged `est`). -/
def DashS.ofPts (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (metric : Metric)
    (arr : Array Rat) (F : Nat) (d0 : DashSt) (pts : Array (FPt × Bool)) (es : Array Edge)
    (n est : Nat) : DashS :=
  let A := segAcc pen metric pts
  let r := A.1.foldl (chordD b line dm pen arr) (⟨F, d0, ⟨es, n, est, false⟩⟩, none)
  ⟨r.1, r.2, pts[0]?, A.2⟩

/-- One more point of a dashed subpath: its chord (`chordD`), unless it repeats the last point;
once stopped, the chord is not made. -/
def DashS.push (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (metric : Metric)
    (arr : Array Rat) (s : DashS) (q : FPt × Bool) : DashS :=
  match s with
  | ⟨w, pend, p0, lp⟩ =>
    match p0 with
    | none => ⟨w, pend, some q, q⟩
    | some p =>
      if q.1 = lp.1 then ⟨w, pend, some p, lp⟩
      else if w.c.stop then ⟨w, pend, some p, q⟩
      else
        let r := chordD b line dm pen arr (w, pend) (mkSeg pen metric lp.1 q.1 lp.2)
        ⟨r.1, r.2, some p, q⟩

/-- **Pushing a point to the streamed dashed state is streaming the pushed points.** -/
theorem DashS.push_ofPts (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (metric : Metric)
    (arr : Array Rat) (F : Nat) (d0 : DashSt) (pts : Array (FPt × Bool)) (es : Array Edge)
    (n est : Nat) (q : FPt × Bool) :
    (DashS.ofPts b line dm pen metric arr F d0 pts es n est).push b line dm pen metric arr q =
      DashS.ofPts b line dm pen metric arr F d0 (pts.push q) es n est := by
  unfold DashS.ofPts DashS.push
  rw [segAcc_push, getElem?_zero_push]
  by_cases h : pts.size = 0
  · have he : pts = #[] := Array.eq_empty_of_size_eq_zero h
    subst he
    simp [segAcc]
  · simp only [h, ↓reduceIte]
    have h0 : 0 < pts.size := by omega
    obtain ⟨p, hp⟩ : ∃ p, pts[0]? = some p := ⟨pts[0], Array.getElem?_eq_getElem h0⟩
    rw [hp]
    dsimp only
    generalize segAcc pen metric pts = A
    obtain ⟨segs, lq, ls⟩ := A
    unfold segStep
    dsimp only
    by_cases hq : q.1 = lq
    · simp [hq]
    · simp only [hq, ↓reduceIte, Array.foldl_push]
      generalize segs.foldl (chordD b line dm pen arr) (⟨F, d0, ⟨es, n, est, false⟩⟩, none) = r
      obtain ⟨w, pend⟩ := r
      by_cases hs : w.c.stop = true
      · simp [hs, chordD]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]

/-- `cubicPts`, streamed into a dashed subpath: the same points pushed one by one. -/
def DashS.cubic (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (metric : Metric)
    (arr : Array Rat) (n : Nat) (p0 p1 p2 p3 : FPt) : (fuel k : Nat) → DashS → DashS
  | 0, _, s => s
  | fuel + 1, k, s =>
    let q := if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)
    DashS.cubic b line dm pen metric arr n p0 p1 p2 p3 fuel (k + 1)
      (s.push b line dm pen metric arr q)

/-- Streaming a curve's points into a dashed subpath is streaming the points `cubicPts`
appends. -/
theorem DashS.cubic_ofPts (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (metric : Metric)
    (arr : Array Rat) (n : Nat) (p0 p1 p2 p3 : FPt) (F : Nat) (d0 : DashSt) (es : Array Edge)
    (m est : Nat) : ∀ (fuel k : Nat) (pts : Array (FPt × Bool)),
    DashS.cubic b line dm pen metric arr n p0 p1 p2 p3 fuel k
        (DashS.ofPts b line dm pen metric arr F d0 pts es m est) =
      DashS.ofPts b line dm pen metric arr F d0 (cubicPts n p0 p1 p2 p3 fuel k pts) es m est
  | 0, _, _ => rfl
  | fuel + 1, k, pts => by
    simp only [DashS.cubic, cubicPts]
    rw [DashS.push_ofPts]
    exact DashS.cubic_ofPts b line dm pen metric arr n p0 p1 p2 p3 F d0 es m est fuel (k + 1) _

/-- The end of a streamed dashed subpath: the dot of a subpath without chords, else the walk over
the waiting (last) chord, which has no successor. -/
def DashS.finish (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen) (arr : Array Rat)
    (s : DashS) (drawn : Bool) : Chk :=
  match s with
  | ⟨w, pend, p0, _⟩ =>
    match pend with
    | none => b.step w.c.est w.c.n (degenAt line pen p0 drawn w.c.es)
    | some g => (walkStep b line dm pen arr w g none).c

/-- The walking state a dashed subpath starts with (`strokeSubC`'s). -/
def dashD0 (arr : Array Rat) (ph : Rat) : DashSt :=
  let st := dashStartGo arr ph arr.size 0 0
  { idx := st.1, rem := st.2 }

/-- **Ending the streamed dashed state is stroking the collected subpath** (`strokeSubC`, dashed),
when it started with the subpath's fuel. -/
theorem DashS.finish_ofPts (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) (arr : Array Rat) (per ph : Rat) (pts : Array (FPt × Bool))
    (closed drawn : Bool) (es : Array Edge) (n est dest F : Nat)
    (hF : F = (mkSegs pen metric pts).size + dest + 1) :
    (DashS.ofPts b line dm pen metric arr F (dashD0 arr ph) pts es n est).finish b line dm pen arr
        drawn =
      strokeSubC b line dm pen (some (arr, per, ph)) (mkSegs pen metric pts) ⟨pts, closed, drawn⟩
        dest es n est := by
  unfold DashS.ofPts DashS.finish strokeSubC
  rw [mkSegs_eq_segAcc] at hF ⊢
  generalize segAcc pen metric pts = A at hF ⊢
  obtain ⟨segs, _, _⟩ := A
  dsimp only at hF ⊢
  by_cases hs : segs.size = 0
  · have he : segs = #[] := Array.eq_empty_of_size_eq_zero hs
    subst he
    simp [degenSub_eq_degenAt]
  · simp only [hs, ↓reduceIte]
    subst hF
    have hl := dashLoopC_walk b line dm pen segs arr segs.toList (segs.size + dest + 1)
      (dashD0 arr ph) es n est (by simp [dashD0])
    refine Eq.trans ?_ hl.symm
    have hw := walkL_chords b line dm pen arr segs.toList
      ⟨segs.size + dest + 1, dashD0 arr ph, ⟨es, n, est, false⟩⟩ none
    have hnone := foldl_chordD_none b line dm pen arr segs.toList
      (⟨segs.size + dest + 1, dashD0 arr ph, ⟨es, n, est, false⟩⟩, none)
    rw [Array.foldl_toList] at hw hnone
    simp only [Option.toList_none, List.nil_append] at hw
    rw [hw]
    generalize segs.foldl (chordD b line dm pen arr)
      (⟨segs.size + dest + 1, dashD0 arr ph, ⟨es, n, est, false⟩⟩, none) = r at hnone ⊢
    obtain ⟨w, pend⟩ := r
    cases pend with
    | none =>
      have := (hnone rfl).2
      simp only [Bool.false_eq_true, or_false] at this
      exact absurd (Array.toList_eq_nil_iff.1 this) (fun he => hs (by simp [he]))
    | some g => rfl

/-- The chord count, total length, whether there is a point, and the last point of a subpath being
scanned (the first pass and the subpath fuel of a streamed dashed stroke). -/
structure LenS where
  /-- Chords so far. -/
  cnt : Nat
  /-- Their total user length. -/
  len : Rat
  /-- A point was seen. -/
  has : Bool
  /-- The last point (`(0, false)` without points). -/
  lp : FPt × Bool

/-- The scan of the points `pts`. -/
def LenS.ofPts (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) : LenS :=
  let A := segAcc pen metric pts
  ⟨A.1.size, totalLen A.1, pts.size != 0, A.2⟩

/-- One more point: its chord is counted and its length added, unless it repeats the last
point. -/
def LenS.push (pen : Pen) (metric : Metric) (s : LenS) (q : FPt × Bool) : LenS :=
  if s.has then
    if q.1 = s.lp.1 then s
    else ⟨s.cnt + 1, s.len + (mkSeg pen metric s.lp.1 q.1 s.lp.2).len, true, q⟩
  else ⟨0, 0, true, q⟩

/-- `totalLen` of one more chord. -/
theorem totalLen_push (segs : Array SegG) (g : SegG) :
    totalLen (segs.push g) = totalLen segs + g.len := by
  unfold totalLen
  rw [Array.foldl_push]

/-- **Pushing a point to the scan is scanning the pushed points.** -/
theorem LenS.push_ofPts (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool))
    (q : FPt × Bool) :
    (LenS.ofPts pen metric pts).push pen metric q = LenS.ofPts pen metric (pts.push q) := by
  unfold LenS.ofPts LenS.push
  rw [segAcc_push]
  by_cases h : pts.size = 0
  · simp [h, totalLen]
  · simp only [h, ↓reduceIte, Array.size_push]
    generalize segAcc pen metric pts = A
    obtain ⟨segs, lq, ls⟩ := A
    unfold segStep
    dsimp only
    have hne : pts ≠ #[] := fun he => h (by simp [he])
    by_cases hq : q.1 = lq
    · simp [hq, h]
    · simp [hq, totalLen_push, hne]

/-- `cubicPts`, scanned: the same points pushed one by one. -/
def LenS.cubic (pen : Pen) (metric : Metric) (n : Nat) (p0 p1 p2 p3 : FPt) :
    (fuel k : Nat) → LenS → LenS
  | 0, _, s => s
  | fuel + 1, k, s =>
    let q := if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)
    LenS.cubic pen metric n p0 p1 p2 p3 fuel (k + 1) (s.push pen metric q)

/-- Scanning a curve's points is scanning the points `cubicPts` appends. -/
theorem LenS.cubic_ofPts (pen : Pen) (metric : Metric) (n : Nat) (p0 p1 p2 p3 : FPt) :
    ∀ (fuel k : Nat) (pts : Array (FPt × Bool)),
    LenS.cubic pen metric n p0 p1 p2 p3 fuel k (LenS.ofPts pen metric pts) =
      LenS.ofPts pen metric (cubicPts n p0 p1 p2 p3 fuel k pts)
  | 0, _, _ => rfl
  | fuel + 1, k, pts => by
    simp only [LenS.cubic, cubicPts]
    rw [LenS.push_ofPts]
    exact LenS.cubic_ofPts pen metric n p0 p1 p2 p3 fuel (k + 1) _

/-- The dash estimate of a scanned subpath (`dashEstimate` from its length). -/
def LenS.est (arr : Array Rat) (per : Rat) (s : LenS) : Nat :=
  arr.size * (((s.len / per).floor).toNat + 2) + 2

/-- The fuel of a scanned subpath's walk (`strokeSubC`'s `segs.size + estimate + 1`). -/
def LenS.fuel (arr : Array Rat) (per : Rat) (s : LenS) : Nat := s.cnt + s.est arr per + 1

/-- The scan's estimate is `dashEstimate` of the chords. -/
theorem LenS.est_ofPts (pen : Pen) (metric : Metric) (arr : Array Rat) (per : Rat)
    (pts : Array (FPt × Bool)) :
    (LenS.ofPts pen metric pts).est arr per = dashEstimate arr per (mkSegs pen metric pts) := by
  unfold LenS.ofPts LenS.est dashEstimate
  rw [mkSegs_eq_segAcc]

/-- The scan's fuel is `strokeSubC`'s. -/
theorem LenS.fuel_ofPts (pen : Pen) (metric : Metric) (arr : Array Rat) (per : Rat)
    (pts : Array (FPt × Bool)) :
    (LenS.ofPts pen metric pts).fuel arr per =
      (mkSegs pen metric pts).size + dashEstimate arr per (mkSegs pen metric pts) + 1 := by
  unfold LenS.fuel
  rw [LenS.est_ofPts, mkSegs_eq_segAcc]
  rfl

/-- The scan of the rest of the current subpath: its points up to the next `moveTo` or
`closePath` (whose closing point counts) or the end of the path. -/
def look (cfg : Config) (pen : Pen) (metric : Metric) : List DSeg → LenS → (start last : FPt) →
    LenS
  | [], s, _, _ => s
  | .moveTo _ :: _, s, _, _ => s
  | .lineTo p :: rest, s, start, _ => look cfg pen metric rest (s.push pen metric (p, false)) start p
  | .curveTo c1 c2 p :: rest, s, start, last =>
    let k := segCount cfg.segCap (flatness last c1 c2 p) cfg.tol
    look cfg pen metric rest (LenS.cubic pen metric k last c1 c2 p k 1 s) start p
  | .closePath :: _, s, start, _ => s.push pen metric (start, false)

/-- **First pass of a dashed stroke**: `acc` plus the dash estimates of the current subpath (its
scan so far `s`) and of every later one, without storing a chord. -/
def lenScan (cfg : Config) (pen : Pen) (metric : Metric) (arr : Array Rat) (per : Rat) :
    List DSeg → LenS → (start last : FPt) → Nat → Nat
  | [], s, _, _, acc => acc + s.est arr per
  | .moveTo p :: rest, s, _, _, acc =>
    lenScan cfg pen metric arr per rest (LenS.ofPts pen metric #[(p, false)]) p p
      (acc + s.est arr per)
  | .lineTo p :: rest, s, start, _, acc =>
    lenScan cfg pen metric arr per rest (s.push pen metric (p, false)) start p acc
  | .curveTo c1 c2 p :: rest, s, start, last, acc =>
    let k := segCount cfg.segCap (flatness last c1 c2 p) cfg.tol
    lenScan cfg pen metric arr per rest (LenS.cubic pen metric k last c1 c2 p k 1 s) start p acc
  | .closePath :: rest, s, start, _, acc =>
    lenScan cfg pen metric arr per rest (LenS.ofPts pen metric #[(start, false)]) start start
      (acc + (s.push pen metric (start, false)).est arr per)

/-- **The first pass sums the subpaths' estimates**: from a state without finished subpaths,
`acc` plus the estimates of the subpaths the fold finishes and of its current one. -/
theorem lenScan_eq (cfg : Config) (pen : Pen) (metric : Metric) (arr : Array Rat) (per : Rat) :
    ∀ (l : List DSeg) (st : PState) (acc : Nat), st.done = #[] →
    lenScan cfg pen metric arr per l (LenS.ofPts pen metric st.cur.pts) st.start st.last acc =
      acc + (((l.foldl (pSeg cfg) st).done.toList ++ [(l.foldl (pSeg cfg) st).cur]).map
        fun s => dashEstimate arr per (mkSegs pen metric s.pts)).sum
  | [], st, acc, hd => by
    simp [lenScan, hd, LenS.est_ofPts]
  | .moveTo p :: rest, st, acc, hd => by
    simp only [lenScan, List.foldl_cons]
    rw [lenScan_eq cfg pen metric arr per rest ⟨#[], ⟨#[(p, false)], false, false⟩, p, p⟩ _ rfl,
      foldl_pSeg_done cfg rest (pSeg cfg st (.moveTo p))]
    simp [pSeg, hd, LenS.est_ofPts, Nat.add_assoc]
  | .lineTo p :: rest, st, acc, hd => by
    simp only [lenScan, List.foldl_cons]
    rw [LenS.push_ofPts]
    exact lenScan_eq cfg pen metric arr per rest
      ⟨st.done, ⟨st.cur.pts.push (p, false), st.cur.closed, true⟩, st.start, p⟩ acc hd
  | .curveTo c1 c2 p :: rest, st, acc, hd => by
    simp only [lenScan, List.foldl_cons]
    rw [LenS.cubic_ofPts]
    exact lenScan_eq cfg pen metric arr per rest
      ⟨st.done, ⟨cubicPts (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) st.last c1 c2 p
        (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) 1 st.cur.pts, st.cur.closed,
        true⟩, st.start, p⟩ acc hd
  | .closePath :: rest, st, acc, hd => by
    simp only [lenScan, List.foldl_cons]
    rw [lenScan_eq cfg pen metric arr per rest
        ⟨#[], ⟨#[(st.start, false)], false, false⟩, st.start, st.start⟩ _ rfl,
      foldl_pSeg_done cfg rest (pSeg cfg st .closePath), LenS.push_ofPts]
    simp [pSeg, hd, LenS.est_ofPts, Nat.add_assoc]

/-- **Dashed strokes, streamed point by point**: `streamC` with dashes, the current subpath held as
its streamed dash walk (`DashS`, started with the fuel `look` finds) instead of its points;
`start`, `last` and `drawn` are the rest of `PState`. Same result (`streamD_eq`). -/
def streamD (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) (arr : Array Rat) (per : Rat) (d0 : DashSt) :
    List DSeg → DashS → (start last : FPt) → (drawn : Bool) → Chk
  | [], s, _, _, drawn => s.finish b line dm pen arr drawn
  | .moveTo p :: rest, s, _, _, drawn =>
    let c := s.finish b line dm pen arr drawn
    if c.stop then c
    else streamD cfg b line dm pen metric arr per d0 rest
      (DashS.ofPts b line dm pen metric arr
        ((look cfg pen metric rest (LenS.ofPts pen metric #[(p, false)]) p p).fuel arr per) d0
        #[(p, false)] c.es c.n c.est) p p false
  | .lineTo p :: rest, s, start, _, _ =>
    streamD cfg b line dm pen metric arr per d0 rest (s.push b line dm pen metric arr (p, false))
      start p true
  | .curveTo c1 c2 p :: rest, s, start, last, _ =>
    let k := segCount cfg.segCap (flatness last c1 c2 p) cfg.tol
    streamD cfg b line dm pen metric arr per d0 rest
      (DashS.cubic b line dm pen metric arr k last c1 c2 p k 1 s) start p true
  | .closePath :: rest, s, start, _, _ =>
    let c := (s.push b line dm pen metric arr (start, false)).finish b line dm pen arr true
    if c.stop then c
    else streamD cfg b line dm pen metric arr per d0 rest
      (DashS.ofPts b line dm pen metric arr
        ((look cfg pen metric rest (LenS.ofPts pen metric #[(start, false)]) start start).fuel
          arr per) d0 #[(start, false)] c.es c.n c.est) start start false

/-- **`streamD` is `streamC` with dashes** (chords by `mkSegs`, each subpath's `dashEstimate`),
from a state without finished subpaths whose current subpath started with the fuel `look`
finds. -/
theorem streamD_eq (cfg : Config) (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (metric : Metric) (arr : Array Rat) (per ph : Rat) :
    ∀ (l : List DSeg) (st : PState) (es : Array Edge) (n est : Nat), st.done = #[] →
    streamD cfg b line dm pen metric arr per (dashD0 arr ph) l
        (DashS.ofPts b line dm pen metric arr
          ((look cfg pen metric l (LenS.ofPts pen metric st.cur.pts) st.start st.last).fuel
            arr per) (dashD0 arr ph) st.cur.pts es n est)
        st.start st.last st.cur.drawn =
      streamC cfg b line dm pen (some (arr, per, ph))
        (fun s => (mkSegs pen metric s.pts, s, dashEstimate arr per (mkSegs pen metric s.pts)))
        l st es n est
  | [], st, es, n, est, hd => by
    simp only [streamD, look, streamC, hd, List.nil_append, Array.toList_empty,
      strokeSubsC_single]
    exact DashS.finish_ofPts b line dm pen metric arr per ph st.cur.pts st.cur.closed
      st.cur.drawn es n est _ _ (LenS.fuel_ofPts pen metric arr per st.cur.pts)
  | .moveTo p :: rest, st, es, n, est, hd => by
    rw [show look cfg pen metric (.moveTo p :: rest) (LenS.ofPts pen metric st.cur.pts) st.start
      st.last = LenS.ofPts pen metric st.cur.pts from rfl]
    simp only [streamD, streamC, pSeg, hd, List.push_toArray, List.nil_append,
      strokeSubsC_single]
    rw [DashS.finish_ofPts b line dm pen metric arr per ph st.cur.pts st.cur.closed
      st.cur.drawn es n est _ _ (LenS.fuel_ofPts pen metric arr per st.cur.pts)]
    split
    · rfl
    · exact streamD_eq cfg b line dm pen metric arr per ph rest
        ⟨#[], ⟨#[(p, false)], false, false⟩, p, p⟩ _ _ _ rfl
  | .lineTo p :: rest, st, es, n, est, hd => by
    simp only [streamD, look, streamC, pSeg, hd, Array.toList_empty, strokeSubsC]
    rw [LenS.push_ofPts, DashS.push_ofPts]
    exact streamD_eq cfg b line dm pen metric arr per ph rest
      ⟨#[], ⟨st.cur.pts.push (p, false), st.cur.closed, true⟩, st.start, p⟩ _ _ _ rfl
  | .curveTo c1 c2 p :: rest, st, es, n, est, hd => by
    simp only [streamD, look, streamC, pSeg, hd, Array.toList_empty, strokeSubsC]
    rw [LenS.cubic_ofPts, DashS.cubic_ofPts]
    exact streamD_eq cfg b line dm pen metric arr per ph rest
      ⟨#[], ⟨cubicPts (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) st.last c1 c2 p
        (segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol) 1 st.cur.pts, st.cur.closed,
        true⟩, st.start, p⟩ _ _ _ rfl
  | .closePath :: rest, st, es, n, est, hd => by
    rw [show look cfg pen metric (.closePath :: rest) (LenS.ofPts pen metric st.cur.pts) st.start
      st.last = LenS.ofPts pen metric (st.cur.pts.push (st.start, false)) from LenS.push_ofPts ..]
    simp only [streamD, streamC, pSeg, hd, List.push_toArray, List.nil_append,
      strokeSubsC_single]
    rw [DashS.push_ofPts,
      DashS.finish_ofPts b line dm pen metric arr per ph (st.cur.pts.push (st.start, false)) true
        true es n est _ _ (LenS.fuel_ofPts pen metric arr per _)]
    split
    · rfl
    · exact streamD_eq cfg b line dm pen metric arr per ph rest
        ⟨#[], ⟨#[(st.start, false)], false, false⟩, st.start, st.start⟩ _ _ _ rfl

/-- `strokeSubsC` over mapped plans is `strokeSubsC` making the plans on the way. -/
theorem strokeSubsC_map {α : Type} (b : Budget) (line : LineStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (f : α → Array SegG × Sub × Nat) :
    ∀ (l : List α) (es : Array Edge) (n est : Nat),
    strokeSubsC b line dm pen dash id (l.map f) es n est = strokeSubsC b line dm pen dash f l es n est
  | [], _, _, _ => rfl
  | x :: rest, es, n, est => by
    simp only [List.map_cons, strokeSubsC, id]
    split
    · rfl
    · exact strokeSubsC_map b line dm pen dash f rest _ _ _

/-- `strokeDPathC` streamed point by point: solid paths by `streamS`; dashed paths by the first
pass `lenScan` (the dash budget), then `streamD` (or `streamS` when the estimates exceed the
budget). The compiler runs it for `strokeDPathC` (`strokeDPathC_eq_strokeDPathS`). -/
def strokeDPathS (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle) (p : DPath) : Chk :=
  let dm := dminOf (miterOf line)
  let dash := match geo.metric with
    | .none => none
    | _ => dashSetup line.dash
  match dash with
  | none =>
    streamS cfg b line dm geo.pen geo.metric p.toList
      (SolidS.ofPts b line.join dm geo.pen geo.metric #[] #[] 0 0) ⟨0, 0⟩ ⟨0, 0⟩ false false
  | some dp =>
    let arr := dp.1
    let per := dp.2.1
    let ph := dp.2.2
    let l := p.toList
    let s0 := LenS.ofPts geo.pen geo.metric #[]
    if lenScan cfg geo.pen geo.metric arr per l s0 ⟨0, 0⟩ ⟨0, 0⟩ 0 ≤ cfg.maxDashSteps then
      streamD cfg b line dm geo.pen geo.metric arr per (dashD0 arr ph) l
        (DashS.ofPts b line dm geo.pen geo.metric arr
          ((look cfg geo.pen geo.metric l s0 ⟨0, 0⟩ ⟨0, 0⟩).fuel arr per) (dashD0 arr ph) #[]
          #[] 0 0) ⟨0, 0⟩ ⟨0, 0⟩ false
    else
      streamS cfg b line dm geo.pen geo.metric l
        (SolidS.ofPts b line.join dm geo.pen geo.metric #[] #[] 0 0) ⟨0, 0⟩ ⟨0, 0⟩ false false

/-- **`strokeDPathS` is `strokeDPathC`.** -/
theorem strokeDPathS_eq (cfg : Config) (b : Budget) (geo : Geo) (line : LineStyle) (p : DPath) :
    strokeDPathS cfg b geo line p = strokeDPathC cfg b geo line p := by
  unfold strokeDPathS strokeDPathC
  dsimp only
  split
  · exact streamS_eq cfg b line _ geo.pen geo.metric p.toList {} #[] 0 0 rfl
  · rename_i dp _
    obtain ⟨arr, per, ph⟩ := dp
    dsimp only
    have hsub : (p.toList.foldl (pSeg cfg) {}).done.toList ++ [(p.toList.foldl (pSeg cfg) {}).cur] =
        (subpaths cfg p).toList := by
      unfold subpaths
      rw [Array.toList_push, Array.foldl_toList]
    have hscan := lenScan_eq cfg geo.pen geo.metric arr per p.toList {} 0 rfl
    rw [hsub, Nat.zero_add] at hscan
    have hd := streamD_eq cfg b line (dminOf (miterOf line)) geo.pen geo.metric arr per ph
      p.toList {} #[] 0 0 rfl
    have hs := streamS_eq cfg b line (dminOf (miterOf line)) geo.pen geo.metric p.toList {} #[] 0 0
      rfl
    rw [streamC_subpaths, ← strokeSubsC_map] at hd hs
    simp only [hscan, List.map_map, Function.comp_def]
    by_cases hb : (List.map (fun s => dashEstimate arr per (mkSegs geo.pen geo.metric s.pts))
        (subpaths cfg p).toList).sum ≤ cfg.maxDashSteps
    · simp only [hb, ↓reduceIte]
      exact hd
    · simp only [hb, ↓reduceIte]
      exact hs

/-- The compiler runs `strokeDPathS` for `strokeDPathC` (`strokeDPathS_eq`). -/
@[csimp] theorem strokeDPathC_eq_strokeDPathS : @strokeDPathC = @strokeDPathS := by
  funext cfg b geo line p
  exact (strokeDPathS_eq cfg b geo line p).symm

/-- **Stroke a device path within the room** `room` of a fill over `win` (task 13.54): the
outline of `strokeDPath`, or `none` when its construction stopped (its charge exceeded the
room). -/
def strokeDPathR (cfg : Config) (room : Nat) (win : IRect) (geo : Geo) (line : LineStyle)
    (p : DPath) : Option (Array Edge) :=
  let c := strokeDPathC cfg (.ofWin cfg room win) geo line p
  if c.stop then none else some c.es

/-- An outline `strokeDPathR` returns is `strokeDPath`'s. -/
theorem strokeDPathR_some (cfg : Config) (room : Nat) (win : IRect) (geo : Geo)
    (line : LineStyle) (p : DPath) (es : Array Edge)
    (h : strokeDPathR cfg room win geo line p = some es) : es = strokeDPath cfg geo line p := by
  unfold strokeDPathR at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hs
    cases h
    exact strokeDPathC_eq cfg _ geo line p (by simpa using hs)

/-- **Stroke a page-space path within the room** (`strokeEdges`, checked as `strokeDPathR`). -/
def strokeEdgesR (view : Aff) (path : Content.Path) (style : Content.StrokeStyle) (room : Nat)
    (win : IRect) (cfg : Config := {}) : Option (Array Edge) :=
  let geo := Geo.make (userToSub view style.ctm) (Fixed.toRat style.line.width) cfg
  strokeDPathR cfg room win geo style.line (ofContentPath view path cfg)

/-- An outline `strokeEdgesR` returns is `strokeEdges`'s. -/
theorem strokeEdgesR_some (view : Aff) (path : Content.Path) (style : Content.StrokeStyle)
    (room : Nat) (win : IRect) (cfg : Config) (es : Array Edge)
    (h : strokeEdgesR view path style room win cfg = some es) :
    es = strokeEdges view path style cfg :=
  strokeDPathR_some cfg room win _ style.line _ es h

/-! ## 10. Reference stroker (`Rat`, task 7.2i)

The specification of sections 4–8: the same pipeline written with plain `Rat` arithmetic on
the grid-rounded frame. Every point is `fpt lim (gp c + gq α · A' + gq β · B')` with
`A' = (ax, ay)/2¹⁶`, `B' = (nx, ny)/2¹⁶` (`frameA`, `frameN`); a miter join compares
`2 ≤ (1 + cos θ)·ml²` with the grid cosine `cos θ = t₁·t₂` (`frameT`) and puts the tip at
`v + σ·gq(1/(1 + cos θ))·(B₁' + B₂')`; segments come from `mkSegSpec`, device paths from
`Fill.ofContentPathSpec`, polygon orientation from `area2`. `strokeEdges` must return exactly
the edges of `strokeEdgesSpec` (suite `raster-stroke-spec`). -/

/-- The grid offset `A'` of a segment, as an exact point. -/
def frameA (g : SegG) : Pt := ⟨(g.ax : Rat) / (fone : Rat), (g.ay : Rat) / (fone : Rat)⟩

/-- The grid offset `B'` of a segment. -/
def frameN (g : SegG) : Pt := ⟨(g.nx : Rat) / (fone : Rat), (g.ny : Rat) / (fone : Rat)⟩

/-- The grid unit tangent of a segment (pen space). -/
def frameT (g : SegG) : Pt := ⟨(g.tx : Rat) / (fone : Rat), (g.ty : Rat) / (fone : Rat)⟩

/-- Reference `off`: `gp c + gq α · A' + gq β · B'`, rounded and clamped. -/
def offR (g : SegG) (c : Pt) (α β : Rat) : FPt :=
  fpt g.lim (padd (gp c) (padd (psc (gq α) (frameA g)) (psc (gq β) (frameN g))))

/-- Reference `emit` (orientation by `area2`). -/
def emitR (pen : Pen) (es : Array Edge) (pts : Array FPt) : Array Edge :=
  if pts.size ≤ pen.polyCap then pushPoly es (if area2 pts < 0 then pts.reverse else pts) else es

/-- Reference `quadPts`. -/
def quadPtsR (g : SegG) (c0 c1 : Pt) : Array FPt :=
  #[offR g c0 0 1, offR g c1 0 1, offR g c1 0 (-1), offR g c0 0 (-1)]

/-- Reference `penPts`. -/
def penPtsR (pen : Pen) (g : SegG) (c : Pt) : Array FPt :=
  pen.circle.map fun cs => offR g c cs.x cs.y

/-- Reference `capStart`. -/
def capStartR (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Pt) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emitR pen es (penPtsR pen g c)
  | .square => emitR pen es #[offR g c (-1) (-1), offR g c (-1) 1, offR g c 0 1, offR g c 0 (-1)]

/-- Reference `capEnd`. -/
def capEndR (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Pt) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emitR pen es (penPtsR pen g c)
  | .square => emitR pen es #[offR g c 0 (-1), offR g c 0 1, offR g c 1 1, offR g c 1 (-1)]

/-- Reference `dot`. -/
def dotR (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Pt) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emitR pen es (penPtsR pen g c)
  | .square => emitR pen es #[offR g c (-1) (-1), offR g c (-1) 1, offR g c 1 1, offR g c 1 (-1)]

/-- Reference `join` (miter limit `ml` as a rational). -/
def joinR (jn : LineJoin) (ml : Rat) (pen : Pen) (es : Array Edge) (g1 g2 : SegG) : Array Edge :=
  let v := toPt g2.p
  let jn := if g2.smooth then LineJoin.miter else jn
  let ml := if g2.smooth then smoothMiterLimit else ml
  match jn with
  | .round => emitR pen es (penPtsR pen g1 v)
  | _ =>
    let cr := g1.d.x * g2.d.y - g1.d.y * g2.d.x
    if cr = 0 then es
    else
      let σ : Rat := if decide (0 < cr) = decide (0 < pen.map.det) then -1 else 1
      let p1 := offR g1 v 0 σ
      let p2 := offR g2 v 0 σ
      let t1 := frameT g1
      let t2 := frameT g2
      let c := t1.x * t2.x + t1.y * t2.y
      if jn = .miter ∧ 2 ≤ (1 + c) * (ml * ml) then
        let tip := fpt g2.lim (padd v (psc (σ * gq (1 / (1 + c))) (padd (frameN g1) (frameN g2))))
        emitR pen es #[fpt g2.lim v, p1, tip, p2]
      else emitR pen es #[fpt g2.lim v, p1, p2]

/-- Reference `mkSegs` (segments from `mkSegSpec`). -/
def mkSegsSpec (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) : Array SegG :=
  match pts[0]? with
  | none => #[]
  | some (p0, s0) =>
    (pts.foldl (fun (acc : Array SegG × FPt × Bool) (q : FPt × Bool) =>
      if q.1 = acc.2.1 then acc else (acc.1.push (mkSegSpec pen metric acc.2.1 q.1 acc.2.2), q))
      (#[], p0, s0)).1

/-- Reference `solidSub`. -/
def solidSubR (line : LineStyle) (ml : Rat) (pen : Pen) (segs : Array SegG) (closed : Bool)
    (es : Array Edge) : Array Edge :=
  let r := segs.foldl (fun (acc : Array Edge × Option SegG) g =>
    (emitR pen (match acc.2 with
      | none => acc.1
      | some g0 => joinR line.join ml pen acc.1 g0 g) (quadPtsR g (toPt g.p) (toPt g.q)), some g))
    (es, none)
  match segs[0]?, segs.back? with
  | some g0, some gl =>
    if closed then joinR line.join ml pen r.1 gl g0
    else capEndR line.cap pen (capStartR line.cap pen r.1 g0 (toPt g0.p)) gl (toPt gl.q)
  | _, _ => r.1

/-- Reference `dashEnd`. -/
def dashEndR (line : LineStyle) (pen : Pen) (es : Array Edge) (g : SegG) (d : DashSt) :
    Array Edge :=
  if d.fresh ∧ d.rem = 0 then dotR line.cap pen es g (along g d.s)
  else
    let c0 := along g d.s
    let c1 := along g (d.s + d.rem)
    let es1 := if d.fresh then capStartR line.cap pen es g c0 else es
    capEndR line.cap pen (emitR pen es1 (quadPtsR g c0 c1)) g c1

/-- Reference `dashThrough`. -/
def dashThroughR (line : LineStyle) (ml : Rat) (pen : Pen) (segs : Array SegG) (es : Array Edge)
    (g : SegG) (d : DashSt) : Array Edge :=
  let c0 := along g d.s
  let es1 := if d.fresh then capStartR line.cap pen es g c0 else es
  let es2 := emitR pen es1 (quadPtsR g c0 (toPt g.q))
  match segs[d.i + 1]? with
  | some g2 => joinR line.join ml pen es2 g g2
  | none => capEndR line.cap pen es2 g (toPt g.q)

/-- Reference `dashLoop`. -/
def dashLoopR (line : LineStyle) (ml : Rat) (pen : Pen) (segs : Array SegG) (arr : Array Rat) :
    Nat → DashSt → Array Edge → Array Edge
  | 0, _, es => es
  | fuel + 1, d, es =>
    match segs[d.i]? with
    | none => es
    | some g =>
      let left := g.len - d.s
      if d.rem ≤ left then
        let es' := if d.idx % 2 = 0 then dashEndR line pen es g d else es
        let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
        dashLoopR line ml pen segs arr fuel
          { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true } es'
      else if left ≤ 0 then
        dashLoopR line ml pen segs arr fuel { d with i := d.i + 1, s := 0 } es
      else
        let es' := if d.idx % 2 = 0 then dashThroughR line ml pen segs es g d else es
        dashLoopR line ml pen segs arr fuel
          { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false } es'

/-- Reference `strokeSub`. -/
def strokeSubR (line : LineStyle) (ml : Rat) (pen : Pen) (dash : Option (Array Rat × Rat × Rat))
    (segs : Array SegG) (sub : Sub) (est : Nat) (es : Array Edge) : Array Edge :=
  if segs.size = 0 then
    match sub.pts[0]?, line.cap with
    | some (p, _), .round =>
      if sub.drawn then dotR .round pen es (mkSegSpec pen .pen p ⟨p.x + 1, p.y⟩ false) (toPt p)
      else es
    | _, _ => es
  else
    match dash with
    | none => solidSubR line ml pen segs sub.closed es
    | some (arr, _, ph) =>
      let st := dashStartGo arr ph arr.size 0 0
      dashLoopR line ml pen segs arr (segs.size + est + 1) { idx := st.1, rem := st.2 } es

/-- Reference `strokeSubs`. -/
def strokeSubsR (line : LineStyle) (ml : Rat) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    List (Array SegG × Sub × Nat) → Array Edge → Array Edge
  | [], es => es
  | (segs, sub, est) :: rest, es =>
    strokeSubsR line ml pen dash rest (strokeSubR line ml pen dash segs sub est es)

/-- **Reference stroker** for a device path (the specification of `strokeDPath`). -/
def strokeDPathSpec (cfg : Config) (geo : Geo) (line : LineStyle) (p : DPath) : Array Edge :=
  let subs := (subpaths cfg p).toList
  let sg := subs.map fun s => (mkSegsSpec geo.pen geo.metric s.pts, s)
  let ml := miterOf line
  let dash := match geo.metric with
    | .none => none
    | _ => dashSetup line.dash
  match dash with
  | none => strokeSubsR line ml geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]
  | some dp =>
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubsR line ml geo.pen (some dp) ests #[]
    else strokeSubsR line ml geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]

/-- **Reference stroker** for a page-space path (the specification of `strokeEdges`; device
path from `Fill.ofContentPathSpec`). -/
def strokeEdgesSpec (view : Aff) (path : Content.Path) (style : Content.StrokeStyle)
    (cfg : Config := {}) : Array Edge :=
  let geo := Geo.make (userToSub view style.ctm) (Fixed.toRat style.line.width) cfg
  strokeDPathSpec cfg geo style.line (ofContentPathSpec view path cfg)

/-! ## 11. Checks (user space = device pixels, `L = 256·I`, window 100 × 100) -/

/-- A pixel point (test helper). -/
private def tp (x y : Int) : FPt := ⟨x * 256, y * 256⟩

/-- An open polyline through pixel points. -/
private def tline (pts : List (Int × Int)) : DPath :=
  match pts with
  | [] => #[]
  | (x, y) :: rest =>
    #[DSeg.moveTo (tp x y)] ++ (rest.map fun (a, b) => DSeg.lineTo (tp a b)).toArray

/-- Line style with width 1 (the width comes from `Geo.make`). -/
private def tstyle (cap : LineCap := .butt) (jn : LineJoin := .miter) (ml : Int := 10)
    (dash : List Int := []) : LineStyle :=
  { cap, join := jn, miterLimit := Content.Fixed.ofInt ml,
    dash := { array := dash.map Content.Fixed.ofInt } }

/-- Coverage total of a stroke (255 per covered pixel). -/
private def tcov (w sx : Rat) (l : LineStyle) (p : DPath) : Nat :=
  (fillEdges (strokeDPath {} (Geo.make (Aff.scale (256 * sx) 256) w) l p) .nonzero
    ⟨0, 0, 100, 100⟩).total

-- Horizontal line, width 2, butt caps: the exact 20 × 2 rectangle.
#guard tcov 2 1 (tstyle) (tline [(10, 10), (30, 10)]) == 40 * 255
-- Square caps add w/2 at each end: w² = 4 px² more.
#guard tcov 2 1 (tstyle .square) (tline [(10, 10), (30, 10)]) == 44 * 255
-- Right angle, width 4: miter fills the 2 × 2 corner square, bevel half of it.
#guard tcov 4 1 (tstyle) (tline [(10, 10), (30, 10), (30, 30)]) == 160 * 255
#guard
  let b := tcov 4 1 (tstyle (jn := .bevel)) (tline [(10, 10), (30, 10), (30, 30)])
  157 * 255 < b && b < 159 * 255
-- A sharp angle exceeds miter limit 10 (falls back to bevel) but not 100.
#guard tcov 2 1 (tstyle (ml := 10)) (tline [(10, 50), (60, 50), (10, 52)]) ==
  tcov 2 1 (tstyle (jn := .bevel)) (tline [(10, 50), (60, 50), (10, 52)])
#guard tcov 2 1 (tstyle (ml := 100)) (tline [(10, 50), (60, 50), (10, 52)]) >
  tcov 2 1 (tstyle (ml := 10)) (tline [(10, 50), (60, 50), (10, 52)]) + 40 * 255
-- Dashes [3 1] on a 40-long line: on/(on + off) = 3/4 of the 80 px² solid area.
#guard tcov 2 1 (tstyle (dash := [3, 1])) (tline [(10, 10), (50, 10)]) == 60 * 255
-- Non-uniform CTM (x scaled by 3): a vertical line of user width 2 is 6 px wide.
#guard tcov 2 3 (tstyle) (tline [(10, 10), (10, 30)]) == 120 * 255
-- Zero width: a visible hairline about one pixel wide.
#guard
  let t := tcov 0 1 (tstyle) (tline [(10, 10), (30, 10)])
  19 * 255 ≤ t && t ≤ 21 * 255
-- Degenerate subpath: a disc with round caps, nothing with butt caps.
#guard tcov 2 1 (tstyle .round) (tline [(10, 10), (10, 10)]) > 2 * 255
#guard tcov 2 1 (tstyle .butt) (tline [(10, 10), (10, 10)]) == 0
-- Square root: √2 to 20 bits, and exact squares.
#guard sqrtQ 2 * sqrtQ 2 ≤ 2 && 2 < (sqrtQ 2 + 1 / 1048576) * (sqrtQ 2 + 1 / 1048576)
#guard sqrtQ (9 / 4) == 3 / 2 && sqrtQ 0 == 0
-- The pen circle points lie exactly on the unit circle.
#guard (circleTable 5).size == 20 && (circleTable 5).all fun p => p.x * p.x + p.y * p.y == 1
-- the integer grid table is the rounded `Rat` table (every chord count up to the default cap)
#guard (List.range 65).all fun m =>
  circleTableI m == (circleTable m).map fun p => (gridQ p.x, gridQ p.y)
-- The fast stroker equals the reference: round joins and caps, dashes, a curve with miter
-- joins, a non-uniform pen.
#guard
  let p := tline [(10, 10), (30, 10), (30, 30), (12, 40)]
  let g := Geo.make (Aff.scale 256 256) 3
  let l := tstyle .round .round 10 [3, 1]
  strokeDPath {} g l p == strokeDPathSpec {} g l p
#guard
  let p : DPath := #[.moveTo (tp 10 10), .curveTo (tp 40 10) (tp 40 40) (tp 10 50)]
  let g := Geo.make (Aff.scale (3 * 256) 256) 2
  strokeDPath {} g (tstyle .square) p == strokeDPathSpec {} g (tstyle .square) p
-- The streamed dashed stroker (`strokeDPathC` runs `strokeDPathS`, task 13.58) builds
-- `strokeDPath`'s outline: several subpaths (closed, curved, repeated points, a lone point with
-- round caps), a zero-length dash, the solid fallback when the estimates exceed the budget, and
-- a stop with at most `room / S + 3·polyCap` edges held.
#guard
  let p : DPath := #[.moveTo (tp 10 10), .lineTo (tp 30 10), .lineTo (tp 30 10),
    .curveTo (tp 40 20) (tp 40 40) (tp 20 45), .closePath, .moveTo (tp 50 50), .moveTo (tp 60 60),
    .lineTo (tp 60 60), .lineTo (tp 90 61), .lineTo (tp 70 90)]
  let g := Geo.make (Aff.scale 256 256) 3
  let b : Budget := .ofWin {} 100000000 ⟨0, 0, 100, 100⟩
  [tstyle .round .round 10 [3, 1], tstyle .square .miter 10 [0, 4], tstyle .butt .bevel 10 [5],
    tstyle .round .miter 10 [7, 2, 1]].all fun l =>
    let c := strokeDPathC {} b g l p
    !c.stop && c.es == strokeDPath {} g l p && c.n == c.es.size &&
      (strokeDPathC { maxDashSteps := 20 } b g l p).es == strokeDPath { maxDashSteps := 20 } g l p
#guard
  let p := tline [(10, 10), (90, 12), (12, 30), (88, 50), (10, 70), (90, 90)]
  let g := Geo.make (Aff.scale 256 256) 2
  let l := tstyle .round .round 10 [2, 1]
  let c := strokeDPathC {} (.ofWin {} 2000 ⟨0, 0, 100, 100⟩) g l p
  c.stop && c.es.size ≤ 2000 / ({} : Config).samples + 3 * g.pen.polyCap &&
    (strokeDPath {} g l p).size > c.es.size
-- Grid values: `dminOf 4 = smoothDmin`, `rnd32` rounds halves up, `gridQ` rounds to 2⁻¹⁶.
#guard dminOf smoothMiterLimit == smoothDmin
#guard rnd32 (-2147483648) == 0 && rnd32 2147483648 == 1 && rnd32 (-2147483649) == -1
#guard gridQ (1 / 3) == 21845 && gridQ (-1 / 2) == -32768

end SafePdf.Core.Raster.Stroke
