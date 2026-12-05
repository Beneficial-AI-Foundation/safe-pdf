import SafePdf.Core.Crypt.Rsa

/-!
# ECDSA signature verification over P-256 and P-384 (Plan.md §6 Phase 14, task 14.4)

The ECDSA verification primitive that CMS signatures in PDF need (14.6): FIPS 186-4 §6.4
(ECDSA verification, hash truncation) over the NIST prime curves P-256 and P-384 (FIPS 186-4
Appendix D.1.2.3–4), with public keys in SEC 1 v2 §2.3.4 encoding.

* **Prime-field arithmetic** over `Nat` with explicit reduction: `addMod`, `subMod`, `mulMod`
  and the inverse `invMod a = a ^ (p - 2) mod p` (Fermat, through 14.3's `Rsa.powMod`, which
  is structurally total and proved equal to `^`/`%`). Proved: every operation's result is
  reduced (`addMod_lt`, `subMod_lt`, `mulMod_lt`, `invMod_lt`) and `subMod` undoes addition
  (`subMod_add`). Fermat's little theorem (that `invMod` is an inverse for prime `p`) is not
  proved here; it is checked on the curve primes and orders by `#guard`s and the vectors.
* **Points** in Jacobian coordinates (`Jac`: `(X, Y, Z)` stands for `(X/Z², Y/Z³)`), with the
  **point at infinity a separate constructor** (`Jac.infinity`), never an encoding like
  `Z = 0`: doubling returns it for `Y = 0`, addition for `P + (−P)` and passes it through on
  either side, and the addition of a point to itself is routed to doubling explicitly (the
  "Shamir edge cases"). Affine conversion (`Jac.toAffine?`) is the only inversion of a
  point operation. `u₁·G + u₂·Q` is one interleaved double-and-add loop (Shamir's trick)
  over the bits of the larger scalar: a fixed number of iterations, no recursion.
* **Verification** (`verifyDigest`, FIPS 186-4 §6.4.2): the public key is checked (both
  coordinates below `p`, on the curve; both curves have cofactor 1, so every finite curve
  point has order `n` and no subgroup check is needed), then `1 ≤ r, s < n`, then
  `e` = the leftmost `min(N, outlen)` bits of the digest, `N` the bit length of `n`
  (§6.4 truncation), `w = s⁻¹`, `u₁ = e·w`, `u₂ = r·w` (mod `n`), `R = u₁·G + u₂·Q`; the
  signature is valid iff `R` is finite and `x(R) mod n = r`.
* **Public keys** (`decodePoint`): uncompressed `0x04 ‖ X ‖ Y` and also **compressed**
  `0x02/0x03 ‖ X` points: both primes are `≡ 3 (mod 4)`, so the square root is the single
  exponentiation `(x³ + ax + b) ^ ((p + 1) / 4)`, checked by squaring (a non-residue is
  `notOnCurve`). Refused: the infinity encoding `0x00` (`pointAtInfinity`), the hybrid forms
  `0x06/0x07` and any wrong length (`badPoint`), a coordinate `≥ p` (`badPoint`).
* **Signatures**: `r` and `s` as numbers (`verifyDigest`), or encoded — the DER
  `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` (RFC 3279 §2.2.3, the CMS form)
  decoded **strictly** by `decodeDer` (minimal lengths, minimal non-negative integers, no
  trailing bytes; BER variants refused), or the fixed-width `r ‖ s` of IEEE P1363
  (`decodeP1363`). `decodeDer` is self-contained so that this task does not depend on 14.1's
  DER layer; 14.6 may route the signature through `Core.Der` instead.
* **Hash hook**: the digest-level `verifyDigest` takes any digest (SHA-1 too: the truncation
  rule is hash-agnostic), `verifyWith` takes an `Rsa.HashFn`, and `verify` resolves an
  `Rsa.HashAlg` through `Rsa.HashAlg.fn?` (SHA-256/384/512 here; SHA-1 is 14.2's and plugs in
  there, untouched by this file). The OIDs that name the curves and the `ecdsa-with-SHA*`
  algorithms (RFC 5480 §2.1.1.1, RFC 5758 §3.2) are constants here for 14.6's resolution.

The curves are fixed (`CurveId`): the work of one verification is bounded by the curve size
(a 384-step loop of point operations on numbers below `p²`), so no `Limits` field is
needed. All inputs of a verification (key, message, signature) are public: there is **no
constant-time requirement**, and the code makes no attempt at one. Every byte access is
bounds-checked with a default; no `partial`, no `!` indexing.
-/

namespace SafePdf.Core.Crypt.Ecdsa

open SafePdf.Core.Crypt.Rsa (powMod powMod_lt os2ip HashAlg HashFn)

/-! ## Prime-field arithmetic -/

/-- `a + b mod p`. -/
def addMod (p a b : Nat) : Nat := (a + b) % p

/-- `a − b mod p`, for any `a`, `b` (both reduced first, so no truncated subtraction). -/
def subMod (p a b : Nat) : Nat := (a % p + (p - b % p)) % p

/-- `a · b mod p`. -/
def mulMod (p a b : Nat) : Nat := a * b % p

/-- The inverse of `a` modulo a prime `p`, by Fermat's little theorem: `a ^ (p − 2) mod p`
(0 for `a ≡ 0`). -/
def invMod (p a : Nat) : Nat := powMod a (p - 2) p

/-- `addMod` is reduced. -/
theorem addMod_lt (p a b : Nat) (hp : 0 < p) : addMod p a b < p := Nat.mod_lt _ hp

/-- `subMod` is reduced. -/
theorem subMod_lt (p a b : Nat) (hp : 0 < p) : subMod p a b < p := Nat.mod_lt _ hp

/-- `mulMod` is reduced. -/
theorem mulMod_lt (p a b : Nat) (hp : 0 < p) : mulMod p a b < p := Nat.mod_lt _ hp

/-- `invMod` is reduced. -/
theorem invMod_lt (p a : Nat) (hp : 0 < p) : invMod p a < p := powMod_lt _ _ _ hp

/-- `subMod` undoes addition: `(a − b) + b ≡ a (mod p)`. -/
theorem subMod_add (p a b : Nat) (hp : 0 < p) : (subMod p a b + b) % p = a % p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt _ hp
  have hdiv := Nat.mod_add_div b p
  rw [Nat.mod_add_mod]
  have h : a % p + (p - b % p) + b = a % p + p * (1 + b / p) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-! ## Curves -/

/-- A short Weierstrass curve `y² = x³ + ax + b` over the prime field `𝔽_p`, with a base point
`G = (gx, gy)` of prime order `n` (cofactor 1). -/
structure Curve where
  /-- The field prime. -/
  p : Nat
  /-- The coefficient `a`. -/
  a : Nat
  /-- The coefficient `b`. -/
  b : Nat
  /-- The base point's x-coordinate. -/
  gx : Nat
  /-- The base point's y-coordinate. -/
  gy : Nat
  /-- The order of the base point. -/
  n : Nat

/-- P-256 (FIPS 186-4 D.1.2.3; secp256r1, prime256v1). -/
def p256 : Curve where
  p := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  a := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- P-384 (FIPS 186-4 D.1.2.4; secp384r1). -/
def p384 : Curve where
  p := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
  a := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc
  b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  gx := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
  gy := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f
  n := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

/-- The curves this verifier supports. -/
inductive CurveId where
  | p256
  | p384
  deriving Repr, DecidableEq, Inhabited

/-- The parameters of a supported curve. -/
def CurveId.curve : CurveId → Curve
  | .p256 => Ecdsa.p256
  | .p384 => Ecdsa.p384

/-- The byte length of a field element (and of the order, for both curves): 32 or 48. -/
def Curve.byteLen (c : Curve) : Nat := (c.p.log2 + 8) / 8

/-- The bit length `N` of the order `n` (FIPS 186-4 §6.4): 256 or 384. -/
def Curve.orderBits (c : Curve) : Nat := c.n.log2 + 1

/-- The right-hand side `x³ + ax + b mod p` of the curve equation. -/
def Curve.rhs (c : Curve) (x : Nat) : Nat :=
  addMod c.p (mulMod c.p (mulMod c.p x x) x) (addMod c.p (mulMod c.p c.a x) c.b)

/-- An affine point `(x, y)`: a public key or the base point (never the point at infinity). -/
structure Point where
  /-- The x-coordinate. -/
  x : Nat
  /-- The y-coordinate. -/
  y : Nat
  deriving Repr, DecidableEq

/-- Whether `(x, y)` satisfies the curve equation modulo `p`. -/
def Curve.onCurve (c : Curve) (q : Point) : Bool :=
  mulMod c.p q.y q.y == c.rhs q.x

/-- The base point `G`. -/
def Curve.g (c : Curve) : Point := ⟨c.gx, c.gy⟩

/-! ## Jacobian point arithmetic -/

/-- A point in Jacobian coordinates: `pt X Y Z` stands for the affine `(X/Z², Y/Z³)`
(coordinates reduced mod `p`, `Z ≢ 0`); the point at infinity is its own constructor. -/
inductive Jac where
  /-- The point at infinity (the group identity). -/
  | infinity
  /-- A finite point `(X/Z², Y/Z³)`. -/
  | pt (x y z : Nat)
  deriving Repr, Inhabited

/-- An affine point as a Jacobian point (`Z = 1`). -/
def Jac.ofPoint (q : Point) : Jac := .pt q.x q.y 1

/-- Point doubling (`2P`; the classical Jacobian formulas for a general `a`):
`S = 4XY²`, `M = 3X² + aZ⁴`, `X' = M² − 2S`, `Y' = M(S − X') − 8Y⁴`, `Z' = 2YZ`. A point
with `Y = 0` has order 2 and doubles to infinity; infinity doubles to itself. -/
def Jac.double (c : Curve) : Jac → Jac
  | .infinity => .infinity
  | .pt x y z =>
    if y % c.p = 0 then .infinity
    else
      let p := c.p
      let yy := mulMod p y y
      let s := mulMod p 4 (mulMod p x yy)
      let zz := mulMod p z z
      let m := addMod p (mulMod p 3 (mulMod p x x)) (mulMod p c.a (mulMod p zz zz))
      let x3 := subMod p (mulMod p m m) (mulMod p 2 s)
      let y3 := subMod p (mulMod p m (subMod p s x3)) (mulMod p 8 (mulMod p yy yy))
      let z3 := mulMod p 2 (mulMod p y z)
      .pt x3 y3 z3

/-- Point addition (`P + Q`; the add-1998-cmo-2 formulas), with every special case
explicit: infinity on either side is the identity; equal x-coordinates (`U₁ = U₂`) mean
`P = Q` (then doubling) or `P = −Q` (then infinity). Otherwise `H = U₂ − U₁`,
`R = S₂ − S₁`, `X' = R² − H³ − 2U₁H²`, `Y' = R(U₁H² − X') − S₁H³`, `Z' = H Z₁ Z₂`. -/
def Jac.add (c : Curve) : Jac → Jac → Jac
  | .infinity, q => q
  | q, .infinity => q
  | .pt x1 y1 z1, .pt x2 y2 z2 =>
    let p := c.p
    let z1z1 := mulMod p z1 z1
    let z2z2 := mulMod p z2 z2
    let u1 := mulMod p x1 z2z2
    let u2 := mulMod p x2 z1z1
    let s1 := mulMod p y1 (mulMod p z2 z2z2)
    let s2 := mulMod p y2 (mulMod p z1 z1z1)
    if u1 = u2 then
      if s1 = s2 then Jac.double c (.pt x1 y1 z1) else .infinity
    else
      let h := subMod p u2 u1
      let r := subMod p s2 s1
      let hh := mulMod p h h
      let hhh := mulMod p h hh
      let v := mulMod p u1 hh
      let x3 := subMod p (subMod p (mulMod p r r) hhh) (mulMod p 2 v)
      let y3 := subMod p (mulMod p r (subMod p v x3)) (mulMod p s1 hhh)
      let z3 := mulMod p h (mulMod p z1 z2)
      .pt x3 y3 z3

/-- The affine form of a Jacobian point: `none` for infinity, else `(X/Z², Y/Z³)` (one field
inversion). -/
def Jac.toAffine? (c : Curve) : Jac → Option Point
  | .infinity => none
  | .pt x y z =>
    let zi := invMod c.p z
    let zi2 := mulMod c.p zi zi
    some ⟨mulMod c.p x zi2, mulMod c.p y (mulMod c.p zi2 zi)⟩

/-- `u₁·P + u₂·Q` by Shamir's trick: one left-to-right pass over the bits of the larger
scalar, doubling the accumulator and adding `P`, `Q` or the precomputed `P + Q` per bit
pair. `max (log₂ u₁) (log₂ u₂) + 1` iterations; infinity anywhere is handled by
`Jac.add`/`Jac.double`. -/
def mulAdd (c : Curve) (u1 : Nat) (p : Jac) (u2 : Nat) (q : Jac) : Jac := Id.run do
  let pq := Jac.add c p q
  let len := max u1.log2 u2.log2 + 1
  let mut acc := Jac.infinity
  for i in [0:len] do
    let j := len - 1 - i
    acc := Jac.double c acc
    match u1.testBit j, u2.testBit j with
    | true, true => acc := Jac.add c acc pq
    | true, false => acc := Jac.add c acc p
    | false, true => acc := Jac.add c acc q
    | false, false => pure ()
  return acc

/-- Scalar multiplication `k·P`. -/
def smul (c : Curve) (k : Nat) (p : Jac) : Jac := mulAdd c k p 0 .infinity

/-- Infinity is a left identity of `Jac.add`. -/
theorem add_infinity_left (c : Curve) (q : Jac) : Jac.add c .infinity q = q := by
  unfold Jac.add; rfl

/-- Infinity is a right identity of `Jac.add`. -/
theorem add_infinity_right (c : Curve) (q : Jac) : Jac.add c q .infinity = q := by
  cases q <;> rfl

/-- Infinity doubles to infinity. -/
theorem double_infinity (c : Curve) : Jac.double c .infinity = .infinity := by
  unfold Jac.double; rfl

/-! ## Failures, keys, signatures -/

/-- Why a verification failed. `invalid` is the ordinary "signature does not match"; the
others say that the inputs were unusable before any comparison. -/
inductive Failure where
  /-- The public key is not a well-formed SEC 1 point for the curve: unknown or hybrid
  prefix, wrong length, or a coordinate `≥ p`. -/
  | badPoint
  /-- The public key's coordinates do not satisfy the curve equation (for a compressed key:
  `x³ + ax + b` has no square root). -/
  | notOnCurve
  /-- The public key is the point at infinity (SEC 1 encoding `0x00`). -/
  | pointAtInfinity
  /-- The encoded signature is not a strict DER `ECDSA-Sig-Value` (or, for P1363, not
  exactly twice the order's byte length). -/
  | badSignatureEncoding
  /-- `r` or `s` is outside `[1, n − 1]` (FIPS 186-4 §6.4.2 step 1). -/
  | signatureOutOfRange
  /-- No implementation of the requested hash function (SHA-1 until 14.2 supplies it, and
  SHA-224; use `verifyDigest` with a digest computed elsewhere). -/
  | unsupportedHash
  /-- The verification equation fails: the signature is not valid for this digest and key. -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

/-- Checks a public key: both coordinates below `p` (`badPoint`), on the curve
(`notOnCurve`). -/
def checkPoint (c : Curve) (q : Point) : Except Failure Unit :=
  if c.p ≤ q.x ∨ c.p ≤ q.y then .error .badPoint
  else if !c.onCurve q then .error .notOnCurve
  else .ok ()

/-- Decodes a public key in SEC 1 v2 §2.3.4 encoding and checks it (`checkPoint`):
`0x04 ‖ X ‖ Y` (uncompressed) or `0x02/0x03 ‖ X` (compressed, `y` recovered as the square
root `rhs ^ ((p + 1) / 4)` of parity `prefix − 2`, valid since `p ≡ 3 mod 4`; other primes
refuse compressed points). `0x00` is the point at infinity; everything else is `badPoint`. -/
def decodePoint (c : Curve) (b : ByteArray) : Except Failure Point := do
  let k := c.byteLen
  match (b[0]? : Option UInt8) with
  | some 0x04 =>
    if b.size ≠ 2 * k + 1 then throw .badPoint
    let q : Point := ⟨os2ip (b.extract 1 (k + 1)), os2ip (b.extract (k + 1) (2 * k + 1))⟩
    checkPoint c q
    return q
  | some 0x00 => throw .pointAtInfinity
  | some tag =>
    if tag ≠ 0x02 ∧ tag ≠ 0x03 then throw .badPoint
    if b.size ≠ k + 1 ∨ c.p % 4 ≠ 3 then throw .badPoint
    let x := os2ip (b.extract 1 (k + 1))
    if c.p ≤ x then throw .badPoint
    let rhs := c.rhs x
    let y0 := powMod rhs ((c.p + 1) / 4) c.p
    if mulMod c.p y0 y0 ≠ rhs then throw .notOnCurve
    let y := if y0 % 2 = (tag.toNat - 2) then y0 else (c.p - y0) % c.p
    let q : Point := ⟨x, y⟩
    checkPoint c q
    return q
  | none => throw .badPoint

/-- A DER length at offset `i` (X.690 §10.1, definite form, minimal): one byte `< 0x80`, or
`0x81 L` with `L ≥ 0x80`, or `0x82 L₁ L₂` with value `≥ 0x100`; returns the length and the
offset after it. -/
def derLen (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match b[i]? with
  | none => none
  | some l =>
    if l < 0x80 then some (l.toNat, i + 1)
    else if l = 0x81 then
      match b[i + 1]? with
      | some v => if 0x80 ≤ v then some (v.toNat, i + 2) else none
      | none => none
    else if l = 0x82 then
      match b[i + 1]?, b[i + 2]? with
      | some h, some lo =>
        let v := h.toNat * 256 + lo.toNat
        if 0x100 ≤ v then some (v, i + 3) else none
      | _, _ => none
    else none

/-- A DER INTEGER at offset `i` that is non-negative and minimally encoded (X.690 §8.3):
at least one content byte, top bit clear, no leading `0x00` unless the next byte has its top
bit set; returns the value and the offset after it. -/
def derUInt (b : ByteArray) (i : Nat) : Option (Nat × Nat) := do
  if b[i]? ≠ some 0x02 then none
  let (len, j) ← derLen b (i + 1)
  if len = 0 ∨ b.size < j + len then none
  let b0 := b[j]?.getD 0
  if 0x80 ≤ b0 then none
  if b0 = 0 ∧ 2 ≤ len ∧ (b[j + 1]?.getD 0) < 0x80 then none
  return (os2ip (b.extract j (j + len)), j + len)

/-- The DER `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` (RFC 3279 §2.2.3),
strictly: the SEQUENCE spans the whole input, both INTEGERs are minimal and non-negative,
nothing follows `s` inside the SEQUENCE. -/
def decodeDer (b : ByteArray) : Option (Nat × Nat) := do
  if b[0]? ≠ some 0x30 then none
  let (len, i) ← derLen b 1
  if i + len ≠ b.size then none
  let (r, j) ← derUInt b i
  let (s, k) ← derUInt b j
  if k ≠ b.size then none
  return (r, s)

/-- The IEEE P1363 signature `r ‖ s`, each exactly the order's byte length. -/
def decodeP1363 (c : Curve) (b : ByteArray) : Option (Nat × Nat) :=
  let k := c.byteLen
  if b.size ≠ 2 * k then none
  else some (os2ip (b.extract 0 k), os2ip (b.extract k (2 * k)))

/-! ## Verification (FIPS 186-4 §6.4.2) -/

/-- The integer `e` of a digest (FIPS 186-4 §6.4 step 3–4): the leftmost
`min(N, 8 · digest.size)` bits of the digest, `N` the bit length of `n`. Only the first
`⌈N / 8⌉` bytes are read, so an over-long digest costs nothing extra. -/
def digestToInt (c : Curve) (digest : ByteArray) : Nat :=
  let d := digest.extract 0 ((c.orderBits + 7) / 8)
  let bits := 8 * d.size
  let e := os2ip d
  if c.orderBits < bits then e >>> (bits - c.orderBits) else e

/-- The verification equation alone, on a checked key and range-checked `(r, s)`:
`R = (e·s⁻¹)·G + (r·s⁻¹)·Q`; true iff `R` is finite and `x(R) mod n = r`. -/
def equation (c : Curve) (q : Point) (e r s : Nat) : Bool :=
  let w := invMod c.n s
  let u1 := mulMod c.n e w
  let u2 := mulMod c.n r w
  match (mulAdd c u1 (.ofPoint c.g) u2 (.ofPoint q)).toAffine? c with
  | none => false
  | some pt => pt.x % c.n == r

/-- ECDSA verification over curve `c` given the digest (any hash: §6.4 truncation is
hash-agnostic): the key check, the range check `1 ≤ r, s < n`, then the equation. -/
def verifyDigestOn (c : Curve) (q : Point) (digest : ByteArray) (r s : Nat) :
    Except Failure Unit := do
  checkPoint c q
  if r = 0 ∨ c.n ≤ r ∨ s = 0 ∨ c.n ≤ s then throw .signatureOutOfRange
  if equation c q (digestToInt c digest) r s then return () else throw .invalid

/-- ECDSA verification (FIPS 186-4 §6.4.2) of `(r, s)` for `digest` under the public key `q`
on a supported curve. -/
def verifyDigest (cid : CurveId) (q : Point) (digest : ByteArray) (r s : Nat) :
    Except Failure Unit :=
  verifyDigestOn cid.curve q digest r s

/-- ECDSA verification of `(r, s)` for message `msg` hashed by `h`. -/
def verifyWith (cid : CurveId) (q : Point) (h : HashFn) (msg : ByteArray) (r s : Nat) :
    Except Failure Unit :=
  verifyDigest cid q (h.hash msg) r s

/-- ECDSA verification of `(r, s)` for message `msg` with hash `alg`; `unsupportedHash` when
`Rsa.HashAlg.fn?` has no implementation of it. -/
def verify (cid : CurveId) (q : Point) (alg : HashAlg) (msg : ByteArray) (r s : Nat) :
    Except Failure Unit :=
  match alg.fn? with
  | none => .error .unsupportedHash
  | some h => verifyWith cid q h msg r s

/-- ECDSA verification from encodings, the form CMS carries: a SEC 1 public key and a DER
`ECDSA-Sig-Value`, message hashed by `alg`. Key failures come before signature failures. -/
def verifyDer (cid : CurveId) (key : ByteArray) (alg : HashAlg) (msg sig : ByteArray) :
    Except Failure Unit := do
  let q ← decodePoint cid.curve key
  let some (r, s) := decodeDer sig | throw .badSignatureEncoding
  verify cid q alg msg r s

/-- A successful verification implies the key check and the range check passed: the key's
coordinates are below `p` and on the curve, and `1 ≤ r, s < n`. -/
theorem verifyDigestOn_ok {c : Curve} {q : Point} {digest : ByteArray} {r s : Nat}
    (h : verifyDigestOn c q digest r s = .ok ()) :
    q.x < c.p ∧ q.y < c.p ∧ c.onCurve q = true ∧ 0 < r ∧ r < c.n ∧ 0 < s ∧ s < c.n := by
  unfold verifyDigestOn checkPoint at h
  by_cases h1 : c.p ≤ q.x ∨ c.p ≤ q.y
  · simp [h1] at h; cases h
  · by_cases h2 : c.onCurve q = true
    · by_cases h3 : r = 0 ∨ c.n ≤ r ∨ s = 0 ∨ c.n ≤ s
      · simp [h1, h2, h3] at h; cases h
      · exact ⟨by omega, by omega, h2, by omega, by omega, by omega, by omega⟩
    · simp [h1, h2] at h; cases h

/-! ## Algorithm identifiers (for 14.6) -/

/-- The DER content bytes of `id-ecPublicKey` (1.2.840.10045.2.1, RFC 5480 §2.1.1). -/
def oidEcPublicKey : ByteArray := ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]⟩

/-- The DER content bytes of each curve's OID (RFC 5480 §2.1.1.1): `secp256r1`
1.2.840.10045.3.1.7 and `secp384r1` 1.3.132.0.34. -/
def CurveId.oid : CurveId → ByteArray
  | .p256 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩
  | .p384 => ⟨#[0x2b, 0x81, 0x04, 0x00, 0x22]⟩

/-- The curve named by an OID's DER content bytes. -/
def CurveId.ofOid? (oid : ByteArray) : Option CurveId :=
  [CurveId.p256, .p384].find? fun c => c.oid.data == oid.data

/-- The DER content bytes of the `ecdsa-with-SHA*` signature algorithm OIDs (RFC 3279
§2.2.3 for SHA-1, RFC 5758 §3.2 for SHA-2): 1.2.840.10045.4.1 and 1.2.840.10045.4.3.1–4. -/
def sigAlgOid : HashAlg → ByteArray
  | .sha1 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x01]⟩
  | .sha224 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x01]⟩
  | .sha256 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]⟩
  | .sha384 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03]⟩
  | .sha512 => ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04]⟩

/-- The hash of an `ecdsa-with-SHA*` signature algorithm OID. -/
def sigAlgOfOid? (oid : ByteArray) : Option HashAlg :=
  [HashAlg.sha1, .sha224, .sha256, .sha384, .sha512].find? fun a => (sigAlgOid a).data == oid.data

/-! ## Build-time checks

The suite `Tests/Ecdsa.lean` runs the NIST CAVP and Wycheproof vectors and OpenSSL-generated
cases; here the curve constants and a few signatures are checked when the module builds
(`#guard`, evaluated, never `decide`). -/

/-- Decodes a hex string (whitespace ignored); test helper. -/
private def fromHex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 :=
    if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
    else if 'A' ≤ c ∧ c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt8
    else 0
  let cs := (s.toList.filter (fun c => !c.isWhitespace)).toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit (cs.getD (2 * i) '0') * 16 + digit (cs.getD (2 * i + 1) '0'))
  return out

/-- Whether a Jacobian point is infinity; test helper. -/
private def Jac.isInf : Jac → Bool
  | .infinity => true
  | .pt .. => false

-- The primes' closed forms (FIPS 186-4 D.1.2), `a = −3`, `p ≡ 3 (mod 4)`, sizes.
#guard p256.p == 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
#guard p384.p == 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1
#guard [p256, p384].all fun c => c.a == c.p - 3 && c.p % 4 == 3
#guard p256.byteLen == 32 && p384.byteLen == 48
#guard p256.orderBits == 256 && p384.orderBits == 384
#guard [p256, p384].all fun c => (c.n.log2 + 8) / 8 == c.byteLen
-- Fermat checks of `p` and `n` (base 2 and 3), and `invMod` really inverts.
#guard [p256, p384].all fun c => [c.p, c.n].all fun m =>
  powMod 2 (m - 1) m == 1 && powMod 3 (m - 1) m == 1
#guard [p256, p384].all fun c => [c.p, c.n].all fun m =>
  [1, 2, 3, 12345, m - 1, m / 3].all fun a => mulMod m a (invMod m a) == 1
-- `G` is on the curve, `n·G = ∞`, `(n − 1)·G = −G`, `2G = G + G` in affine form.
#guard [p256, p384].all fun c => c.onCurve c.g
#guard [p256, p384].all fun c => (smul c c.n (.ofPoint c.g)).isInf
#guard [p256, p384].all fun c =>
  (smul c (c.n - 1) (.ofPoint c.g)).toAffine? c == some ⟨c.gx, c.p - c.gy⟩
#guard [p256, p384].all fun c =>
  (Jac.add c (.ofPoint c.g) (.ofPoint c.g)).toAffine? c ==
    (Jac.double c (.ofPoint c.g)).toAffine? c
#guard [p256, p384].all fun c =>
  (Jac.add c (.ofPoint c.g) (.ofPoint ⟨c.gx, c.p - c.gy⟩)).isInf
-- 3G computed two ways; `(k₁ + k₂)·G = k₁·G + k₂·G` via `mulAdd`.
#guard [p256, p384].all fun c =>
  (smul c 3 (.ofPoint c.g)).toAffine? c ==
    (Jac.add c (Jac.double c (.ofPoint c.g)) (.ofPoint c.g)).toAffine? c
#guard [p256, p384].all fun c =>
  (mulAdd c 1234567 (.ofPoint c.g) 7654321 (.ofPoint c.g)).toAffine? c ==
    (smul c (1234567 + 7654321) (.ofPoint c.g)).toAffine? c
-- Field-operation sanity.
#guard subMod 7 2 5 == 4 && subMod 7 5 2 == 3 && subMod 7 20 0 == 6 && addMod 7 5 4 == 2
-- Hash truncation (§6.4): a 64-byte digest keeps its top 256 / 384 bits.
#guard digestToInt p256 ⟨Array.replicate 64 0xff⟩ == 2 ^ 256 - 1
#guard digestToInt p384 ⟨(Array.replicate 48 0x01).push 0xff⟩ == os2ip ⟨Array.replicate 48 1⟩
#guard digestToInt p384 ⟨Array.replicate 32 0xab⟩ == os2ip ⟨Array.replicate 32 0xab⟩
#guard digestToInt p256 ⟨(Array.replicate 32 0x5a) ++ Array.replicate 100000 0xff⟩ ==
  os2ip ⟨Array.replicate 32 0x5a⟩
#guard digestToInt p256 .empty == 0
-- OIDs.
#guard CurveId.ofOid? (fromHex "2a8648ce3d030107") == some .p256
#guard CurveId.ofOid? (fromHex "2b81040022") == some .p384
#guard CurveId.ofOid? oidEcPublicKey == none
#guard sigAlgOfOid? (fromHex "2a8648ce3d040302") == some .sha256
#guard sigAlgOfOid? (fromHex "2a8648ce3d040304") == some .sha512
#guard sigAlgOfOid? (fromHex "2a8648ce3d0401") == some .sha1

/-- An OpenSSL P-256 public key (`openssl genpkey -algorithm EC
-pkeyopt ec_paramgen_curve:prime256v1`, the BIT STRING of `openssl pkey -pubout`). -/
private def key256 : ByteArray := fromHex ("04a73e34974b257722052a9d128f723cef2d1673e29dc9af" ++
  "99ba69dbd476fe7f5fb182fcea92a1cc0338607bd54a1c78f77718324c28e5da206db44aaff61db60b")
/-- `openssl dgst -sha256 -sign` of "abc" with `key256`'s private key (DER). -/
private def sig256 : ByteArray := fromHex ("304502200fa8c5dbf7c06374e03a501893e834126bfc1a7d" ++
  "83dba574bc781d2d09fed706022100cb92ba35421e241f426670d52f7194400c8fd724fd950f806baebd1dad3c907f")
/-- An OpenSSL P-384 public key (as `key256`, `secp384r1`). -/
private def key384 : ByteArray := fromHex ("04778d02bd1b768579bdb5db778038ec1abdeb0da672a9dc" ++
  "3ef211a8ddf3060e52edd076c51559ea08cb07518cdd299b02245c664481043ebcdfac4ed506a118b5839c82" ++
  "f4523b58222685051969cfe2a642d76d92c7a852768a95c1f988e33c4c")
/-- `openssl dgst -sha256 -sign` of "abc" with `key384`'s private key (DER). -/
private def sig384 : ByteArray := fromHex ("3065023051225f3da8452db5910442f2b5bffbf843b80008" ++
  "db0ec712a2b6a93130fec2c2e21dd0d2590ff2514f292fe73d60aae7023100c407c2b9836f4d7df59926988e" ++
  "85f58aedef9ab23f0be8828ff2df6af8b4bde873117f0b52057979ece25cb70b2a87d5")

/-- The failure of a verification, `none` on success; test helper. -/
private def outcome : Except Failure Unit → Option Failure
  | .ok () => none
  | .error f => some f

#guard outcome (verifyDer .p256 key256 .sha256 "abc".toUTF8 sig256) == none
#guard outcome (verifyDer .p384 key384 .sha256 "abc".toUTF8 sig384) == none
#guard outcome (verifyDer .p256 key256 .sha256 "abd".toUTF8 sig256) == some .invalid
#guard outcome (verifyDer .p256 key256 .sha384 "abc".toUTF8 sig256) == some .invalid
-- SHA-1 is available since 14.2 (the SHA-256 signature does not verify as SHA-1); SHA-224 is not.
#guard outcome (verifyDer .p256 key256 .sha1 "abc".toUTF8 sig256) == some .invalid
#guard outcome (verifyDer .p256 key256 .sha224 "abc".toUTF8 sig256) == some .unsupportedHash
#guard outcome (verifyDer .p384 key256 .sha256 "abc".toUTF8 sig256) == some .badPoint
#guard outcome (verifyDer .p256 key256 .sha256 "abc".toUTF8 (sig256.push 0)) ==
  some .badSignatureEncoding
-- `(r, n − s)` is also valid (ECDSA malleability); `(r, s ± n)` is out of range.
#guard match decodeDer sig256, decodePoint p256 key256 with
  | some (r, s), .ok q =>
    outcome (verify .p256 q .sha256 "abc".toUTF8 r (p256.n - s)) == none &&
    outcome (verify .p256 q .sha256 "abc".toUTF8 r (s + p256.n)) == some .signatureOutOfRange &&
    outcome (verify .p256 q .sha256 "abc".toUTF8 0 s) == some .signatureOutOfRange &&
    outcome (verify .p256 q .sha256 "abc".toUTF8 r 0) == some .signatureOutOfRange &&
    outcome (verify .p256 q .sha256 "abc".toUTF8 (r + p256.n) s) == some .signatureOutOfRange
  | _, _ => false
-- The compressed form of `key256` decodes to the same point; a flipped parity does not.
#guard match decodePoint p256 key256 with
  | .ok q =>
    let x := key256.extract 1 33
    let tag : UInt8 := if q.y % 2 = 0 then 2 else 3
    (decodePoint p256 (ByteArray.mk #[tag] ++ x) |>.toOption) == some q &&
    (decodePoint p256 (ByteArray.mk #[5 - tag] ++ x) |>.toOption) == some ⟨q.x, p256.p - q.y⟩
  | .error _ => false
-- Key failures: off-curve, infinity, hybrid, truncated, coordinate ≥ p.
#guard outcome (verifyDer .p256 (key256.extract 0 64 |>.push 0x0c) .sha256 "abc".toUTF8 sig256)
  == some .notOnCurve
#guard outcome (verifyDer .p256 ⟨#[0]⟩ .sha256 "abc".toUTF8 sig256) == some .pointAtInfinity
#guard outcome (verifyDer .p256 (ByteArray.mk #[6] ++ key256.extract 1 65) .sha256
  "abc".toUTF8 sig256) == some .badPoint
#guard outcome (verifyDer .p256 (key256.extract 0 64) .sha256 "abc".toUTF8 sig256) ==
  some .badPoint
#guard outcome (checkPoint p256 ⟨p256.gx + p256.p, p256.gy⟩) == some .badPoint
-- Strict DER: BER long form, a leading zero, a negative integer, trailing bytes.
#guard decodeDer (fromHex "3006020101020102") == some (1, 2)
#guard decodeDer (fromHex "308106020101020102") == none
#guard decodeDer (fromHex "300702020001020102") == none
#guard decodeDer (fromHex "3006020181020102") == none
#guard decodeDer (fromHex "30070202008102010200") == none
#guard decodeDer (fromHex "300702020081020102") == some (0x81, 2)
#guard decodeDer (fromHex "3008020101020102") == none
#guard decodeDer (fromHex "30080201010201020500") == none
#guard decodeDer (fromHex "3006020101020100") == some (1, 0)
#guard decodeDer (fromHex "30050201010200") == none

end SafePdf.Core.Crypt.Ecdsa
