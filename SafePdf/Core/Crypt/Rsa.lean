import SafePdf.Core.Crypt.Sha1
import SafePdf.Core.Crypt.Sha2

/-!
# RSA signature verification (Plan.md §6 Phase 14, task 14.3; RFC 8017)

The RSA verification primitives that CMS signatures in PDF need (14.6): RSASSA-PKCS1-v1_5
(RFC 8017 §8.2.2) and RSASSA-PSS (§8.1.2) with MGF1 (§B.2.1), over SHA-1 (`Core.Crypt.Sha1`,
legacy) and the SHA-2 functions of `Core.Crypt.Sha2`.

* **Modular exponentiation** `powMod`: right-to-left binary exponentiation over `Nat`, by
  recursion on a fuel argument equal to the number of bits of the exponent (`Nat.log2 e + 1`),
  so it is structurally total. One call per signature: the GMP-backed `Nat` makes the cost of
  a 4096-bit verification small (measured in `Tests/Rsa.lean`). Proved:
  `powMod_eq : powMod b e m = b ^ e % m`.
* **Key bound**: every verification first checks the public key (`checkKey`): the modulus has
  at most `maxModulusBits` = 16384 bits, it is odd, and the exponent is odd with
  `3 ≤ e < n` (RFC 8017 §3.1) and has at most `maxExponentBits` = 64 bits (task 14.17, a
  deliberate restriction: RFC 8017 allows any `e < n`). So `powMod` runs at most 64
  squarings of numbers below `n²` (a few milliseconds at 16384 bits, against 0.74 s for a
  full-size exponent); a larger key is `Failure.keyTooLarge` or `exponentTooLarge`, never a
  slow computation.
* **PKCS#1 v1.5 by re-encoding**: the verifier recomputes the expected encoded message
  `EM' = 0x00 ‖ 0x01 ‖ 0xFF… ‖ 0x00 ‖ DigestInfo` from the expected digest (the DigestInfo
  prefixes of RFC 8017 §9.2 Note 1 are constants, `HashAlg.digestInfoPrefix`) and compares
  the whole byte string with `EM = I2OSP(RSAVP1(s), k)`. The signature's padding and
  DigestInfo are **never parsed**: Bleichenbacher's 2006 forgery against `e = 3` exploited
  lenient parsing (garbage accepted after the digest), and a whole-string comparison has no
  such room. Only the DigestInfo with explicit NULL parameters is accepted (the form of
  RFC 8017 §9.2 Note 1).
* **PSS**: EMSA-PSS-VERIFY (§9.1.2) step by step, with the salt length given by the caller
  (from the RSASSA-PSS-params of the signature algorithm) and the trailer byte fixed to
  `0xbc` (trailerField 1; any other trailerField is the caller's to refuse). The message hash
  and the MGF1 hash are separate `HashFn` arguments.
* **SHA-1** (legacy signatures only, task 14.2): `HashAlg.fn? .sha1` is `Sha1.sha1`, so
  SHA-1 PKCS#1 v1.5 and PSS verify like the SHA-2 cases. That the signature verifies says
  nothing about SHA-1's strength: the verdict layer reports it as weak (`Crypt.DigestAlg`).
  The digest-level entry points (`verifyPkcs1v15Digest`, `verifyPssWith`) still take a digest
  or a `HashFn`. SHA-224 has its v1.5 prefix but no hash function.

All inputs of a verification (key, message, signature) are public: there is **no
constant-time requirement**, and the code makes no attempt at one. The verifier does not
judge key strength (e.g. a minimum of 2048 bits): that is policy for the verdict layer.
Every byte access is bounds-checked with a default; no `partial`, no `!` indexing.
-/

namespace SafePdf.Core.Crypt.Rsa

/-! ## Modular exponentiation -/

/-- One step per exponent bit, least significant first: while `e ≠ 0`, multiply the
accumulator by `b` when the low bit of `e` is set, square `b`, halve `e`. `fuel` bounds the
number of steps; `powMod` gives it the bit length of `e`, which is enough (`powModGo_eq`). -/
def powModGo : (fuel b e m acc : Nat) → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModGo fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `b ^ e % m` by binary exponentiation (`powMod_eq`), in `Nat.log2 e + 1` steps. -/
def powMod (b e m : Nat) : Nat := powModGo (e.log2 + 1) (b % m) e m (1 % m)

/-- `x % m` is a fixed point of `% m`. -/
private theorem mod_mod_self (x m : Nat) : x % m % m = x % m := Nat.mod_mod x m

/-- The loop invariant of `powModGo`: with enough fuel (`e < 2 ^ fuel`) and a reduced
accumulator, the loop returns `acc * b ^ e % m`. -/
theorem powModGo_eq (m : Nat) : ∀ (fuel b e acc : Nat), e < 2 ^ fuel → acc % m = acc →
    powModGo fuel b e m acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he hacc
    have : e = 0 := by simp at he; omega
    subst this
    simp [powModGo, hacc]
  | succ f ih =>
    intro b e acc he hacc
    by_cases h0 : e = 0
    · subst h0
      simp [powModGo, hacc]
    · have he2 : e / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at he
        omega
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        omega
      simp only [powModGo, h0, ↓reduceIte]
      by_cases h1 : e % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ih _ _ _ he2 (mod_mod_self _ _), hsplit, h1, Nat.pow_one, Nat.mod_mul_mod,
          ← Nat.mul_mod_mod, ← Nat.pow_mod, Nat.mul_mod_mod, Nat.mul_comm ((b * b) ^ (e / 2)) b,
          Nat.mul_assoc]
      · have h2 : e % 2 = 0 := by omega
        simp only [h1, ↓reduceIte]
        rw [ih _ _ _ he2 hacc, hsplit, h2, Nat.pow_zero, Nat.mul_one, ← Nat.mul_mod_mod,
          ← Nat.pow_mod, Nat.mul_mod_mod]

/-- **Correctness of `powMod`**: it computes `b ^ e % m`. -/
theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModGo_eq m _ _ _ _ Nat.lt_log2_self (mod_mod_self _ _)]
  rw [Nat.mod_mul_mod, Nat.one_mul, ← Nat.pow_mod]

/-- The result of `powMod` is reduced modulo a positive modulus. -/
theorem powMod_lt (b e m : Nat) (hm : 0 < m) : powMod b e m < m := by
  rw [powMod_eq]
  exact Nat.mod_lt _ hm

/-! ## Data conversion (RFC 8017 §4) -/

/-- I2OSP (§4.1): `x` as exactly `len` big-endian bytes, or `none` when `x ≥ 256 ^ len`
("integer too large"). -/
def i2osp (x len : Nat) : Option ByteArray :=
  if x < 2 ^ (8 * len) then
    some <| Id.run do
      let mut out := ByteArray.emptyWithCapacity len
      for i in [0:len] do
        out := out.push (x >>> (8 * (len - 1 - i))).toUInt8
      return out
  else none

/-- OS2IP (§4.2): the bytes of `b` read as a big-endian number. -/
def os2ip (b : ByteArray) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- The byte length `k` of a modulus `n > 0`: the least `k` with `n < 256 ^ k`. -/
def byteLen (n : Nat) : Nat := (n.log2 + 8) / 8

/-- Whole-string byte equality. -/
def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-! ## Keys, hashes, failures -/

/-- The largest modulus accepted, in bits (16384: four times the largest common key size).
A module constant rather than a `Limits` field: all inputs of a verification are public and
the bound only caps the work of one `powMod`. -/
def maxModulusBits : Nat := 16384

/-- The largest public exponent accepted, in bits: `e < 2 ^ 64` (task 14.17). **A deliberate
restriction**: RFC 8017 §3.1 allows any odd `3 ≤ e < n`, but real keys use 3, 17 or 65537
(Windows CryptoAPI stores `e` in 32 bits; the CA/Browser Forum's Baseline Requirements ask
for `2¹⁶ < e < 2²⁵⁶`), and a full-size exponent makes one verification cost 16384 modular
squarings — a hostile certificate bag could chain hundreds of them. A larger exponent is
`Failure.exponentTooLarge`, which callers report as unsupported, never as invalid or valid. -/
def maxExponentBits : Nat := 64

/-- An RSA public key `(n, e)` (RFC 8017 §3.1). -/
structure PublicKey where
  /-- The modulus. -/
  n : Nat
  /-- The public exponent. -/
  e : Nat
  deriving Repr, DecidableEq

/-- Why a verification failed. `invalid` is the ordinary "signature does not match"; the
others say that the inputs were unusable before any comparison. -/
inductive Failure where
  /-- The modulus has more than `maxModulusBits` bits. -/
  | keyTooLarge
  /-- Not an RSA public key: even modulus, or exponent outside `3 ≤ e < n` or even. -/
  | badKey
  /-- The public exponent has more than `maxExponentBits` bits (a limit of this
  implementation, task 14.17; RFC 8017 allows it). -/
  | exponentTooLarge
  /-- The signature is not exactly `k` bytes long, `k` the modulus length (§8.1.2, §8.2.2
  step 1). -/
  | badSignatureLength
  /-- The signature representative is not below the modulus (RSAVP1, §5.2.2 step 1). -/
  | signatureOutOfRange
  /-- The supplied digest does not have the hash function's length. -/
  | badDigestLength
  /-- No implementation of the requested hash function (SHA-224 here; see the module doc). -/
  | unsupportedHash
  /-- The modulus is too short for the encoding ("intended encoded message length too
  short", §9.2 step 3; PSS: `emLen < hLen + sLen + 2`, §9.1.2 step 3). -/
  | modulusTooShort
  /-- The encoded message does not match: the signature is not valid for this message, key
  and parameters. -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

/-- The hash functions of RSA signatures in PDF (CMS) signatures. -/
inductive HashAlg where
  | sha1
  | sha224
  | sha256
  | sha384
  | sha512
  deriving Repr, DecidableEq, Inhabited

/-- A hash function with its output length in bytes. -/
structure HashFn where
  /-- The hash function. -/
  hash : ByteArray → ByteArray
  /-- Its output length in bytes. -/
  len : Nat

/-- The digest length in bytes of each hash function. -/
def HashAlg.digestLen : HashAlg → Nat
  | .sha1 => 20
  | .sha224 => 28
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

/-- The DER encoding of `DigestInfo` up to the digest bytes (RFC 8017 §9.2 Note 1): the
`SEQUENCE { AlgorithmIdentifier { oid, NULL }, OCTET STRING (hLen) }` header. -/
def HashAlg.digestInfoPrefix : HashAlg → ByteArray
  | .sha1 => ⟨#[0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b, 0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00,
      0x04, 0x14]⟩
  | .sha224 => ⟨#[0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x04, 0x05, 0x00, 0x04, 0x1c]⟩
  | .sha256 => ⟨#[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x01, 0x05, 0x00, 0x04, 0x20]⟩
  | .sha384 => ⟨#[0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x02, 0x05, 0x00, 0x04, 0x30]⟩
  | .sha512 => ⟨#[0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x03, 0x05, 0x00, 0x04, 0x40]⟩

/-- The implementation of each hash function, where this module has one: SHA-256/384/512
from `Core.Crypt.Sha2`, SHA-1 (legacy) from `Core.Crypt.Sha1`; `none` for SHA-224. -/
def HashAlg.fn? : HashAlg → Option HashFn
  | .sha256 => some ⟨Sha2.sha256, 32⟩
  | .sha384 => some ⟨Sha2.sha384, 48⟩
  | .sha512 => some ⟨Sha2.sha512, 64⟩
  | .sha1 => some ⟨Sha1.sha1, 20⟩
  | .sha224 => none

/-- Checks a public key (RFC 8017 §3.1, plus the size bounds): at most `maxModulusBits` bits,
an odd modulus, an odd exponent with `3 ≤ e < n` and at most `maxExponentBits` bits. -/
def checkKey (key : PublicKey) : Except Failure Unit :=
  if maxModulusBits < key.n.log2 + 1 then .error .keyTooLarge
  else if key.n % 2 = 0 ∨ key.e % 2 = 0 ∨ key.e < 3 ∨ key.n ≤ key.e then .error .badKey
  else if maxExponentBits < key.e.log2 + 1 then .error .exponentTooLarge
  else .ok ()

/-- A key that passes `checkKey` has an exponent below `2 ^ maxExponentBits`, so `powMod`
runs at most `maxExponentBits` steps. -/
theorem checkKey_exponent {key : PublicKey} (h : checkKey key = .ok ()) :
    key.e < 2 ^ maxExponentBits := by
  unfold checkKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · next hb =>
        have hl : key.e.log2 + 1 ≤ maxExponentBits := by omega
        exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hl)

/-- RSAVP1 (§5.2.2) behind the shared checks of §8.1.2 / §8.2.2 step 1–2: the key is valid,
the signature is exactly `k` bytes, its representative `s` is below `n`; returns
`s ^ e mod n`. -/
def recover (key : PublicKey) (sig : ByteArray) : Except Failure Nat := do
  checkKey key
  if sig.size ≠ byteLen key.n then throw .badSignatureLength
  let s := os2ip sig
  if key.n ≤ s then throw .signatureOutOfRange
  return powMod s key.e key.n

/-! ## RSASSA-PKCS1-v1_5 (§8.2, §9.2) -/

/-- EMSA-PKCS1-v1_5-ENCODE (§9.2) from the digest: `0x00 ‖ 0x01 ‖ PS ‖ 0x00 ‖ T`, `T` the
DigestInfo, `PS` at least eight `0xFF` bytes, `emLen` bytes in all; `none` when
`emLen < tLen + 11`. -/
def emsaPkcs1v15Encode (alg : HashAlg) (digest : ByteArray) (emLen : Nat) : Option ByteArray :=
  let t := alg.digestInfoPrefix ++ digest
  if emLen < t.size + 11 then none
  else some <| Id.run do
    let mut out := ByteArray.emptyWithCapacity emLen
    out := (out.push 0x00).push 0x01
    for _ in [0:emLen - t.size - 3] do
      out := out.push 0xff
    out := out.push 0x00
    return out ++ t

/-- RSASSA-PKCS1-v1_5-VERIFY (§8.2.2) given the message digest `H = Hash(M)`: recovers
`EM = I2OSP(s ^ e mod n, k)` and compares it as a whole with the re-encoding of `digest`
(no parsing of the signature's padding). -/
def verifyPkcs1v15Digest (key : PublicKey) (alg : HashAlg) (digest sig : ByteArray) :
    Except Failure Unit := do
  let m ← recover key sig
  if digest.size ≠ alg.digestLen then throw .badDigestLength
  let k := byteLen key.n
  let some em' := emsaPkcs1v15Encode alg digest k | throw .modulusTooShort
  let some em := i2osp m k | throw .invalid
  if bytesEq em em' then return () else throw .invalid

/-- RSASSA-PKCS1-v1_5-VERIFY (§8.2.2) of message `msg`; `unsupportedHash` for SHA-224
(use `verifyPkcs1v15Digest` with a digest computed elsewhere). -/
def verifyPkcs1v15 (key : PublicKey) (alg : HashAlg) (msg sig : ByteArray) :
    Except Failure Unit :=
  match alg.fn? with
  | none => .error .unsupportedHash
  | some h => verifyPkcs1v15Digest key alg (h.hash msg) sig

/-! ## RSASSA-PSS (§8.1, §9.1) -/

/-- The four-byte big-endian counter of MGF1. -/
def be32 (c : Nat) : ByteArray :=
  ⟨#[(c >>> 24).toUInt8, (c >>> 16).toUInt8, (c >>> 8).toUInt8, c.toUInt8]⟩

/-- MGF1 (§B.2.1): the first `maskLen` bytes of
`Hash(seed ‖ C(0)) ‖ Hash(seed ‖ C(1)) ‖ …`.
(The `maskLen ≤ 2³² hLen` bound holds since `maskLen < k ≤ 2048`.) -/
def mgf1 (h : HashFn) (seed : ByteArray) (maskLen : Nat) : ByteArray := Id.run do
  let count := if h.len = 0 then 0 else (maskLen + h.len - 1) / h.len
  let mut t := ByteArray.emptyWithCapacity (count * h.len)
  for c in [0:count] do
    t := t ++ h.hash (seed ++ be32 c)
  return t.extract 0 maskLen

/-- Bytewise XOR of `a` with `b` over the length of `a` (missing bytes of `b` read as 0). -/
def xorBytes (a b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity a.size
  for i in [0:a.size] do
    out := out.push ((a[i]?.getD 0) ^^^ (b[i]?.getD 0))
  return out

/-- EMSA-PSS-VERIFY (§9.1.2) steps 3–14 on the encoded message `em` (`emLen = em.size`
bytes, `emBits` bits): the message hash `mHash` (hash `h`), MGF1 over `mgf`, salt length
`sLen`. -/
def emsaPssVerify (h mgf : HashFn) (sLen : Nat) (mHash em : ByteArray) (emBits : Nat) : Bool :=
  let emLen := em.size
  -- Step 3.
  if emLen < h.len + sLen + 2 then false
  -- Step 4: the trailer byte.
  else if em[emLen - 1]?.getD 0 != 0xbc then false
  else
    -- Step 5.
    let dbLen := emLen - h.len - 1
    let maskedDB := em.extract 0 dbLen
    let hh := em.extract dbLen (emLen - 1)
    -- Step 6: the leftmost `8 emLen - emBits` bits of maskedDB must be zero.
    let zeroBits := 8 * emLen - emBits
    if (maskedDB[0]?.getD 0).toNat >>> (8 - zeroBits) != 0 then false
    else
      -- Steps 7–9.
      let db0 := xorBytes maskedDB (mgf1 mgf hh dbLen)
      let db : ByteArray := ⟨db0.data.modify 0 fun b => b &&& (255 >>> zeroBits).toUInt8⟩
      -- Step 10: `emLen - hLen - sLen - 2` zero bytes, then 0x01.
      let psLen := emLen - h.len - sLen - 2
      let psOk := (List.range psLen).all fun i => db[i]?.getD 1 == 0
      if !psOk || db[psLen]?.getD 0 != 0x01 then false
      else
        -- Steps 11–14.
        let salt := db.extract (dbLen - sLen) dbLen
        let m' := ByteArray.mk (Array.replicate 8 0) ++ mHash ++ salt
        bytesEq hh (h.hash m')

/-- RSASSA-PSS-VERIFY (§8.1.2) given `mHash = Hash(M)`: message hash `h`, MGF1 hash `mgf`,
salt length `sLen`, trailer `0xbc`. The encoded message is `I2OSP(s ^ e mod n, emLen)` with
`emBits = modBits - 1`; a representative too large for `emLen` bytes is `invalid`. -/
def verifyPssWith (key : PublicKey) (h mgf : HashFn) (sLen : Nat) (mHash sig : ByteArray) :
    Except Failure Unit := do
  let m ← recover key sig
  if h.len = 0 ∨ mgf.len = 0 then throw .unsupportedHash
  if mHash.size ≠ h.len then throw .badDigestLength
  let emBits := key.n.log2
  let emLen := (emBits + 7) / 8
  if emLen < h.len + sLen + 2 then throw .modulusTooShort
  let some em := i2osp m emLen | throw .invalid
  if emsaPssVerify h mgf sLen mHash em emBits then return () else throw .invalid

/-- RSASSA-PSS-VERIFY (§8.1.2) of message `msg` with hash `alg`, MGF1 over `mgfAlg` and salt
length `sLen`; `unsupportedHash` when either has no implementation here (use
`verifyPssWith`). -/
def verifyPss (key : PublicKey) (alg mgfAlg : HashAlg) (sLen : Nat) (msg sig : ByteArray) :
    Except Failure Unit :=
  match alg.fn?, mgfAlg.fn? with
  | some h, some g => verifyPssWith key h g sLen (h.hash msg) sig
  | _, _ => .error .unsupportedHash

/-! ## Test vectors

The suite `Tests/Rsa.lean` runs the NIST CAVP SigVer vectors and OpenSSL-generated positive
and negative cases; here a few cheap checks run at build time. -/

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

-- powMod against `^` / `%`.
#guard powMod 4 13 497 == 445
#guard powMod 2 0 1 == 0 && powMod 0 0 7 == 1 && powMod 5 1 7 == 5
#guard (List.range 40).all fun e => powMod 3 e 1000003 == 3 ^ e % 1000003
-- Fermat: `a ^ (p - 1) ≡ 1 (mod p)` for the prime `p = 2²⁵⁵ - 19`.
#guard powMod 3 (2 ^ 255 - 20) (2 ^ 255 - 19) == 1
#guard powMod 2 (2 ^ 255 - 20) (2 ^ 255 - 19) == 1
-- I2OSP / OS2IP.
#guard (i2osp 0x0102 2).map (·.data) == some #[1, 2]
#guard (i2osp 0x0102 4).map (·.data) == some #[0, 0, 1, 2]
#guard (i2osp 0x010203 2).isNone && (i2osp 256 1).isNone && (i2osp 255 1).isSome
#guard (i2osp 0 0).map (·.size) == some 0
#guard os2ip ⟨#[0, 1, 2]⟩ == 0x0102 && os2ip .empty == 0
#guard byteLen 255 == 1 && byteLen 256 == 2 && byteLen (2 ^ 2048 - 1) == 256
-- The DigestInfo prefixes: the hex strings of RFC 8017 §9.2 Note 1, and the length bytes.
#guard bytesEq HashAlg.sha1.digestInfoPrefix
  (fromHex "30 21 30 09 06 05 2b 0e 03 02 1a 05 00 04 14")
#guard bytesEq HashAlg.sha224.digestInfoPrefix
  (fromHex "30 2d 30 0d 06 09 60 86 48 01 65 03 04 02 04 05 00 04 1c")
#guard bytesEq HashAlg.sha256.digestInfoPrefix
  (fromHex "30 31 30 0d 06 09 60 86 48 01 65 03 04 02 01 05 00 04 20")
#guard bytesEq HashAlg.sha384.digestInfoPrefix
  (fromHex "30 41 30 0d 06 09 60 86 48 01 65 03 04 02 02 05 00 04 30")
#guard bytesEq HashAlg.sha512.digestInfoPrefix
  (fromHex "30 51 30 0d 06 09 60 86 48 01 65 03 04 02 03 05 00 04 40")
#guard [HashAlg.sha1, .sha224, .sha256, .sha384, .sha512].all fun a =>
  -- outer SEQUENCE length = rest of prefix + digest; last byte = digest length
  (a.digestInfoPrefix[1]?.getD 0).toNat == a.digestInfoPrefix.size - 2 + a.digestLen &&
  (a.digestInfoPrefix[a.digestInfoPrefix.size - 1]?.getD 0).toNat == a.digestLen
#guard [HashAlg.sha256, .sha384, .sha512].all fun a =>
  (a.fn?.map fun h => (h.hash .empty).size == h.len && h.len == a.digestLen) == some true

/-- A 512-bit OpenSSL key (`openssl genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:512`). -/
private def key512 : PublicKey :=
  ⟨os2ip (fromHex ("BB6B7F8157858963D727FF59F70666ACCC01476DD7D325EA8EBC953C93054A3E" ++
    "7F0671D7E115EBA2F5F1A41AC7EA9A1B7D7564A53B63A8084933ADAADADA1381")), 65537⟩
/-- `openssl dgst -sha256 -sign` of "abc" (PKCS#1 v1.5) with `key512`. -/
private def sig15 : ByteArray := fromHex ("829b7f1291c0cd483332719cffc9b539397257ec8b58e6c4" ++
  "a8f358a86900b42c617c0b29e04fb9ef4c9cbb27ca9bc7ecd1cecee2c4d94e58189223494b43ac17")
/-- The same with `rsa_padding_mode:pss`, `rsa_pss_saltlen:20`, `rsa_mgf1_md:sha256`. -/
private def sigPss : ByteArray := fromHex ("1cba2199d55c9aa926f1c95e432e41437dbc257747ab7818" ++
  "bb7c7c00d71683f2cc336b5055007501654a4fcf04e2a17f394a4821dcfcb770be3e6a1e10c2a98c")
/-- The message "abc". -/
private def abc : ByteArray := "abc".toUTF8

/-- The failure of a verification, `none` on success; test helper. -/
private def outcome : Except Failure Unit → Option Failure
  | .ok () => none
  | .error f => some f

#guard outcome (verifyPkcs1v15 key512 .sha256 abc sig15) == none
#guard outcome (verifyPkcs1v15 key512 .sha256 "abd".toUTF8 sig15) == some .invalid
-- SHA-384's and SHA-512's DigestInfo (67, 83 bytes) do not fit a 64-byte modulus.
#guard outcome (verifyPkcs1v15 key512 .sha384 abc sig15) == some .modulusTooShort
#guard outcome (verifyPkcs1v15 key512 .sha512 abc sig15) == some .modulusTooShort
-- SHA-1 fits the modulus; this is a SHA-256 signature, so it does not match.
#guard outcome (verifyPkcs1v15 key512 .sha1 abc sig15) == some .invalid
#guard outcome (verifyPkcs1v15 key512 .sha224 abc sig15) == some .unsupportedHash
#guard outcome (verifyPkcs1v15 key512 .sha256 abc (sig15.extract 1 64)) ==
  some .badSignatureLength
#guard outcome (verifyPkcs1v15 key512 .sha256 abc ⟨Array.replicate 64 0xff⟩) ==
  some .signatureOutOfRange
#guard outcome (verifyPkcs1v15Digest key512 .sha256 (Sha2.sha256 abc) sig15) == none
#guard outcome (verifyPkcs1v15Digest key512 .sha256 (Sha2.sha384 abc) sig15) ==
  some .badDigestLength
#guard outcome (verifyPss key512 .sha256 .sha256 20 abc sigPss) == none
#guard outcome (verifyPss key512 .sha256 .sha256 19 abc sigPss) == some .invalid
#guard outcome (verifyPss key512 .sha256 .sha256 21 abc sigPss) == some .invalid
#guard outcome (verifyPss key512 .sha256 .sha256 20 "abd".toUTF8 sigPss) == some .invalid
#guard outcome (verifyPss key512 .sha256 .sha384 20 abc sigPss) == some .invalid
#guard outcome (verifyPss key512 .sha256 .sha256 40 abc sigPss) == some .modulusTooShort
-- A v1.5 signature is not a PSS signature and vice versa.
#guard outcome (verifyPss key512 .sha256 .sha256 20 abc sig15) == some .invalid
#guard outcome (verifyPkcs1v15 key512 .sha256 abc sigPss) == some .invalid
-- Key checks.
#guard outcome (checkKey ⟨2 ^ maxModulusBits + 1, 3⟩) == some .keyTooLarge
#guard outcome (checkKey ⟨2 ^ maxModulusBits - 1, 3⟩) == none
#guard [(⟨key512.n, 1⟩ : PublicKey), ⟨key512.n, 4⟩, ⟨key512.n + 1, 3⟩,
    ⟨key512.n, key512.n⟩].all
  fun k => outcome (checkKey k) == some .badKey
-- The exponent bound (task 14.17): `2 ^ 64 - 1` is the largest exponent accepted.
#guard outcome (checkKey ⟨key512.n, 2 ^ maxExponentBits - 1⟩) == none
#guard outcome (checkKey ⟨key512.n, 2 ^ maxExponentBits + 1⟩) == some .exponentTooLarge
#guard outcome (checkKey ⟨key512.n, key512.n - 2⟩) == some .exponentTooLarge
#guard outcome (verifyPkcs1v15 ⟨key512.n, key512.n - 2⟩ .sha256 abc sig15) ==
  some .exponentTooLarge

end SafePdf.Core.Crypt.Rsa
