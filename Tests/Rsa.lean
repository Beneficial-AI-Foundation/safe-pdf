import SafePdf.Core.Crypt.Rsa

/-!
# RSA signature verification vectors (task 14.3; Plan.md §6 Phase 14, RFC 8017)

Runs `Core.Crypt.Rsa` against three vector files under `Tests/fixtures-rsa/`:

* `SigVer15.rsp` — NIST CAVP FIPS 186-3 SigVer, RSASSA-PKCS1-v1_5, moduli 1024–4096 bits,
  SHA-1 (task 14.2; legacy), SHA-224 (through the digest-level API: the file carries
  `Digest = SHA-224(Msg)`), SHA-256, SHA-384, SHA-512. Each entry passes (`P`) or fails (`F`: message changed, public exponent
  changed, signature changed, EM format wrong — hash moved left, `00` after the padding
  removed); the verifier must agree on every entry.
* `SigVerPSS.rsp` — the same for RSASSA-PSS (salt length from `SaltVal`, MGF1 with the
  message hash), SHA-1 and SHA-256/384/512.
* `generated.txt` — OpenSSL-generated cases (`generate.py`), each with the expected
  `Rsa.Failure`: valid v1.5 and PSS signatures (2048 and 4096 bits, SHA-256/384/512, salt
  lengths 0/32/48/64, MGF1 hash ≠ message hash); wrong hash, changed message, modified
  signature, signature ≥ modulus, short and long signature; really-signed wrong encodings
  (DigestInfo without NULL, wrong OID, garbage after the digest as in Bleichenbacher 2006, a
  bad padding byte, block type 2, PSS trailer `0xbb`); PSS with a wrong salt length, wrong
  hash, wrong MGF1 hash, a salt too long for the modulus.

Plus key checks (`keyTooLarge`, `badKey`, `exponentTooLarge`) and timings: one 4096-bit
verification with the usual `e = 65537`, the worst case at 4096 bits, and the worst case the
key bounds allow — a 16384-bit modulus with a 64-bit exponent (task 14.17: a full-size
exponent, 0.74 s per check before, is now refused as `exponentTooLarge` without computing).

The vector files include SHA-1 (restored by task 14.2; `filter.py` no longer drops it, 90
entries per file).
-/

namespace SafePdf.Tests.Rsa

open SafePdf.Core.Crypt.Rsa

/-- The fixtures' directory. -/
def dir : System.FilePath := "Tests" / "fixtures-rsa"

/-- The value of one hex digit (0 for anything else). -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- A hex string as a number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c => acc * 16 + hexDigit c) 0

/-- A hex string (even length) as bytes. -/
def hexBytes (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    let hi := hexDigit (cs.getD (2 * i) '0')
    out := out.push (hi * 16 + hexDigit (cs.getD (2 * i + 1) '0')).toUInt8
  return out

/-- One vector: its fields, with the current modulus `n` added. -/
abbrev Record := List (String × String)

/-- A field of a record (empty if missing). -/
def Record.get (r : Record) (k : String) : String := (r.lookup k).getD ""

/-- Splits a `.rsp`-style file into records: `key = value` lines; `n = …` sets the modulus for
the following entries; each `Result = …` line ends a record. Comments and `[…]` lines are
skipped. -/
def records (text : String) : Array Record := Id.run do
  let mut out : Array Record := #[]
  let mut cur : Record := []
  let mut n := ""
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" || l.startsWith "[" then continue
    match l.splitOn " = " with
    | [k, v] =>
      if k == "n" then n := v
      else if k == "Result" then
        out := out.push ((("n", n) :: ("Result", v) :: cur))
        cur := []
      else cur := (k, v) :: cur
    | _ => continue
  return out

/-- The hash named in a vector file. -/
def hashOf : String → Option HashAlg
  | "SHA1" => some .sha1
  | "SHA224" => some .sha224
  | "SHA256" => some .sha256
  | "SHA384" => some .sha384
  | "SHA512" => some .sha512
  | _ => none

/-- The constructor name of a failure, as in `generated.txt`. -/
def failName : Failure → String
  | .keyTooLarge => "keyTooLarge"
  | .badKey => "badKey"
  | .exponentTooLarge => "exponentTooLarge"
  | .badSignatureLength => "badSignatureLength"
  | .signatureOutOfRange => "signatureOutOfRange"
  | .badDigestLength => "badDigestLength"
  | .unsupportedHash => "unsupportedHash"
  | .modulusTooShort => "modulusTooShort"
  | .invalid => "invalid"

/-- The outcome as text: `P`, or `F` and the failure's name. -/
def outcomeStr : Except Failure Unit → String
  | .ok () => "P"
  | .error f => s!"F {failName f}"

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL rsa: {what}"
  return 1

/-- The key of a record. -/
def keyOf (r : Record) : PublicKey := ⟨hexNat (r.get "n"), hexNat (r.get "e")⟩

/-- Runs a CAVP PKCS#1 v1.5 record. -/
def runCavp15 (r : Record) : Except Failure Unit :=
  match hashOf (r.get "SHAAlg") with
  | some .sha224 => verifyPkcs1v15Digest (keyOf r) .sha224 (hexBytes (r.get "Digest"))
      (hexBytes (r.get "S"))
  | some a => verifyPkcs1v15 (keyOf r) a (hexBytes (r.get "Msg")) (hexBytes (r.get "S"))
  | none => .error .unsupportedHash

/-- Runs a CAVP PSS record: salt length from `SaltVal`, MGF1 with the message hash. -/
def runCavpPss (r : Record) : Except Failure Unit :=
  match hashOf (r.get "SHAAlg") with
  | some a => verifyPss (keyOf r) a a ((r.get "SaltVal").length / 2) (hexBytes (r.get "Msg"))
      (hexBytes (r.get "S"))
  | none => .error .unsupportedHash

/-- Runs a generated record. -/
def runGenerated (r : Record) : Except Failure Unit :=
  match r.get "scheme", hashOf (r.get "hash"), hashOf (r.get "mgf") with
  | "pkcs1", some a, _ =>
    verifyPkcs1v15 (keyOf r) a (hexBytes (r.get "Msg")) (hexBytes (r.get "S"))
  | "pss", some a, some g =>
    verifyPss (keyOf r) a g ((r.get "sLen").toNat?.getD 0) (hexBytes (r.get "Msg"))
      (hexBytes (r.get "S"))
  | _, _, _ => .error .unsupportedHash

/-- Runs a CAVP file: every record must agree on pass/fail; returns the failures, the record
count and the passes. -/
def runCavp (file : String) (f : Record → Except Failure Unit) : IO (Nat × Nat × Nat) := do
  let rs := records (← IO.FS.readFile (dir / file))
  let mut fails := 0
  let mut passes := 0
  for r in rs do
    let got := f r
    let want := (r.get "Result").startsWith "P"
    let ok := match got with | .ok () => true | .error _ => false
    if ok then passes := passes + 1
    if ok != want then
      fails := fails + (← check s!"{file}: {r.get "SHAAlg"} n={(r.get "n").length * 4} bits \
        Msg={(r.get "Msg").take 16}…: expected {r.get "Result"}, got {outcomeStr got}" false)
  return (fails, rs.size, passes)

/-- Median of the wall times (ms) of `reps` runs of `act`. -/
def timeMs (reps : Nat) (act : Unit → IO Bool) : IO (Float × Bool) := do
  let mut ts : Array Nat := #[]
  let mut allOk := true
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let ok ← act ()
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
    allOk := allOk && ok
  let s := ts.qsort (· < ·)
  return ((s.getD (s.size / 2) 0).toFloat / 1.0e6, allOk)

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  -- NIST CAVP.
  let (f1, n1, p1) ← runCavp "SigVer15.rsp" runCavp15
  f := f + f1
  f := f + (← check s!"SigVer15.rsp: 450 records (got {n1})" (n1 == 450))
  let (f2, n2, p2) ← runCavp "SigVerPSS.rsp" runCavpPss
  f := f + f2
  f := f + (← check s!"SigVerPSS.rsp: 360 records (got {n2})" (n2 == 360))
  IO.println s!"  rsa: CAVP SigVer15 {n1} vectors ({p1} pass), SigVerPSS {n2} vectors ({p2} pass)"
  -- OpenSSL-generated, with the expected failure.
  let gs := records (← IO.FS.readFile (dir / "generated.txt"))
  f := f + (← check s!"generated.txt: 36 records (got {gs.size})" (gs.size == 36))
  for r in gs do
    let got := outcomeStr (runGenerated r)
    f := f + (← check s!"generated {r.get "name"}: expected {r.get "Result"}, got {got}"
      (got == r.get "Result"))
  -- Key checks.
  let some r4 := gs.find? (·.get "name" == "v15-4096-sha512-ok")
    | return f + (← check "generated: v15-4096-sha512-ok present" false)
  let k4 := keyOf r4
  let msg := hexBytes (r4.get "Msg")
  let sig := hexBytes (r4.get "S")
  f := f + (← check "4096-bit key: 4096 bits" (k4.n.log2 + 1 == 4096))
  let big : PublicKey := ⟨2 ^ maxModulusBits + 1, 3⟩
  f := f + (← check "16385-bit modulus: keyTooLarge"
    (outcomeStr (verifyPkcs1v15 big .sha256 msg ⟨Array.replicate 2049 1⟩) == "F keyTooLarge"))
  for (what, k) in [("e = 1", (⟨k4.n, 1⟩ : PublicKey)), ("even e", ⟨k4.n, 65536⟩),
      ("e = n", ⟨k4.n, k4.n⟩), ("e > n", ⟨k4.n, k4.n + 2⟩),
      ("even n", ⟨k4.n + 1, 65537⟩)] do
    f := f + (← check s!"4096-bit key with {what}: badKey"
      (outcomeStr (verifyPkcs1v15 k .sha512 msg sig) == "F badKey"))
  -- Timings.
  let (t1, ok1) ← timeMs 21 fun _ => pure ((verifyPkcs1v15 k4 .sha512 msg sig) matches .ok ())
  f := f + (← check "timing run: 4096-bit verification passes" ok1)
  let eMax := 2 ^ maxExponentBits - 1
  let (t2, ok2) ← timeMs 5 fun _ =>
    pure ((verifyPkcs1v15 ⟨k4.n, eMax⟩ .sha512 msg sig) matches .error .invalid)
  f := f + (← check "timing run: 4096-bit, 64-bit exponent rejected" ok2)
  let nMax := 2 ^ maxModulusBits - 1
  let (t3, ok3) ← timeMs 5 fun _ =>
    pure ((verifyPkcs1v15 ⟨nMax, eMax⟩ .sha512 msg ⟨Array.replicate 2048 1⟩) matches
      .error .invalid)
  f := f + (← check "timing run: 16384-bit worst case rejected" ok3)
  -- task 14.17: full-size exponents are refused before any exponentiation
  f := f + (← check "4096-bit full-size exponent: exponentTooLarge"
    (outcomeStr (verifyPkcs1v15 ⟨k4.n, k4.n - 2⟩ .sha512 msg sig) == "F exponentTooLarge"))
  let (t4, ok4) ← timeMs 5 fun _ =>
    pure ((verifyPkcs1v15 ⟨nMax, nMax - 2⟩ .sha512 msg ⟨Array.replicate 2048 1⟩) matches
      .error .exponentTooLarge)
  f := f + (← check "16384-bit full-size exponent: exponentTooLarge" ok4)
  f := f + (← check "65-bit exponent: exponentTooLarge"
    (outcomeStr (verifyPkcs1v15 ⟨k4.n, 2 ^ maxExponentBits + 1⟩ .sha512 msg sig) ==
      "F exponentTooLarge"))
  IO.println s!"  rsa: 4096-bit verification (e = 65537) {t1} ms; 4096-bit, 64-bit e {t2} ms; \
    16384-bit worst case (64-bit e) {t3} ms; full-size e refused in {t4} ms (median)"
  f := f + (← check s!"16384-bit worst case under 100 ms ({t3} ms)" (t3 < 100.0))
  return f

end SafePdf.Tests.Rsa
