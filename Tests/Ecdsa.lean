import SafePdf.Core.Crypt.Ecdsa

/-!
# ECDSA signature verification vectors (task 14.4; Plan.md §6 Phase 14, FIPS 186-4 §6.4)

Runs `Core.Crypt.Ecdsa` against three vector files under `Tests/fixtures-ecdsa/`:

* `SigVer.rsp` — NIST CAVP FIPS 186-3 ECDSA SigVer, P-256 and P-384 with SHA-256, SHA-384 and
  SHA-512 (15 vectors each, 90 in all; SHA-512 on P-256 exercises the hash truncation of
  §6.4). Each entry passes (`P`) or fails (`F`: message, R, S or Q changed); the verifier
  must agree on every entry. A changed Q may land off the curve: then the failure is
  `notOnCurve` rather than `invalid`, still a failure.
* `wycheproof.txt` — Wycheproof's ECDSA verification vectors (compacted by `filter.py`):
  DER signatures for P-256 × SHA-256/512 and P-384 × SHA-256/384/512, P1363 signatures for
  P-256 × SHA-256 and P-384 × SHA-384 (3098 vectors): BER and malformed encodings, r or s
  equal to 0, n, p or out of range, integer overflows, edge-case public keys, intermediate
  results at infinity in Shamir's trick, `x(R) ≥ n` cases, arithmetic-error edge cases.
  `valid` must pass and `invalid` must fail.
* `generated.txt` — OpenSSL-generated cases (`generate.py`), each with the expected
  `Ecdsa.Failure`: valid signatures over each curve and hash, a compressed key,
  `(r, n − s)`; changed message, wrong hash, another key, changed r or s, r/s out of range,
  `u₁G + u₂Q` at infinity, DER encoding errors, and public keys off the curve, with a
  coordinate `≥ p`, the infinity encoding, hybrid/truncated/empty encodings, a compressed x
  without a square root, the other curve's key.

Plus timings: one P-256 and one P-384 verification in compiled code (median of 21 runs).
-/

namespace SafePdf.Tests.Ecdsa

open SafePdf.Core.Crypt.Ecdsa
open SafePdf.Core.Crypt.Rsa (HashAlg)

/-- The fixtures' directory. -/
def dir : System.FilePath := "Tests" / "fixtures-ecdsa"

/-- The value of one hex digit (0 for anything else). -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- A hex string as a number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c => acc * 16 + hexDigit c) 0

/-- A hex string (even length; `-` for empty) as bytes. -/
def hexBytes (s : String) : ByteArray := Id.run do
  let cs := if s == "-" then #[] else s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    let hi := hexDigit (cs.getD (2 * i) '0')
    out := out.push (hi * 16 + hexDigit (cs.getD (2 * i + 1) '0')).toUInt8
  return out

/-- One vector: its fields, with the current section added as `section`. -/
abbrev Record := List (String × String)

/-- A field of a record (empty if missing). -/
def Record.get (r : Record) (k : String) : String := (r.lookup k).getD ""

/-- Splits a `.rsp`-style file into records: `key = value` lines; `[…]` lines set the section
for the following entries; each `Result = …` line ends a record. Comments are skipped. -/
def records (text : String) : Array Record := Id.run do
  let mut out : Array Record := #[]
  let mut cur : Record := []
  let mut sec := ""
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    if l.startsWith "[" then
      sec := l
      continue
    match l.splitOn " = " with
    | [k, v] =>
      if k == "Result" then
        out := out.push (("section", sec) :: ("Result", v) :: cur)
        cur := []
      else cur := (k, v) :: cur
    | _ => continue
  return out

/-- The curve named in a vector file. -/
def curveOf : String → Option CurveId
  | "P-256" => some .p256
  | "P-384" => some .p384
  | _ => none

/-- The hash named in a vector file (`SHA-256` or `SHA256`). -/
def hashOf (s : String) : Option HashAlg :=
  match s.replace "-" "" with
  | "SHA1" => some .sha1
  | "SHA224" => some .sha224
  | "SHA256" => some .sha256
  | "SHA384" => some .sha384
  | "SHA512" => some .sha512
  | _ => none

/-- The constructor name of a failure, as in `generated.txt`. -/
def failName : Failure → String
  | .badPoint => "badPoint"
  | .notOnCurve => "notOnCurve"
  | .pointAtInfinity => "pointAtInfinity"
  | .badSignatureEncoding => "badSignatureEncoding"
  | .signatureOutOfRange => "signatureOutOfRange"
  | .unsupportedHash => "unsupportedHash"
  | .invalid => "invalid"

/-- The outcome as text: `P`, or `F` and the failure's name. -/
def outcomeStr : Except Failure Unit → String
  | .ok () => "P"
  | .error f => s!"F {failName f}"

/-- Whether a verification passed. -/
def passed : Except Failure Unit → Bool
  | .ok () => true
  | .error _ => false

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL ecdsa: {what}"
  return 1

/-- Runs a CAVP record (section `[P-256,SHA-256]`, fields Msg, Qx, Qy, R, S). -/
def runCavp (r : Record) : Except Failure Unit :=
  match (r.get "section").drop 1 |>.takeWhile (· != ']') |>.toString.splitOn "," with
  | [c, h] =>
    match curveOf c, hashOf h with
    | some cid, some alg =>
      verify cid ⟨hexNat (r.get "Qx"), hexNat (r.get "Qy")⟩ alg (hexBytes (r.get "Msg"))
        (hexNat (r.get "R")) (hexNat (r.get "S"))
    | _, _ => .error .unsupportedHash
  | _ => .error .unsupportedHash

/-- Runs a Wycheproof test of a group (`curve hash der|p1363 key`): decodes the key and the
signature, then verifies. -/
def runWycheproof (cid : CurveId) (alg : HashAlg) (p1363 : Bool) (key msg sig : ByteArray) :
    Except Failure Unit :=
  if p1363 then do
    let q ← decodePoint cid.curve key
    let some (r, s) := decodeP1363 cid.curve sig | throw .badSignatureEncoding
    verify cid q alg msg r s
  else verifyDer cid key alg msg sig

/-- Runs `wycheproof.txt`; returns the failures, the test count, the passes and the file
count. -/
def runWycheproofFile : IO (Nat × Nat × Nat × Nat) := do
  let text ← IO.FS.readFile (dir / "wycheproof.txt")
  let mut fails := 0
  let mut tests := 0
  let mut passes := 0
  let mut files := 0
  let mut file := ""
  let mut group : Option (CurveId × HashAlg × Bool × ByteArray) := none
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | ["F", name, _] =>
      file := name
      files := files + 1
    | ["G", c, h, kind, key] =>
      group := match curveOf c, hashOf h with
        | some cid, some alg => some (cid, alg, kind == "p1363", hexBytes key)
        | _, _ => none
      if group.isNone then fails := fails + (← check s!"{file}: unknown group {line}" false)
    | ["T", id, result, msg, sig] =>
      tests := tests + 1
      let some (cid, alg, p1363, key) := group | continue
      let got := runWycheproof cid alg p1363 key (hexBytes msg) (hexBytes sig)
      if passed got then passes := passes + 1
      if passed got != (result == "valid") then
        fails := fails + (← check s!"{file} tcId {id}: expected {result}, got {outcomeStr got}"
          false)
    | _ => continue
  return (fails, tests, passes, files)

/-- Runs a generated record. -/
def runGenerated (r : Record) : Except Failure Unit :=
  match curveOf (r.get "curve"), hashOf (r.get "hash") with
  | some cid, some alg =>
    verifyDer cid (hexBytes (r.get "Q")) alg (hexBytes (r.get "Msg")) (hexBytes (r.get "S"))
  | _, _ => .error .unsupportedHash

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
  let cs := records (← IO.FS.readFile (dir / "SigVer.rsp"))
  f := f + (← check s!"SigVer.rsp: 90 records (got {cs.size})" (cs.size == 90))
  let mut cavpPass := 0
  for r in cs do
    let got := runCavp r
    if passed got then cavpPass := cavpPass + 1
    if passed got != (r.get "Result").startsWith "P" then
      f := f + (← check s!"SigVer.rsp {r.get "section"} Msg={(r.get "Msg").take 16}…: \
        expected {r.get "Result"}, got {outcomeStr got}" false)
  f := f + (← check s!"SigVer.rsp: 18 passing records (got {cavpPass})" (cavpPass == 18))
  -- Wycheproof.
  let (wf, wn, wp, wfiles) ← runWycheproofFile
  f := f + wf
  f := f + (← check s!"wycheproof.txt: 7 files, 3098 tests (got {wfiles}, {wn})"
    (wfiles == 7 && wn == 3098))
  IO.println s!"  ecdsa: CAVP SigVer {cs.size} vectors ({cavpPass} pass), Wycheproof {wn} \
    vectors ({wp} pass)"
  -- OpenSSL-generated, with the expected failure.
  let gs := records (← IO.FS.readFile (dir / "generated.txt"))
  f := f + (← check s!"generated.txt: 62 records (got {gs.size})" (gs.size == 62))
  for r in gs do
    let got := outcomeStr (runGenerated r)
    f := f + (← check s!"generated {r.get "name"}: expected {r.get "Result"}, got {got}"
      (got == r.get "Result"))
  -- The message-level entry point refuses a hash it has no implementation of; the
  -- digest-level one takes any digest (here a 20-byte one, the SHA-1 hook).
  let some g256 := gs.find? (·.get "name" == "p256-sha256-ok")
    | return f + (← check "generated: p256-sha256-ok present" false)
  let some g384 := gs.find? (·.get "name" == "p384-sha512-ok")
    | return f + (← check "generated: p384-sha512-ok present" false)
  f := f + (← check "SHA-224 message-level: unsupportedHash"
    (outcomeStr (verifyDer .p256 (hexBytes (g256.get "Q")) .sha224 (hexBytes (g256.get "Msg"))
      (hexBytes (g256.get "S"))) == "F unsupportedHash"))
  let q256 := decodePoint p256 (hexBytes (g256.get "Q"))
  let q384 := decodePoint p384 (hexBytes (g384.get "Q"))
  let some (r256, s256) := decodeDer (hexBytes (g256.get "S"))
    | return f + (← check "p256-sha256-ok: DER decodes" false)
  let some (r384, s384) := decodeDer (hexBytes (g384.get "S"))
    | return f + (← check "p384-sha512-ok: DER decodes" false)
  match q256, q384 with
  | .ok k256, .ok k384 =>
    f := f + (← check "20-byte digest: invalid, not an error"
      (outcomeStr (verifyDigest .p256 k256 ⟨Array.replicate 20 7⟩ r256 s256) == "F invalid"))
    -- Timings (compiled): one verification of each curve, digest included.
    let m256 := hexBytes (g256.get "Msg")
    let m384 := hexBytes (g384.get "Msg")
    let (t1, ok1) ← timeMs 21 fun _ => pure (passed (verify .p256 k256 .sha256 m256 r256 s256))
    f := f + (← check "timing run: P-256 verification passes" ok1)
    let (t2, ok2) ← timeMs 21 fun _ => pure (passed (verify .p384 k384 .sha512 m384 r384 s384))
    f := f + (← check "timing run: P-384 verification passes" ok2)
    IO.println s!"  ecdsa: P-256 verification {t1} ms; P-384 verification {t2} ms (median)"
    f := f + (← check s!"P-384 verification under 1 s ({t2} ms)" (t2 < 1000.0))
  | _, _ => f := f + (← check "generated keys decode" false)
  return f

end SafePdf.Tests.Ecdsa
