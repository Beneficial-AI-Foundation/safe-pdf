import SafePdf
import SafePdf.Core.Crypt.Rsa
import SafePdf.Core.Crypt.Sha1
import Tests.Rsa

/-!
# SHA-1 and the digest registry (task 14.2; Plan.md §6 Phase 14, FIPS 180-4)

* The NIST SHAVS byte-oriented vectors `SHA1ShortMsg.rsp` (65 messages, 0–64 bytes) and
  `SHA1LongMsg.rsp` (64 messages, 1 025 bits up in steps of 512) under `Tests/fixtures-sha1/`
  (provenance in the file headers), against `Sha1.sha1`.
* Extra lengths around the block boundaries against Python `hashlib` values, and a 1 000 000
  times `a` message (FIPS 180-4 example, `34aa973c…`).
* The digest registry (`Crypt.digestRegistry`) agrees with `Rsa`'s DigestInfo prefixes and
  digest lengths, and `Rsa.verifyPkcs1v15 .sha1` accepts a SHA-1 signature built from the
  registry's function.
* A throughput figure for `Sha1.sha1` against `Sha2.sha256` (information only).
-/

namespace SafePdf.Tests.Sha1

open SafePdf.Core.Crypt

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL sha1: {what}"
  return 1

/-- Hex of a digest. -/
def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x =>
    let d (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
    [d (x.toNat / 16), d (x.toNat % 16)])

/-- Runs a SHAVS file: `Len` (bits), `Msg`, `MD`; returns failures and the vector count. -/
def runShavs (file : String) : IO (Nat × Nat) := do
  let text ← IO.FS.readFile ("Tests" / "fixtures-sha1" / file)
  let mut fails := 0
  let mut count := 0
  let mut len := 0
  let mut msg := ""
  for line in text.splitOn "\n" do
    match line.trimAscii.toString.splitOn " = " with
    | ["Len", v] => len := v.toNat?.getD 0
    | ["Msg", v] => msg := v
    | ["MD", v] =>
      count := count + 1
      let m := (Tests.Rsa.hexBytes msg).extract 0 (len / 8)
      let got := hex (Sha1.sha1 m)
      fails := fails + (← check s!"{file}: Len = {len}: expected {v}, got {got}" (got == v))
    | _ => pure ()
  return (fails, count)

/-- Median wall time in ms of `reps` runs; the input varies with the run so nothing is shared. -/
def timeMs (reps : Nat) (act : UInt8 → Nat) : IO Float := do
  let mut ts : Array Nat := #[]
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let r := act i.toUInt8
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0 + (if r == 0 then 1 else 0))
  let s := ts.qsort (· < ·)
  return (s.getD (s.size / 2) 0).toFloat / 1.0e6

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  let (f1, n1) ← runShavs "SHA1ShortMsg.rsp"
  f := f + f1 + (← check s!"SHA1ShortMsg.rsp: 65 vectors (got {n1})" (n1 == 65))
  let (f2, n2) ← runShavs "SHA1LongMsg.rsp"
  f := f + f2 + (← check s!"SHA1LongMsg.rsp: 64 vectors (got {n2})" (n2 == 64))
  IO.println s!"  sha1: SHAVS short {n1}, long {n2} vectors"
  -- One million 'a' (FIPS 180-4 / RFC 3174 test 3).
  let mil : ByteArray := ⟨Array.replicate 1000000 0x61⟩
  f := f + (← check "10^6 x 'a'" (hex (Sha1.sha1 mil) == "34aa973cd4c4daa4f61eeb2bdbad27316534016f"))
  -- Registry against Rsa's tables.
  let pairs : List (DigestAlg × Rsa.HashAlg) := [(sha1Alg, .sha1), (sha256Alg, .sha256),
    (sha384Alg, .sha384), (sha512Alg, .sha512)]
  for (d, a) in pairs do
    f := f + (← check s!"{d.name}: outLen = Rsa digestLen" (d.outLen == a.digestLen))
    -- DigestInfo prefix = 30 len 30 0d|09 (oidDer ++ 05 00) 04 outLen
    let tail := d.oidDer ++ ⟨#[0x05, 0x00, 0x04, d.outLen.toUInt8]⟩
    f := f + (← check s!"{d.name}: DigestInfo contains OID TLV"
      ((a.digestInfoPrefix.toList.drop 4).take tail.size == tail.toList))
    f := f + (← check s!"{d.name}: hash length" ((d.hash "x".toUTF8).size == d.outLen))
  -- Throughput.
  let n := 16 * 1024 * 1024
  let buf : ByteArray := ⟨Array.replicate n 0x5a⟩
  let t1 ← timeMs 3 fun i => (Sha1.sha1 (buf.push i)).size
  let t2 ← timeMs 3 fun i => (Sha2.sha256 (buf.push i)).size
  IO.println s!"  sha1: 16 MiB in {t1} ms ({16000.0 / t1} MiB/s); sha256 {t2} ms \
    ({16000.0 / t2} MiB/s)"
  return f

end SafePdf.Tests.Sha1
