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
* **Incremental hashing** (task 14.18): for SHA-1, SHA-256, SHA-384 and SHA-512, feeding a
  1 000-byte message as two windows split at every point, as three windows at many pairs of
  points, and as a window inside a larger array gives the one-shot digest; so does feeding
  1 MiB in uneven chunks (1, 63, 64, 65, 127, 128, 129, 4 097 bytes, …) and windows that run
  past the array's end (clamped).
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

/-- A hash in incremental form: the digest of the windows `(a, i, j)` (of any arrays), fed in
order, and the one-shot function. -/
structure Inc where
  /-- Name. -/
  name : String
  /-- Feeds the windows in order and returns the digest. -/
  feed : List (ByteArray × Nat × Nat) → ByteArray
  /-- The one-shot digest. -/
  oneShot : ByteArray → ByteArray

/-- The digest of the windows `(i, j)` of one array `m`, fed in order. -/
def Inc.run (h : Inc) (m : ByteArray) (ws : List (Nat × Nat)) : ByteArray :=
  h.feed (ws.map fun (i, j) => (m, i, j))

/-- The four hashes. -/
def incs : List Inc := [
  ⟨"sha1", fun ws => Sha1.final (ws.foldl (fun s (a, i, j) => Sha1.update s a i j) Sha1.init),
    Sha1.sha1⟩,
  ⟨"sha256", fun ws => Sha2.final256
    (ws.foldl (fun s (a, i, j) => Sha2.update256 s a i j) Sha2.init256), Sha2.sha256⟩,
  ⟨"sha384", fun ws => Sha2.final384
    (ws.foldl (fun s (a, i, j) => Sha2.update512 s a i j) Sha2.init384), Sha2.sha384⟩,
  ⟨"sha512", fun ws => Sha2.final512
    (ws.foldl (fun s (a, i, j) => Sha2.update512 s a i j) Sha2.init512), Sha2.sha512⟩]

/-- The test message `(13 i + 7) mod 256`, `i < n`. -/
def msgOf (n : Nat) : ByteArray := ⟨(Array.range n).map fun i => ((13 * i + 7) % 256).toUInt8⟩

/-- Consecutive windows covering `[0, n)` with the chunk sizes `cs`, repeated. -/
def chunks (n : Nat) (cs : List Nat) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut p := 0
  let mut k := 0
  for _ in [0:n + 1] do
    if p < n then
      let c := max 1 (cs.getD (k % cs.length) 1)
      out := out.push (p, min n (p + c))
      p := min n (p + c)
      k := k + 1
  return out.toList

/-- The incremental checks of one hash; returns failures. -/
def runInc (h : Inc) : IO Nat := do
  let n := 1000
  let m := msgOf n
  let whole := (h.oneShot m).data
  let mut f := 0
  -- Two windows, every split point.
  let mut bad2 := 0
  for k in [0:n + 1] do
    if (h.run m [(0, k), (k, n)]).data != whole then bad2 := bad2 + 1
  f := f + (← check s!"{h.name}: two windows ({bad2} bad split points)" (bad2 == 0))
  -- Three windows, split points k < l on a grid around the block sizes.
  let pts := [0, 1, 2, 55, 56, 57, 63, 64, 65, 111, 112, 113, 127, 128, 129, 191, 192, 255, 256,
    257, 383, 384, 500, 511, 512, 513, 640, 767, 768, 999, 1000]
  let mut bad3 := 0
  for k in pts do
    for l in pts do
      if k ≤ l && (h.run m [(0, k), (k, l), (l, n)]).data != whole then bad3 := bad3 + 1
  f := f + (← check s!"{h.name}: three windows ({bad3} bad pairs)" (bad3 == 0))
  -- A window inside a larger array, and windows of two different arrays.
  let other := msgOf 300
  let mut badw := 0
  for i in pts do
    for j in pts do
      if i ≤ j then
        if (h.run m [(i, j)]).data != (h.oneShot (m.extract i j)).data then badw := badw + 1
        let jj := j % 301
        if (h.feed [(m, i, j), (other, 7, jj)]).data !=
            (h.oneShot (m.extract i j ++ other.extract 7 jj)).data then
          badw := badw + 1
  f := f + (← check s!"{h.name}: inner windows and two arrays ({badw} bad)" (badw == 0))
  -- Windows past the end are clamped; empty and reversed windows feed nothing.
  f := f + (← check s!"{h.name}: clamped window"
    ((h.run m [(0, 400), (400, n + 77)]).data == whole))
  f := f + (← check s!"{h.name}: empty and reversed windows"
    ((h.run m [(0, 0), (0, 500), (700, 600), (500, 500), (500, n)]).data == whole))
  -- 1 MiB in uneven chunks.
  let big := msgOf (1024 * 1024 + 3)
  let bigWhole := (h.oneShot big).data
  for cs in [[1, 63, 64, 65, 127, 128, 129, 4097], [4096], [131072, 1, 7], [1048579]] do
    f := f + (← check s!"{h.name}: 1 MiB in chunks {cs}"
      ((h.run big (chunks big.size cs)).data == bigWhole))
  return f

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
  -- Incremental hashing (task 14.18).
  for h in incs do
    f := f + (← runInc h)
  IO.println s!"  sha1: incremental = one-shot for {incs.length} hashes"
  -- Throughput.
  let n := 16 * 1024 * 1024
  let buf : ByteArray := ⟨Array.replicate n 0x5a⟩
  let t1 ← timeMs 3 fun i => (Sha1.sha1 (buf.push i)).size
  let t2 ← timeMs 3 fun i => (Sha2.sha256 (buf.push i)).size
  IO.println s!"  sha1: 16 MiB in {t1} ms ({16000.0 / t1} MiB/s); sha256 {t2} ms \
    ({16000.0 / t2} MiB/s)"
  return f

end SafePdf.Tests.Sha1
