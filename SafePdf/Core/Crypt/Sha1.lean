/-!
# SHA-1 (Plan.md §6 Phase 14, task 14.2; FIPS 180-4 §6.1)

SHA-1 exists here **only to verify legacy signatures** (PDF signatures with
`/SubFilter /adbe.pkcs7.sha1`, and CMS signatures whose digest or signature algorithm is
SHA-1). It is collision-broken (SHAttered, 2017) and must never be used to create anything or
to certify integrity on its own: callers report a SHA-1 result as weak (see the digest registry
in `Core.Crypt`, `DigestAlg.strength`).

Same conventions as `Core.Crypt.Sha2`: smallest trusted implementation checked against NIST
vectors, no correctness proof, no `partial`, no `!` indexing. Unlike `Sha2`, the message is not
copied for padding: whole blocks are read in place with `USize` offsets and `UInt32` words,
and only the last one or two padded blocks are built (at most 128 bytes). Cost is linear.
-/

namespace SafePdf.Core.Crypt.Sha1

/-- The SHA-1 chaining value: five 32-bit words (FIPS 180-4 §5.3.1). -/
structure State where
  /-- Word 0. -/ a : UInt32
  /-- Word 1. -/ b : UInt32
  /-- Word 2. -/ c : UInt32
  /-- Word 3. -/ d : UInt32
  /-- Word 4. -/ e : UInt32

/-- The SHA-1 initial hash value (FIPS 180-4 §5.3.1). -/
def iv : State := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

/-- Left rotation of a 32-bit word by `n` bits (`0 < n < 32`). -/
@[inline] def rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- The big-endian 32-bit word at byte offset `i` (out-of-range bytes read as 0). -/
@[inline] def be32 (b : ByteArray) (i : USize) : UInt32 :=
  ((b[i.toNat]?.getD 0).toUInt32 <<< 24) ||| ((b[i.toNat + 1]?.getD 0).toUInt32 <<< 16) |||
    ((b[i.toNat + 2]?.getD 0).toUInt32 <<< 8) ||| (b[i.toNat + 3]?.getD 0).toUInt32

/-- The message schedule of the 64-byte block at byte offset `off` of `msg` (FIPS 180-4
§6.1.2 step 1): 80 words. -/
def schedule (msg : ByteArray) (off : USize) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 80
  for t in [0:16] do
    w := w.push (be32 msg (off + 4 * t.toUSize))
  for t in [16:80] do
    w := w.push (rotl (w.getD (t - 3) 0 ^^^ w.getD (t - 8) 0 ^^^ w.getD (t - 14) 0 ^^^
      w.getD (t - 16) 0) 1)
  return w

/-- One round (FIPS 180-4 §6.1.2 step 3) with the logical function value `f` and constant `k`. -/
@[inline] def step (s : State) (f k wt : UInt32) : State :=
  ⟨rotl s.a 5 + f + s.e + k + wt, s.a, rotl s.b 30, s.c, s.d⟩

/-- Processes the 64-byte block at byte offset `off` of `msg` (FIPS 180-4 §6.1.2). -/
def compress (h : State) (msg : ByteArray) (off : USize) : State := Id.run do
  let w := schedule msg off
  let mut s := h
  for t in [0:20] do
    s := step s ((s.b &&& s.c) ||| (~~~s.b &&& s.d)) 0x5a827999 (w.getD t 0)
  for t in [20:40] do
    s := step s (s.b ^^^ s.c ^^^ s.d) 0x6ed9eba1 (w.getD t 0)
  for t in [40:60] do
    s := step s ((s.b &&& s.c) ||| (s.b &&& s.d) ||| (s.c &&& s.d)) 0x8f1bbcdc (w.getD t 0)
  for t in [60:80] do
    s := step s (s.b ^^^ s.c ^^^ s.d) 0xca62c1d6 (w.getD t 0)
  return ⟨h.a + s.a, h.b + s.b, h.c + s.c, h.d + s.d, h.e + s.e⟩

/-- The final one or two blocks of the padding (FIPS 180-4 §5.1.1) of a message of `n` bytes
whose last `n % 64` bytes are `rest`: `rest`, a `0x80` byte, zeros, the bit length as a 64-bit
big-endian number. -/
def padTail (rest : ByteArray) (n : Nat) : ByteArray := Id.run do
  let used := rest.size + 1 + 8
  let zeros := (64 - used % 64) % 64
  let mut out := ByteArray.emptyWithCapacity (used + zeros)
  out := out ++ rest
  out := out.push 0x80
  for _ in [0:zeros] do
    out := out.push 0
  let bits := n * 8
  for k in [0:8] do
    out := out.push (bits >>> (8 * (7 - k))).toUInt8
  return out

/-- The SHA-1 digest of `msg` (FIPS 180-4 §6.1): 20 bytes. Only for legacy signature
verification; see the module doc. -/
def sha1 (msg : ByteArray) : ByteArray := Id.run do
  let n := msg.size
  let full := n / 64
  let mut h := iv
  for blk in [0:full] do
    h := compress h msg (64 * blk).toUSize
  let tail := padTail (msg.extract (64 * full) n) n
  for blk in [0:tail.size / 64] do
    h := compress h tail (64 * blk).toUSize
  let mut out := ByteArray.emptyWithCapacity 20
  for w in [h.a, h.b, h.c, h.d, h.e] do
    out := (((out.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push
      w.toUInt8
  return out

/-! ## Test vectors

FIPS 180-4 examples and block-boundary lengths (reference: Python `hashlib`). The NIST SHAVS
short and long message vectors run in `Tests/Sha1.lean`. -/

/-- Decodes a hex string; test helper. -/
private def fromHex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 :=
    if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
    else 0
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit (cs.getD (2 * i) '0') * 16 + digit (cs.getD (2 * i + 1) '0'))
  return out

/-- `sha1 msg` is the digest given in hex. -/
private def check (msg : ByteArray) (hex : String) : Bool := (sha1 msg).data == (fromHex hex).data

/-- The bytes `0, 1, …, n - 1` (mod 256). -/
private def seqBytes (n : Nat) : ByteArray := ⟨(Array.range n).map (·.toUInt8)⟩

#guard check "".toUTF8 "da39a3ee5e6b4b0d3255bfef95601890afd80709"
#guard check "abc".toUTF8 "a9993e364706816aba3e25717850c26c9cd0d89d"
#guard check "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
#guard check "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8
  "a49b2446a02c645bf419f995b67091253a04a259"
#guard check "The quick brown fox jumps over the lazy dog".toUTF8
  "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12"
#guard check (seqBytes 55) "8ae2d46729cfe68ff927af5eec9c7d1b66d65ac2"
#guard check (seqBytes 56) "636e2ec698dac903498e648bd2f3af641d3c88cb"
#guard check (seqBytes 63) "6d942da0c4392b123528f2905c713a3ce28364bd"
#guard check (seqBytes 64) "c6138d514ffa2135bfce0ed0b8fac65669917ec7"
#guard check (seqBytes 65) "69bd728ad6e13cd76ff19751fde427b00e395746"
#guard check (seqBytes 200) "54d11e99127d159799dbce10f51a75e697780478"

end SafePdf.Core.Crypt.Sha1
