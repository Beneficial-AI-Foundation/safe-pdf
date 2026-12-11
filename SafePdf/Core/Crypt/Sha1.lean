import SafePdf.Core.Crypt.Stream

/-!
# SHA-1 (Plan.md §6 Phase 14, task 14.2; FIPS 180-4 §6.1)

SHA-1 exists here **only to verify legacy signatures** (PDF signatures with
`/SubFilter /adbe.pkcs7.sha1`, and CMS signatures whose digest or signature algorithm is
SHA-1). It is collision-broken (SHAttered, 2017) and must never be used to create anything or
to certify integrity on its own: callers report a SHA-1 result as weak (see the digest registry
in `Core.Crypt`, `DigestAlg.strength`).

Same conventions as `Core.Crypt.Sha2`: smallest trusted implementation checked against NIST
vectors, no correctness proof of the hash itself, no `partial`, no `!` indexing. The message
is not copied for padding: whole blocks are read in place with `UInt32` words, and only the
last one or two padded blocks are built (at most 128 bytes). Cost is linear.

**Incremental** (task 14.18): `init`/`update`/`final` over windows of `ByteArray`s through
`Core.Crypt.Stream`; `sha1` is `final (update init msg 0 msg.size)`, and the incremental
result over one or two consecutive windows equals `sha1` of their copy (`final_update`,
`final_update_update`, proved).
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
@[inline] def be32 (b : ByteArray) (i : Nat) : UInt32 := Stream.be32 b i

/-- Word `t` of the 64-byte block at byte offset `off` of `msg`, for `t < 16` (0 beyond: the
schedule reads no other, and the zero makes the block's words a function of its 64 bytes
alone, `word_extract`). -/
@[inline] def word (msg : ByteArray) (off t : Nat) : UInt32 :=
  if t < 16 then be32 msg (off + 4 * t) else 0

/-- The message schedule (FIPS 180-4 §6.1.2 step 1) of the block whose words are `wd t`:
80 words. -/
@[inline] def scheduleOf (wd : Nat → UInt32) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 80
  for t in [0:16] do
    w := w.push (wd t)
  for t in [16:80] do
    w := w.push (rotl (w.getD (t - 3) 0 ^^^ w.getD (t - 8) 0 ^^^ w.getD (t - 14) 0 ^^^
      w.getD (t - 16) 0) 1)
  return w

/-- The message schedule of the 64-byte block at byte offset `off` of `msg` (FIPS 180-4
§6.1.2 step 1): 80 words. -/
def schedule (msg : ByteArray) (off : Nat) : Array UInt32 := scheduleOf (word msg off)

/-- One round (FIPS 180-4 §6.1.2 step 3) with the logical function value `f` and constant `k`. -/
@[inline] def step (s : State) (f k wt : UInt32) : State :=
  ⟨rotl s.a 5 + f + s.e + k + wt, s.a, rotl s.b 30, s.c, s.d⟩

/-- The 80 rounds over a message schedule `w`, added to the chaining value `h` (FIPS 180-4
§6.1.2 steps 2–4). -/
@[inline] def rounds (h : State) (w : Array UInt32) : State := Id.run do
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

/-- Processes the 64-byte block at byte offset `off` of `msg` (FIPS 180-4 §6.1.2). -/
def compress (h : State) (msg : ByteArray) (off : Nat) : State :=
  rounds h (scheduleOf (word msg off))

/-- The final one or two blocks of the padding (FIPS 180-4 §5.1.1) of a message of `n` bytes
whose last `n % 64` bytes are `rest`: `rest`, a `0x80` byte, zeros, the bit length as a 64-bit
big-endian number. -/
def padTail (rest : ByteArray) (n : Nat) : ByteArray := Stream.padTail rest n 64 8

/-- The 20-byte digest of a chaining value (FIPS 180-4 §6.1.2, the final hash value). -/
def digestOf (h : State) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 20
  for w in [h.a, h.b, h.c, h.d, h.e] do
    out := (((out.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push
      w.toUInt8
  return out

/-! ## Incremental hashing (task 14.18)

`Hasher` is `Stream.St State`: the chaining value, the pending bytes of an incomplete block
and the length so far. `update` hashes a window of a `ByteArray` in place (whole blocks are
never copied, `Stream.update`); `final` pads and returns the digest. The one-shot `sha1` is
`final (update init msg 0 msg.size)`, and `final_update` / `final_update_update` say the
incremental result over one window or two consecutive windows is `sha1` of their copy. -/

/-- An incremental SHA-1 computation. -/
abbrev Hasher := Stream.St State

/-- The start of a SHA-1 computation: the initial value, nothing pending. -/
def init : Hasher := ⟨iv, ByteArray.empty, 0⟩

/-- **Feeds the window `a[i, j)`** (clamped to `a.size`) to a SHA-1 computation, in place. -/
def update (s : Hasher) (a : ByteArray) (i j : Nat) : Hasher := Stream.update 64 compress s a i j

/-- **The digest** of a SHA-1 computation: 20 bytes. -/
def final (s : Hasher) : ByteArray := digestOf (Stream.finish 64 8 compress s)

/-- The SHA-1 digest of `msg` (FIPS 180-4 §6.1): 20 bytes. Only for legacy signature
verification; see the module doc. -/
def sha1 (msg : ByteArray) : ByteArray := final (update init msg 0 msg.size)

/-- A block's words are those of its copy. -/
theorem word_extract {a : ByteArray} {p : Nat} (hp : p + 64 ≤ a.size) :
    word a p = word (a.extract p (p + 64)) 0 := by
  funext t
  unfold word be32
  split
  · rw [Stream.be32_extract hp (by omega), Nat.zero_add]
  · rfl

/-- SHA-1's compression function reads only its block. -/
theorem compress_local : Stream.Local 64 compress := by
  intro h a p hp
  unfold compress
  rw [word_extract hp]

/-- `update` keeps the pending block incomplete. -/
theorem update_inv (s : Hasher) (hs : s.buf.size < 64) (a : ByteArray) (i j : Nat) :
    (update s a i j).buf.size < 64 :=
  Stream.update_inv 64 compress (by decide) compress_local s hs a i j

/-- **One window**: hashing `a[i, j)` in place gives `sha1` of its copy. -/
theorem final_update (a : ByteArray) (i j : Nat) :
    final (update init a i j) = sha1 (a.extract i j) := by
  unfold sha1 update
  rw [Stream.update_extract 64 compress (by decide) compress_local init (by decide)]

/-- **Two consecutive windows** hash as their concatenation: feeding `a[i, j)` then
`a'[i', j')` from any state with an incomplete pending block is feeding the concatenated
copy. -/
theorem update_update (s : Hasher) (hs : s.buf.size < 64) (a : ByteArray) (i j : Nat)
    (a' : ByteArray) (i' j' : Nat) :
    update (update s a i j) a' i' j' =
      update s (a.extract i j ++ a'.extract i' j') 0 (a.extract i j ++ a'.extract i' j').size :=
  Stream.update_update 64 compress (by decide) compress_local s hs a i j a' i' j'

/-- **Two windows, digest**: hashing `a[i, j)` then `a'[i', j')` in place gives `sha1` of the
concatenated copies. -/
theorem final_update_update (a : ByteArray) (i j : Nat) (a' : ByteArray) (i' j' : Nat) :
    final (update (update init a i j) a' i' j') = sha1 (a.extract i j ++ a'.extract i' j') := by
  rw [update_update init (by decide)]
  rfl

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

/-! Incremental = one-shot at split points around the block boundaries (task 14.18; the
exhaustive splits run in `Tests/Sha1.lean`): two windows of one array, a window inside a
larger array, and three updates. -/

/-- Split points of a 300-byte message. -/
private def cuts : List Nat := [0, 1, 55, 56, 63, 64, 65, 127, 128, 129, 200, 256, 299, 300]

#guard let m := seqBytes 300
  cuts.all fun k => (final (update (update init m 0 k) m k 300)).data == (sha1 m).data
#guard let m := seqBytes 300
  cuts.all fun k => (final (update init m k 300)).data == (sha1 (m.extract k 300)).data
#guard let m := seqBytes 300
  cuts.all fun k => (final (update (update (update init m 0 k) m k (k + 70)) m (k + 70) 300)).data ==
    (sha1 m).data

end SafePdf.Core.Crypt.Sha1
