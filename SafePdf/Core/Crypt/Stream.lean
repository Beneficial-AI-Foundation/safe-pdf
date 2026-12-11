/-!
# Incremental block hashing (Plan.md §6 Phase 14, task 14.18; FIPS 180-4 §5.1, §6)

SHA-1 and SHA-256/384/512 share one Merkle–Damgård shape: the message is cut into blocks of
`B` bytes (64 or 128), each block is mixed into a chaining value by a compression function,
and the end is padded (§5.1: a `0x80` byte, zeros, the bit length in `L` big-endian bytes).
This module gives that shape an **incremental** form, generic in the chaining value `σ` and
the compression function `cmp h msg off` (which mixes the block of `msg` at byte offset
`off` into `h`):

* `St σ`: the chaining value, the pending bytes of an incomplete block (`buf`, fewer than
  `B`) and the message length so far;
* `update B cmp s a i j`: feeds the window `a[i, j)` of a `ByteArray` **without copying it**:
  whole blocks are compressed in place, only an incomplete block at either end (at most
  `B - 1` bytes each) is copied into `buf`;
* `finish B L cmp s`: pads the pending bytes and returns the last chaining value.

**Specification.** `feed B cmp s l` pushes the bytes of the list `l` one at a time
(`pushByte`: append to `buf`, compress it when it reaches `B` bytes); it is a `List.foldl`,
so feeding `l₁ ++ l₂` is feeding `l₁` then `l₂` (`feed_append`). The main theorem
`update_eq_feed` says the in-place `update` is `feed` of the window's bytes, provided the
compression function only reads its block (`Local`). Consequences:
`update_extract` (a window hashes as its copy) and `update_update` (two consecutive windows
hash as their concatenation). The hash modules define their one-shot functions as
`finish ∘ update` over the whole message, so the one-shot and the incremental results agree
by these theorems (`Sha1.final_update`, `Sha2.final256_update`, …).

Pure, total, no `!` indexing; loops are structural recursions.
-/

namespace SafePdf.Core.Crypt.Stream

/-- An incremental hash state: the chaining value `h`, the pending bytes `buf` of an
incomplete block (fewer than the block size), and the number of bytes fed so far `len`. -/
structure St (σ : Type) where
  /-- The chaining value. -/
  h : σ
  /-- The bytes of the incomplete block (fewer than the block size). -/
  buf : ByteArray
  /-- The number of bytes fed so far. -/
  len : Nat

variable {σ : Type}

/-! ## Specification: one byte at a time -/

/-- Feeds one byte: appends it to the pending block and compresses the block when it reaches
`B` bytes. -/
def pushByte (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) (x : UInt8) : St σ :=
  if s.buf.size + 1 = B then ⟨cmp s.h (s.buf.push x) 0, ByteArray.empty, s.len + 1⟩
  else ⟨s.h, s.buf.push x, s.len + 1⟩

/-- **The specification of feeding**: the bytes of `l`, one at a time (`pushByte`). -/
def feed (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) (l : List UInt8) : St σ :=
  l.foldl (pushByte B cmp) s

/-! ## Implementation: windows in place -/

/-- Compresses the `n` consecutive blocks of `a` starting at byte offset `p`, in place. -/
@[specialize] def blocks (B : Nat) (cmp : σ → ByteArray → Nat → σ) (h : σ) (a : ByteArray)
    (p : Nat) : Nat → σ
  | 0 => h
  | n + 1 => blocks B cmp (cmp h a p) a (p + B) n

/-- From an empty pending block: compresses the whole blocks of `a[i, j)` in place and keeps
the rest (fewer than `B` bytes) as the pending block. -/
@[specialize] def bulk (B : Nat) (cmp : σ → ByteArray → Nat → σ) (h : σ) (len : Nat) (a : ByteArray)
    (i j : Nat) : St σ :=
  let n := (j - i) / B
  ⟨blocks B cmp h a i n, a.extract (i + B * n) j, len + (j - i)⟩

/-- **Feeds the window `a[i, j)`** (clamped to `a.size`) without copying it: a pending block
is completed from the window's start (copying at most `B - 1` bytes), whole blocks are
compressed in place (`blocks`), and the remainder becomes the pending block. -/
@[specialize] def update (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) (a : ByteArray)
    (i j : Nat) : St σ :=
  let j := min j a.size
  if s.buf.size + (j - i) < B then ⟨s.h, s.buf ++ a.extract i j, s.len + (j - i)⟩
  else if s.buf.size = 0 then bulk B cmp s.h s.len a i j
  else
    let k := i + (B - s.buf.size)
    bulk B cmp (cmp s.h (s.buf ++ a.extract i k) 0) (s.len + (B - s.buf.size)) a k j

/-- The final one or two blocks of the padding (FIPS 180-4 §5.1) of a message of `n` bytes
whose last `n % B` bytes are `rest`: `rest`, a `0x80` byte, zeros, the bit length as an
`L`-byte big-endian number; the size is a multiple of `B`. -/
def padTail (rest : ByteArray) (n B L : Nat) : ByteArray := Id.run do
  let used := rest.size + 1 + L
  let zeros := (B - used % B) % B
  let mut out := ByteArray.emptyWithCapacity (used + zeros)
  out := out ++ rest
  out := out.push 0x80
  for _ in [0:zeros] do
    out := out.push 0
  let bits := n * 8
  for k in [0:L] do
    out := out.push (bits >>> (8 * (L - 1 - k))).toUInt8
  return out

/-- **Finishes** a hash: pads the pending bytes (`padTail` with the length so far) and
compresses the padded blocks; the result is the last chaining value. -/
@[specialize] def finish (B L : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) : σ :=
  let t := padTail s.buf s.len B L
  blocks B cmp s.h t 0 (t.size / B)

/-! ## Proofs -/

/-- A compression function is **local** when it reads only its block: compressing the block
at offset `p` of `a` is compressing the copy of that block at offset 0. -/
def Local (B : Nat) (cmp : σ → ByteArray → Nat → σ) : Prop :=
  ∀ h a p, p + B ≤ a.size → cmp h a p = cmp h (a.extract p (p + B)) 0

/-- A byte of a copied window is the byte at the shifted offset. -/
theorem getElem?_extract {a : ByteArray} {p e k : Nat} (he : e ≤ a.size) (hk : p + k < e) :
    (a.extract p e)[k]? = a[p + k]? := by
  have h1 : k < (a.extract p e).size := by
    rw [ByteArray.size_extract]; omega
  have h2 : p + k < a.size := by omega
  rw [getElem?_pos (a.extract p e) k h1, getElem?_pos a (p + k) h2, ByteArray.getElem_extract]

/-- The bytes of the window `a[i, j)`, as a list. -/
abbrev bl (a : ByteArray) (i j : Nat) : List UInt8 := (a.extract i j).data.toList

/-- The number of bytes of a window. -/
theorem length_bl (a : ByteArray) (i j : Nat) : (bl a i j).length = min j a.size - i := by
  simp [bl]
  omega

/-- Two consecutive windows are one window. -/
theorem bl_append (a : ByteArray) {i k j : Nat} (h1 : i ≤ k) (h2 : k ≤ j) :
    bl a i j = bl a i k ++ bl a k j := by
  simp only [bl]
  rw [← Array.toList_append, ← ByteArray.data_append, ByteArray.extract_append_extract,
    Nat.min_eq_left h1, Nat.max_eq_right h2]

/-- A list's bytes appended to a buffer are its `ByteArray`. -/
theorem append_mk (x : ByteArray) (a : ByteArray) (i j : Nat) :
    x ++ ⟨(bl a i j).toArray⟩ = x ++ a.extract i j := by
  simp only [bl, Array.toArray_toList]

/-- The size of a list's `ByteArray`. -/
@[simp] theorem size_mk (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := by
  simp [ByteArray.size]

/-- Feeding a concatenation feeds its parts in turn. -/
theorem feed_append (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ)
    (l₁ l₂ : List UInt8) : feed B cmp s (l₁ ++ l₂) = feed B cmp (feed B cmp s l₁) l₂ := by
  simp [feed, List.foldl_append]

/-- Feeding the empty list changes nothing. -/
@[simp] theorem feed_nil (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) :
    feed B cmp s [] = s := rfl

/-- **Filling**: bytes that leave the pending block incomplete are appended to it. -/
theorem feed_fill (B : Nat) (cmp : σ → ByteArray → Nat → σ) (l : List UInt8) :
    ∀ s : St σ, s.buf.size + l.length < B →
      feed B cmp s l = ⟨s.h, s.buf ++ ⟨l.toArray⟩, s.len + l.length⟩ := by
  induction l with
  | nil =>
    intro s _
    obtain ⟨h, b, n⟩ := s
    show (⟨h, b, n⟩ : St σ) = ⟨h, b ++ ⟨#[]⟩, n + 0⟩
    congr 1
    apply ByteArray.ext
    simp
  | cons x l ih =>
    intro s hs
    simp only [List.length_cons] at hs
    have hp : pushByte B cmp s x = ⟨s.h, s.buf.push x, s.len + 1⟩ := by
      unfold pushByte
      split
      · exfalso; omega
      · rfl
    show feed B cmp (pushByte B cmp s x) l = _
    rw [hp, ih _ (by simp only [ByteArray.size_push]; omega)]
    simp only [List.length_cons, St.mk.injEq, true_and]
    refine ⟨?_, by omega⟩
    apply ByteArray.ext
    simp

/-- **Completing a block**: bytes that complete the pending block compress it. -/
theorem feed_full (B : Nat) (cmp : σ → ByteArray → Nat → σ) (s : St σ) (l : List UInt8)
    (hl : l ≠ []) (hs : s.buf.size + l.length = B) :
    feed B cmp s l = ⟨cmp s.h (s.buf ++ ⟨l.toArray⟩) 0, ByteArray.empty, s.len + l.length⟩ := by
  obtain ⟨l', x, rfl⟩ : ∃ l' x, l = l' ++ [x] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_concat_getLast hl).symm⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hs
  rw [feed_append, feed_fill B cmp l' s (by omega)]
  show pushByte B cmp _ x = _
  unfold pushByte
  simp only [ByteArray.size_append, size_mk]
  split
  case isFalse h => exfalso; exact h (by omega)
  simp only [List.length_append, List.length_cons, List.length_nil, St.mk.injEq]
  refine ⟨?_, trivial, by omega⟩
  congr 1
  apply ByteArray.ext
  simp

/-- Feeding keeps the pending block shorter than a block. -/
theorem feed_inv (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B) (l : List UInt8) :
    ∀ s : St σ, s.buf.size < B → (feed B cmp s l).buf.size < B := by
  induction l with
  | nil => intro s hs; exact hs
  | cons x l ih =>
    intro s hs
    show (feed B cmp (pushByte B cmp s x) l).buf.size < B
    apply ih
    unfold pushByte
    split
    · simp only [ByteArray.size_empty]; exact hB
    · simp only [ByteArray.size_push]; omega

/-- **Whole blocks in place**: from an empty pending block, `blocks` is feeding the bytes of
the `n` blocks. -/
theorem feed_blocks (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (a : ByteArray) (n : Nat) :
    ∀ (h : σ) (p len : Nat), p + B * n ≤ a.size →
      feed B cmp ⟨h, ByteArray.empty, len⟩ (bl a p (p + B * n)) =
        ⟨blocks B cmp h a p n, ByteArray.empty, len + B * n⟩ := by
  induction n with
  | zero =>
    intro h p len _
    simp [bl, blocks]
  | succ n ih =>
    intro h p len hp
    rw [Nat.mul_succ] at hp ⊢
    have hlen : (bl a p (p + B)).length = B := by rw [length_bl]; omega
    rw [bl_append a (k := p + B) (by omega) (by omega), feed_append,
      feed_full B cmp ⟨h, ByteArray.empty, len⟩ (bl a p (p + B))
        (by intro he; rw [he] at hlen; simp at hlen; omega)
        (by simp only [ByteArray.size_empty]; omega),
      append_mk, ByteArray.empty_append, ← hloc h a p (by omega), hlen,
      show p + (B * n + B) = p + B + B * n by omega, ih _ _ _ (by omega)]
    simp only [blocks, St.mk.injEq, true_and]
    omega

/-- `bulk` is feeding the window from an empty pending block. -/
theorem bulk_eq_feed (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (h : σ) (len : Nat) (a : ByteArray) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ a.size) :
    bulk B cmp h len a i j = feed B cmp ⟨h, ByteArray.empty, len⟩ (bl a i j) := by
  have hmd := Nat.mod_add_div (j - i) B
  have hml := Nat.mod_lt (j - i) hB
  generalize hq : (j - i) / B = q at hmd
  unfold bulk
  simp only [hq]
  have hbq : i + B * q ≤ j := by omega
  rw [bl_append a (k := i + B * q) (by omega) hbq, feed_append,
    feed_blocks B cmp hB hloc a q h i len (by omega),
    feed_fill B cmp _ _ (by simp only [ByteArray.size_empty, length_bl]; omega)]
  simp only [St.mk.injEq, true_and, append_mk, ByteArray.empty_append, length_bl]
  omega

/-- A window is the window clamped to the array. -/
theorem extract_min (a : ByteArray) (i j : Nat) : a.extract i j = a.extract i (min j a.size) := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_extract]
  apply Array.ext
  · simp only [Array.size_extract]
    show min j a.size - i = min (min j a.size) a.size - i
    omega
  · intro k h1 h2
    simp only [Array.getElem_extract]

/-- **The in-place update is the specification**: `update` feeds the bytes of the window
(clamped to the array), for any state whose pending block is incomplete. -/
theorem update_eq_feed (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (s : St σ) (hs : s.buf.size < B) (a : ByteArray) (i j : Nat) :
    update B cmp s a i j = feed B cmp s (bl a i j) := by
  have hbl : bl a i j = bl a i (min j a.size) := by simp only [bl]; rw [extract_min a i j]
  rw [hbl]
  simp only [update]
  have hj : min j a.size ≤ a.size := Nat.min_le_right _ _
  generalize min j a.size = j' at hj ⊢
  have hl : (bl a i j').length = j' - i := by rw [length_bl]; omega
  split
  · rw [feed_fill B cmp _ _ (by rw [hl]; omega), hl, append_mk]
  · split
    · rename_i h0
      obtain ⟨sh, sb, sl⟩ := s
      have : sb = ByteArray.empty := by
        apply ByteArray.ext
        exact Array.eq_empty_of_size_eq_zero h0
      subst this
      exact bulk_eq_feed B cmp hB hloc _ _ a (by omega) hj
    · rename_i _ h0
      have hk : i + (B - s.buf.size) ≤ j' := by omega
      have hne : bl a i (i + (B - s.buf.size)) ≠ [] := by
        intro he
        have := length_bl a i (i + (B - s.buf.size))
        rw [he] at this
        simp at this
        omega
      rw [bl_append a (k := i + (B - s.buf.size)) (by omega) hk, feed_append,
        feed_full B cmp s (bl a i (i + (B - s.buf.size))) hne (by rw [length_bl]; omega),
        append_mk, length_bl, bulk_eq_feed B cmp hB hloc _ _ a hk hj]
      congr 3
      omega

/-- `update` keeps the pending block shorter than a block. -/
theorem update_inv (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (s : St σ) (hs : s.buf.size < B) (a : ByteArray) (i j : Nat) :
    (update B cmp s a i j).buf.size < B := by
  rw [update_eq_feed B cmp hB hloc s hs]
  exact feed_inv B cmp hB _ s hs

/-- **A window hashes as its copy**: feeding `a[i, j)` in place is feeding the array
`a.extract i j` whole. -/
theorem update_extract (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (s : St σ) (hs : s.buf.size < B) (a : ByteArray) (i j : Nat) :
    update B cmp s a i j = update B cmp s (a.extract i j) 0 (a.extract i j).size := by
  rw [update_eq_feed B cmp hB hloc s hs, update_eq_feed B cmp hB hloc s hs, bl, bl,
    ByteArray.extract_zero_size]

/-- **Two consecutive windows hash as their concatenation**: feeding `a[i, j)` and then
`a'[i', j')` is feeding the array `a.extract i j ++ a'.extract i' j'` whole. -/
theorem update_update (B : Nat) (cmp : σ → ByteArray → Nat → σ) (hB : 0 < B)
    (hloc : Local B cmp) (s : St σ) (hs : s.buf.size < B) (a : ByteArray) (i j : Nat)
    (a' : ByteArray) (i' j' : Nat) :
    update B cmp (update B cmp s a i j) a' i' j' =
      update B cmp s (a.extract i j ++ a'.extract i' j') 0
        (a.extract i j ++ a'.extract i' j').size := by
  rw [update_eq_feed B cmp hB hloc _ (update_inv B cmp hB hloc s hs a i j),
    update_eq_feed B cmp hB hloc s hs, update_eq_feed B cmp hB hloc s hs, ← feed_append]
  simp only [bl, ByteArray.extract_zero_size, ByteArray.data_append, Array.toList_append]

/-! ## Big-endian words of a block -/

/-- The big-endian 32-bit word at byte offset `i` (out-of-range bytes read as 0). -/
@[inline] def be32 (b : ByteArray) (i : Nat) : UInt32 :=
  ((b[i]?.getD 0).toUInt32 <<< 24) ||| ((b[i+1]?.getD 0).toUInt32 <<< 16) |||
    ((b[i+2]?.getD 0).toUInt32 <<< 8) ||| (b[i+3]?.getD 0).toUInt32

/-- A word of a copied block is the word at the shifted offset. -/
theorem be32_extract {a : ByteArray} {p B i : Nat} (hp : p + B ≤ a.size) (hi : i + 4 ≤ B) :
    be32 (a.extract p (p + B)) i = be32 a (p + i) := by
  have h0 := getElem?_extract (p := p) (e := p + B) (k := i) hp (by omega)
  have h1 := getElem?_extract (p := p) (e := p + B) (k := i + 1) hp (by omega)
  have h2 := getElem?_extract (p := p) (e := p + B) (k := i + 2) hp (by omega)
  have h3 := getElem?_extract (p := p) (e := p + B) (k := i + 3) hp (by omega)
  simp only [be32, h0, h1, h2, h3, Nat.add_assoc]

end SafePdf.Core.Crypt.Stream
