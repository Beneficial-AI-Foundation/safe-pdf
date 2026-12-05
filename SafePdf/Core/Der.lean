import SafePdf.Core.Limits
import SafePdf.Spec.Der

/-!
# ASN.1 DER subset — efficient decoder (Plan.md §5.1, §6 Phase 14; task 14.1)

The decoder CMS and X.509 (tasks 14.5, 14.6) read signatures with. It works in place over a
`ByteArray` window `[p, e)`: the result is a tree of `Node`s that record their identifier
byte and **byte spans** (header start, content start, content length) into the input, so raw
spans (the TBSCertificate, the signed attributes) are available without re-encoding and no
per-byte list is built. It is total, without backtracking, and bounded:

* **depth**: constructed values nest at most `Limits.maxDerDepth` deep (`DerError.depth`); the
  recursion depth of the decoder is that bound, the sibling loop is tail-recursive;
* **size**: one value's encoding is at most `Limits.maxDerBytes` bytes, checked from its header
  before anything inside it is decoded (`DerError.tooLarge`);
* **time**: linear in the value's size (every byte is read once by the header and content
  checks; the tree has at most one node per two bytes).

Every rejection carries the byte offset and the reason (`DerError`): truncated header,
high-tag-number form, unsupported or mis-constructed tag, indefinite length, reserved length
byte, non-minimal length, length past the end, content rule, depth, size, trailing bytes.

## Equivalence with the spec (Plan.md §5.1 step 3)

The window `[p, e)` is seen by the spec as the list `win bytes p e`.

* `parsePrefixIn_spec` — `parsePrefixIn` (one value, the rest reported) agrees with
  `Spec.Der.decodeBounded maxDerDepth maxDerBytes`: same success, same value
  (`Node.toTlv`), and the end position is where the spec's rest starts.
* `parseIn_spec` — `parseIn` (the whole window) agrees with `Spec.Der.decodeExact`.
* `parseIn_trailing` — **strict prefix**: when one value parses but bytes remain, `parseIn`
  reports `DerError.trailing` at the first trailing byte.
* `parsePrefixIn_span` — the parsed bytes `[p, q)` are the canonical encoding of the decoded
  value, which is well-formed and within the depth bound (through the spec's round trips
  `Spec.Der.encode_decode`).
* `parsePrefixIn_spanned` — every node of the tree, not only the root, records its encoding:
  `[start, stop)` is the canonical encoding of its value (`Node.Spanned`), so the raw bytes of an
  inner value (the TBSCertificate, the signed attributes) are what the signature covers.
* `parsePrefixIn_size` — an accepted value spans at most `maxDerBytes` bytes (the depth bound is
  part of `parsePrefixIn_span`).
* `retagSet_spec` — the re-tag step of signature verification: the parsed constructed value's
  bytes with the identifier byte replaced by `0x31` are exactly `Spec.Der.encode` of the
  re-tagged value, and decode back to it (`Spec.Der.decode_encode_retag`).

The accessors (`Node.intVal`, `natVal`, `oidArcs`, `contentEq`, `boolVal`, `bitBytes`,
`bitUnused`) read content in place for the X.509 and CMS layers. They are proven equal to the
typed-value decoders of the spec on the node's content window (task 14.16): `Node.natVal_eq`
(`Spec.Der.beNat`), `Node.intVal_eq` (`Spec.Der.decInt`), `Node.oidArcs_eq`
(`Spec.Der.decOid`), `Node.boolVal_eq` (`decBool`), `Node.bitBytes_eq` / `Node.bitUnused_eq`
(`decBits`) and `Node.contentEq_eq` (byte equality); and through the round trips, on a node
whose typed value (`Spec.Der.Value.ofTlv`) is `v`, each accessor returns the field of `v`
(`Node.intVal_of_value`, `natVal_of_value`, `oidArcs_of_value`, `boolVal_of_value`,
`bitBytes_of_value`, `bitUnused_of_value`). The hypothesis some of them need, that the node
ends inside the input, holds for every node of a decoded tree (`parsePrefixIn_inBounds`,
`parseIn_inBounds`, `Node.InBounds.child`). `Node.dig2_eq` relates two digits read in place to
`Spec.Der.dig2L` (for X.509's time parsing).

The content checks read the window through `Spec.Der.View` (`byteView`), proven equal to the
spec's `listView` of the window (`byteView_eq`), so the DER content rules are shared, not
restated.
-/

namespace SafePdf.Core.Der

open SafePdf.Spec.Der (Tlv View listView contentOkV contentOk idOk isCons tagNum isDigit
  oidStep readLen splitTlv splitAll build decode decodeBounded decodeExact encode beNat retag)

/-! ## Errors and nodes -/

/-- Why a DER decode failed; every reason carries the byte offset of the value (or length
byte) it concerns. -/
inductive DerError where
  /-- The input ends inside an identifier or length. -/
  | truncated (off : Nat)
  /-- The multi-byte (high-tag-number) identifier form, not supported. -/
  | highTag (off : Nat)
  /-- An unsupported universal tag, or a constructed bit DER forbids (`Spec.Der.idOk`). -/
  | badTag (off : Nat)
  /-- The indefinite length form (`0x80`), which DER forbids. -/
  | indefiniteLength (off : Nat)
  /-- The reserved length byte `0xFF`. -/
  | reservedLength (off : Nat)
  /-- A long-form length that is not minimal (leading zero byte, or below 128). -/
  | nonMinimalLength (off : Nat)
  /-- The content runs past the end of the enclosing value or of the input. -/
  | lengthPastEnd (off : Nat)
  /-- Primitive content that breaks a DER content rule (`Spec.Der.contentOk`). -/
  | badContent (off : Nat)
  /-- Constructed values nested deeper than `Limits.maxDerDepth`. -/
  | depth (off : Nat)
  /-- A value longer than `Limits.maxDerBytes`. -/
  | tooLarge (off : Nat)
  /-- Bytes after the value where the whole window should be one value. -/
  | trailing (off : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A decoded DER value, in place: the identifier byte, the offset of the identifier byte
(`start`), the offset of the content (`cstart`) and the content length (`len`); a constructed
value also has its children. -/
inductive Node where
  /-- A primitive value. -/
  | prim (id : UInt8) (start cstart len : Nat)
  /-- A constructed value with its children, in order. -/
  | cons (id : UInt8) (start cstart len : Nat) (kids : List Node)
  deriving Inhabited

namespace Node

/-- The identifier byte. -/
def id : Node → UInt8
  | .prim i .. => i
  | .cons i .. => i

/-- The offset of the identifier byte. -/
def start : Node → Nat
  | .prim _ s .. => s
  | .cons _ s .. => s

/-- The offset of the content. -/
def cstart : Node → Nat
  | .prim _ _ c _ => c
  | .cons _ _ c _ _ => c

/-- The content length. -/
def len : Node → Nat
  | .prim _ _ _ l => l
  | .cons _ _ _ l _ => l

/-- The offset just past the value. -/
def stop (n : Node) : Nat := n.cstart + n.len

/-- The children (none for a primitive). -/
def kids : Node → List Node
  | .prim .. => []
  | .cons _ _ _ _ k => k

/-- The content bytes (copied out of the input). -/
def content (bytes : ByteArray) (n : Node) : ByteArray := bytes.extract n.cstart n.stop

/-- The whole encoding, header included (copied out of the input): for the TBSCertificate or
the signed attributes, the bytes a signature covers. -/
def raw (bytes : ByteArray) (n : Node) : ByteArray := bytes.extract n.start n.stop

end Node

/-! ## Reading the window -/

/-- The byte at `i` (0 past the end). -/
def getB (bytes : ByteArray) (i : Nat) : UInt8 := if h : i < bytes.size then bytes[i] else 0

/-- **The window `[i, j)` as the spec sees it**: a list (for the theorems only). -/
def win (bytes : ByteArray) (i j : Nat) : List UInt8 := (bytes.data.toList.drop i).take (j - i)

/-- Left fold over the bytes of `[i, j)` (tail-recursive, no list). -/
def foldB {σ : Type} (f : σ → UInt8 → σ) (s : σ) (bytes : ByteArray) (i j : Nat) : σ :=
  if h : i < j ∧ i < bytes.size then foldB f (f s (bytes[i]'h.2)) bytes (i + 1) j else s
termination_by j - i

/-- The content view of the window `[cs, e)` (see `Spec.Der.View`); equal to the spec's view
of `win bytes cs e` (`byteView_eq`). -/
def byteView (bytes : ByteArray) (cs e : Nat) : View where
  n := e - cs
  get i := if i < e - cs then getB bytes (cs + i) else 0
  digits i j := foldB (fun a b => a && isDigit b) true bytes (cs + i) (min e (cs + i + (j - i)))
  oid _ := (foldB oidStep (true, true) bytes cs e).2

/-- The DER content rules on the window `[cs, e)`. -/
def contentOkB (id : UInt8) (bytes : ByteArray) (cs e : Nat) : Bool :=
  contentOkV id (byteView bytes cs e)

/-- **The length decision** shared by the decoder and its proof: from the first length byte
`b`, the number of bytes available after it, the next byte and the big-endian value of the
next `k` bytes (a thunk), the length and the number of further length bytes; error offsets are
`q`. Mirrors `Spec.Der.readLen` (`readLen_cons`). -/
def lenDecide (q : Nat) (b : UInt8) (avail : Nat) (first : UInt8) (val : Nat → Nat) :
    Except DerError (Nat × Nat) :=
  if b < 0x80 then .ok (b.toNat, 0)
  else if b == 0x80 then .error (.indefiniteLength q)
  else if b == 0xFF then .error (.reservedLength q)
  else if avail < (b &&& 0x7f).toNat then .error (.truncated q)
  else if first == 0 || val (b &&& 0x7f).toNat < 128 then .error (.nonMinimalLength q)
  else .ok (val (b &&& 0x7f).toNat, (b &&& 0x7f).toNat)

/-- **Reads DER length octets** at `q` inside the window ending at `e`: the length and the
position after the length octets. -/
def readLenB (bytes : ByteArray) (q e : Nat) : Except DerError (Nat × Nat) :=
  if q < e then
    (lenDecide q (getB bytes q) (e - (q + 1)) (if 0 < e - (q + 1) then getB bytes (q + 1) else 0)
      (fun k => foldB (fun a b => a * 256 + b.toNat) 0 bytes (q + 1) (min e (q + 1 + k)))).map
      (fun x => (x.1, q + 1 + x.2))
  else .error (.truncated q)

mutual
/-- **Decodes one value** at `p` inside the window ending at `e`, nesting depth at most `d`:
the node and the position after it. -/
def parseNode (bytes : ByteArray) (d p e : Nat) : Except DerError (Node × Nat) :=
  if p < e then
    if tagNum (getB bytes p) == 31 then .error (.highTag p)
    else if !idOk (getB bytes p) then .error (.badTag p)
    else
      match readLenB bytes (p + 1) e with
      | .error err => .error err
      | .ok (len, cs) =>
        if e - cs < len then .error (.lengthPastEnd p)
        else if isCons (getB bytes p) then
          match d with
          | 0 => .error (.depth p)
          | d' + 1 =>
            match parseKids bytes d' cs (cs + len) [] with
            | .error err => .error err
            | .ok kids => .ok (.cons (getB bytes p) p cs len kids, cs + len)
        else if contentOkB (getB bytes p) bytes cs (cs + len) then
          .ok (.prim (getB bytes p) p cs len, cs + len)
        else .error (.badContent p)
  else .error (.truncated p)
termination_by (d, 0, 0)
/-- **Decodes the children** filling `[p, e)`, each with depth at most `d`; `acc` holds the
children so far, reversed (tail-recursive). -/
def parseKids (bytes : ByteArray) (d p e : Nat) (acc : List Node) :
    Except DerError (List Node) :=
  if p < e then
    match parseNode bytes d p e with
    | .error err => .error err
    | .ok (n, q) => if p < q then parseKids bytes d q e (n :: acc) else .error (.truncated p)
  else .ok acc.reverse
termination_by (d, 1, e - p)
end

/-- **Decodes one value** at `p` in the window `[p, e)` (clamped to the input), with the bounds
of `lim`: depth `maxDerDepth`, size `maxDerBytes` (checked from the header first, once the value
is known to fit the window; a value past the end is `lengthPastEnd`). Returns the
node and the position after it; bytes after it are left to the caller (a signature's
`/Contents` is zero-padded after its DER value). -/
def parsePrefixIn (lim : Limits) (bytes : ByteArray) (p e : Nat) : Except DerError (Node × Nat) :=
  match readLenB bytes (p + 1) (min e bytes.size) with
  | .ok (len, cs) =>
    if min e bytes.size - cs < len then parseNode bytes lim.maxDerDepth p (min e bytes.size)
    else if lim.maxDerBytes < cs + len - p then .error (.tooLarge p)
    else parseNode bytes lim.maxDerDepth p (min e bytes.size)
  | .error _ => parseNode bytes lim.maxDerDepth p (min e bytes.size)

/-- **Decodes the window `[p, e)` as exactly one value**; bytes after it are
`DerError.trailing`. -/
def parseIn (lim : Limits) (bytes : ByteArray) (p e : Nat) : Except DerError Node :=
  match parsePrefixIn lim bytes p e with
  | .error err => .error err
  | .ok (n, q) => if q < min e bytes.size then .error (.trailing q) else .ok n

/-- `parsePrefixIn` over the whole input. -/
def parsePrefix (lim : Limits) (bytes : ByteArray) : Except DerError (Node × Nat) :=
  parsePrefixIn lim bytes 0 bytes.size

/-- `parseIn` over the whole input. -/
def parse (lim : Limits) (bytes : ByteArray) : Except DerError Node :=
  parseIn lim bytes 0 bytes.size

/-! ## The re-tag step (RFC 5652 §5.4) -/

/-- **The signed attributes as digested**: a constructed node's encoding with its identifier
byte (the `[0] IMPLICIT` tag `0xA0`) replaced by the universal SET OF tag `0x31`; `none` for a
primitive node. -/
def retagSet (bytes : ByteArray) : Node → Option ByteArray
  | .cons _ s cs len _ => some (ByteArray.mk #[0x31] ++ bytes.extract (s + 1) (cs + len))
  | .prim .. => none

/-! ## Accessors for X.509 and CMS

Callers check the identifier byte first (`Node.id`); these read the content in place. -/

namespace Node

/-- The `i`-th child (`none` past the end or for a primitive). -/
def child? (n : Node) (i : Nat) : Option Node := n.kids[i]?

/-- Whether the identifier is the context-specific tag `[k]` (primitive or constructed). -/
def isCtx (n : Node) (k : Nat) : Bool := n.id &&& 0xDF == (0x80 + k).toUInt8 && k < 31

/-- The content as a big-endian unsigned number (an INTEGER known to be non-negative, e.g. an
RSA modulus or a serial number). Linear in the content length. -/
def natVal (bytes : ByteArray) (n : Node) : Nat :=
  foldB (fun a b => a * 256 + b.toNat) 0 bytes n.cstart n.stop

/-- The content as a two's-complement INTEGER. -/
def intVal (bytes : ByteArray) (n : Node) : Int :=
  if 0 < n.len ∧ 0x80 ≤ getB bytes n.cstart then
    (n.natVal bytes : Int) - ((2 ^ (8 * n.len) : Nat) : Int)
  else n.natVal bytes

/-- A BOOLEAN's value (DER: `FF` is true, `00` false). -/
def boolVal (bytes : ByteArray) (n : Node) : Bool := getB bytes n.cstart == 0xFF

/-- Whether the content equals `expected` byte for byte (compares an OBJECT IDENTIFIER with a
known one in place, without building its arcs). -/
def contentEq (bytes : ByteArray) (n : Node) (expected : ByteArray) : Bool :=
  n.len == expected.size &&
    (foldB (fun (s : Bool × Nat) b => (s.1 && getB expected s.2 == b, s.2 + 1)) (true, 0) bytes
      n.cstart n.stop).1

/-- An OBJECT IDENTIFIER's arcs (for display and diagnostics; match OIDs with `contentEq`).
At most one arc per content byte. -/
def oidArcs (bytes : ByteArray) (n : Node) : List Nat :=
  let r := foldB (fun (s : List Nat × Nat) b =>
      if b < 0x80 then ((s.2 * 128 + (b &&& 0x7f).toNat) :: s.1, 0)
      else (s.1, s.2 * 128 + (b &&& 0x7f).toNat)) ([], 0) bytes n.cstart n.stop
  match r.1.reverse with
  | [] => []
  | a :: rest =>
    if a < 40 then 0 :: a :: rest else if a < 80 then 1 :: (a - 40) :: rest
    else 2 :: (a - 80) :: rest

/-- A BIT STRING's number of unused bits (its first content byte). -/
def bitUnused (bytes : ByteArray) (n : Node) : Nat := (getB bytes n.cstart).toNat

/-- A BIT STRING's bits, without the unused-bits byte (copied out; for a public key or a
signature value). -/
def bitBytes (bytes : ByteArray) (n : Node) : ByteArray := bytes.extract (n.cstart + 1) n.stop

end Node

/-! ## The spec value of a node -/

mutual
/-- **The spec value** a node denotes in `bytes`. -/
def Node.toTlv (bytes : ByteArray) : Node → Tlv
  | .prim id _ cs len => .prim id (win bytes cs (cs + len))
  | .cons id _ _ _ kids => .cons id (Node.toTlvList bytes kids)
/-- The spec values of a list of nodes. -/
def Node.toTlvList (bytes : ByteArray) : List Node → List Tlv
  | [] => []
  | n :: ns => n.toTlv bytes :: Node.toTlvList bytes ns
end

/-! ## Windows as lists -/

/-- The window `[i, j)` has `j - i` bytes inside the input. -/
theorem length_win (bytes : ByteArray) (i j : Nat) (hj : j ≤ bytes.size) :
    (win bytes i j).length = j - i := by
  simp only [win, List.length_take, List.length_drop, Array.length_toList]
  have : bytes.data.size = bytes.size := rfl
  omega

/-- An empty window is the empty list. -/
theorem win_nil (bytes : ByteArray) {i j : Nat} (h : j ≤ i) : win bytes i j = [] := by
  simp [win, show j - i = 0 by omega]

/-- `getB` inside the input is the list element. -/
theorem getB_eq (bytes : ByteArray) {i : Nat} (h : i < bytes.size) :
    getB bytes i = bytes.data.toList[i]'(by simpa using h) := by
  simp only [getB, h, ↓reduceDIte]
  rfl

/-- **Bridging lemma**: a non-empty window is its first byte followed by the rest. -/
theorem win_cons (bytes : ByteArray) {i j : Nat} (h : i < j) (hj : j ≤ bytes.size) :
    win bytes i j = getB bytes i :: win bytes (i + 1) j := by
  have hi : i < bytes.data.toList.length := by
    simp only [Array.length_toList]; exact Nat.lt_of_lt_of_le h hj
  unfold win
  rw [List.drop_eq_getElem_cons hi, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons,
    getB_eq bytes (Nat.lt_of_lt_of_le h hj)]

/-- Dropping from a window. -/
theorem drop_win (bytes : ByteArray) (i j k : Nat) :
    (win bytes i j).drop k = win bytes (i + k) j := by
  simp only [win, List.drop_take, List.drop_drop]
  congr 1; omega

/-- Taking from a window. -/
theorem take_win (bytes : ByteArray) (i j k : Nat) :
    (win bytes i j).take k = win bytes i (min j (i + k)) := by
  simp only [win, List.take_take]
  congr 1; omega

/-- A window splits at any point inside it. -/
theorem win_append (bytes : ByteArray) {i k j : Nat} (h1 : i ≤ k) (h2 : k ≤ j) :
    win bytes i j = win bytes i k ++ win bytes k j := by
  have e1 := List.take_append_drop (k - i) (win bytes i j)
  rw [take_win, drop_win, show min j (i + (k - i)) = k by omega,
    show i + (k - i) = k by omega] at e1
  exact e1.symm

/-- The byte at an index of a window. -/
theorem getD_win (bytes : ByteArray) (i j k : Nat) (hj : j ≤ bytes.size) :
    (win bytes i j).getD k 0 = if k < j - i then getB bytes (i + k) else 0 := by
  split
  · rename_i hk
    have e := drop_win bytes i j k
    rw [win_cons bytes (show i + k < j by omega) hj] at e
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, e]
    rfl
  · rename_i hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_win _ _ _ hj]; omega)]
    rfl

/-- **The byte fold is the list fold** of the window. -/
theorem foldB_eq {σ : Type} (f : σ → UInt8 → σ) (bytes : ByteArray) :
    ∀ (n i j : Nat) (s : σ), j - i = n → j ≤ bytes.size →
      foldB f s bytes i j = (win bytes i j).foldl f s := by
  intro n
  induction n with
  | zero =>
    intro i j s hn hj
    rw [foldB, win_nil bytes (by omega)]
    simp only [show ¬ (i < j ∧ i < bytes.size) by omega, ↓reduceDIte, List.foldl_nil]
  | succ n ih =>
    intro i j s hn hj
    rw [foldB, win_cons bytes (by omega) hj]
    have hc : i < j ∧ i < bytes.size := by omega
    simp only [hc, and_self, ↓reduceDIte, List.foldl_cons]
    rw [ih (i + 1) j _ (by omega) hj, getB_eq bytes hc.2]
    rfl

/-- `foldB` as a list fold, without the length bookkeeping. -/
theorem foldB_win {σ : Type} (f : σ → UInt8 → σ) (s : σ) (bytes : ByteArray) (i j : Nat)
    (hj : j ≤ bytes.size) : foldB f s bytes i j = (win bytes i j).foldl f s :=
  foldB_eq f bytes _ i j s rfl hj

/-- `List.all` as a fold. -/
theorem all_foldl (p : UInt8 → Bool) (l : List UInt8) (a : Bool) :
    l.foldl (fun a b => a && p b) a = (a && l.all p) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, Bool.and_assoc]

/-- **The content view of a window is the spec's view of it.** -/
theorem byteView_eq (bytes : ByteArray) (cs e : Nat) (he : e ≤ bytes.size) :
    byteView bytes cs e = listView (win bytes cs e) := by
  simp only [byteView, listView, View.mk.injEq]
  refine ⟨(length_win _ _ _ he).symm, ?_, ?_, ?_⟩
  · funext i; rw [getD_win _ _ _ _ he]
  · funext i j
    rw [foldB_win _ _ _ _ _ (Nat.le_trans (Nat.min_le_left _ _) he), all_foldl, Bool.true_and,
      drop_win, take_win]
  · funext _; rw [foldB_win _ _ _ _ _ he]

/-- **The content rules agree** on a window. -/
theorem contentOkB_eq (id : UInt8) (bytes : ByteArray) (cs e : Nat) (he : e ≤ bytes.size) :
    contentOkB id bytes cs e = contentOk id (win bytes cs e) := by
  unfold contentOkB contentOk; rw [byteView_eq _ _ _ he]

/-! ## Lengths -/

/-- `Spec.Der.readLen` of a non-empty list through `lenDecide`. -/
theorem readLen_cons (b : UInt8) (r : List UInt8) (q : Nat) :
    readLen (b :: r) = (lenDecide q b r.length (r.getD 0 0)
      (fun k => beNat (r.take k))).toOption.map (fun x => (x.1, r.drop x.2)) := by
  simp only [readLen, lenDecide]
  by_cases h1 : b < 0x80
  · simp [h1, Except.toOption]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (b == 0x80) = true
    · simp [h2]; rfl
    · by_cases h3 : (b == 0xFF) = true
      · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, Bool.or_true]; rfl
      · simp only [h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : r.length < (b &&& 0x7f).toNat
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4, ↓reduceIte]
          split <;> rfl

/-- `lenDecide` consumes no more than is available. -/
theorem lenDecide_le {q : Nat} {b : UInt8} {avail : Nat} {first : UInt8} {val : Nat → Nat}
    {v k : Nat} (h : lenDecide q b avail first val = .ok (v, k)) : k ≤ avail := by
  unfold lenDecide at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega

/-- **`readLenB` agrees with `readLen`**: the same length, and the spec's rest is the window
after the length octets. -/
theorem readLenB_spec (bytes : ByteArray) (q e : Nat) (he : e ≤ bytes.size) :
    (readLenB bytes q e).toOption.map (fun x => (x.1, win bytes x.2 e)) =
      readLen (win bytes q e) := by
  unfold readLenB
  by_cases hq : q < e
  · simp only [hq, ↓reduceIte]
    rw [win_cons bytes hq he, readLen_cons _ _ q, length_win _ _ _ he, getD_win _ _ _ _ he]
    have hv : (fun k => beNat ((win bytes (q + 1) e).take k)) =
        (fun k => foldB (fun a b => a * 256 + b.toNat) 0 bytes (q + 1) (min e (q + 1 + k))) := by
      funext k
      rw [take_win, foldB_win _ _ _ _ _ (Nat.le_trans (Nat.min_le_left _ _) he)]
      rfl
    rw [hv, Nat.add_zero]
    cases lenDecide q (getB bytes q) (e - (q + 1)) (if 0 < e - (q + 1) then getB bytes (q + 1) else 0)
      (fun k => foldB (fun a b => a * 256 + b.toNat) 0 bytes (q + 1) (min e (q + 1 + k))) with
    | error _ => rfl
    | ok x => simp [Except.map, Except.toOption, drop_win]
  · simp only [hq, ↓reduceIte, Except.toOption, Option.map_none]
    rw [win_nil bytes (by omega)]; rfl

/-- `readLenB` moves forward and stays in the window. -/
theorem readLenB_bounds {bytes : ByteArray} {q e v q' : Nat}
    (h : readLenB bytes q e = .ok (v, q')) : q < q' ∧ q' ≤ e := by
  unfold readLenB at h
  split at h
  · cases hd : lenDecide q (getB bytes q) (e - (q + 1))
      (if 0 < e - (q + 1) then getB bytes (q + 1) else 0)
      (fun k => foldB (fun a b => a * 256 + b.toNat) 0 bytes (q + 1) (min e (q + 1 + k))) with
    | error _ => rw [hd] at h; simp [Except.map] at h
    | ok x =>
      rw [hd] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      have := lenDecide_le hd
      omega
  · simp at h

/-! ## The decoder agrees with the spec -/

/-- `toTlvList` is `List.map`. -/
theorem toTlvList_eq_map (bytes : ByteArray) (ns : List Node) :
    Node.toTlvList bytes ns = ns.map (Node.toTlv bytes) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.toTlvList, ih]

/-- An identifier with tag number 31 is not supported. -/
theorem idOk_of_tagNum : ∀ id : UInt8, tagNum id = 31 → idOk id = false := by decide

/-- An unsupported identifier never decodes. -/
theorem decode_badId (d : Nat) (id : UInt8) (w : List UInt8) (h : idOk id = false) :
    decode d (id :: w) = none := by
  unfold decode
  split
  · rfl
  · rename_i id' c rest hs
    have hid : id' = id := by
      simp only [splitTlv] at hs
      split at hs
      · simp at hs
      · split at hs
        · simp at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1.symm
    subst hid
    cases d <;> simp [Spec.Der.build_zero, Spec.Der.build_succ, h]

/-- The facts a successful `parseNode` leaves: its header was read by `readLenB`, and the node's
span is `[p, q)` inside the window. -/
theorem parseNode_shape {bytes : ByteArray} {d p e q : Nat} {n : Node}
    (h : parseNode bytes d p e = .ok (n, q)) :
    readLenB bytes (p + 1) e = .ok (n.len, n.cstart) ∧ q = n.stop ∧ n.start = p ∧ p < q ∧
      q ≤ e := by
  rw [parseNode] at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i len cs hr
          have hb := readLenB_bounds hr
          split at h
          · simp at h
          · rename_i hlen
            split at h
            · split at h
              · simp at h
              · split at h
                · simp at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp only [Node.len, Node.cstart, Node.stop, Node.start]
                  exact ⟨hr, trivial, trivial, by omega, by omega⟩
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [Node.len, Node.cstart, Node.stop, Node.start]
                exact ⟨hr, trivial, trivial, by omega, by omega⟩
              · simp at h
  · simp at h

/-- **The sibling loop agrees with the spec's split-then-build**, given the agreement of single
values at the same depth. -/
theorem parseKids_spec (bytes : ByteArray) (d : Nat)
    (hnode : ∀ p e, e ≤ bytes.size →
      (parseNode bytes d p e).toOption.map (fun r => (r.1.toTlv bytes, win bytes r.2 e)) =
        decode d (win bytes p e)) :
    ∀ (n p e : Nat) (acc : List Node), e - p ≤ n → e ≤ bytes.size →
      (parseKids bytes d p e acc).toOption.map (Node.toTlvList bytes) =
        (splitAll (win bytes p e)).bind
          (fun xs => (xs.mapM fun x => build d x.1 x.2).map
            (Node.toTlvList bytes acc.reverse ++ ·)) := by
  intro n
  induction n with
  | zero =>
    intro p e acc hn he
    rw [parseKids, win_nil bytes (by omega), Spec.Der.splitAll_nil]
    simp [show ¬ p < e by omega, Except.toOption]
  | succ n ih =>
    intro p e acc hn he
    rw [parseKids]
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hn' := hnode p e he
      have hne : win bytes p e ≠ [] := by rw [win_cons bytes hp he]; simp
      cases hs : splitTlv (win bytes p e) with
      | none =>
        rw [Spec.Der.splitAll_of_none hne hs]
        have hd : decode d (win bytes p e) = none := by unfold decode; rw [hs]
        rw [hd] at hn'
        cases hpn : parseNode bytes d p e with
        | error _ => rfl
        | ok r => rw [hpn] at hn'; simp [Except.toOption] at hn'
      | some r =>
        obtain ⟨id, c, rest⟩ := r
        rw [Spec.Der.splitAll_of_some hs]
        have hd : decode d (win bytes p e) = (build d id c).map (·, rest) := by
          unfold decode; rw [hs]
        rw [hd] at hn'
        cases hb : build d id c with
        | none =>
          rw [hb] at hn'
          cases hpn : parseNode bytes d p e with
          | error _ =>
            simp only [Except.toOption, Option.map_none]
            cases splitAll rest <;> simp [List.mapM_cons, hb]
          | ok r => rw [hpn] at hn'; simp [Except.toOption] at hn'
        | some t =>
          rw [hb] at hn'
          cases hpn : parseNode bytes d p e with
          | error _ => rw [hpn] at hn'; simp [Except.toOption] at hn'
          | ok r =>
            obtain ⟨nd, q⟩ := r
            rw [hpn] at hn'
            simp only [Except.toOption, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at hn'
            obtain ⟨ht, hrest⟩ := hn'
            obtain ⟨_, _, _, hpq, hqe⟩ := parseNode_shape hpn
            simp only [hpq, ↓reduceIte]
            rw [ih q e (nd :: acc) (by omega) he, hrest]
            cases splitAll rest with
            | none => rfl
            | some ys =>
              simp only [Option.map_some, Option.bind_some, List.mapM_cons, hb]
              cases splitAll_mapM : ys.mapM (fun x => build d x.1 x.2) with
              | none => simp
              | some us =>
                simp [toTlvList_eq_map, ht]
    · rw [win_nil bytes (by omega), Spec.Der.splitAll_nil]
      simp [hp, Except.toOption]

/-- One level of `parseNode_spec`, given the sibling-loop agreement one level down. -/
theorem parseNode_spec_step (bytes : ByteArray) (d p e : Nat) (he : e ≤ bytes.size)
    (hkids : ∀ d', d = d' + 1 → ∀ (n p e : Nat) (acc : List Node), e - p ≤ n → e ≤ bytes.size →
      (parseKids bytes d' p e acc).toOption.map (Node.toTlvList bytes) =
        (splitAll (win bytes p e)).bind
          (fun xs => (xs.mapM fun x => build d' x.1 x.2).map
            (Node.toTlvList bytes acc.reverse ++ ·))) :
    (parseNode bytes d p e).toOption.map (fun r => (r.1.toTlv bytes, win bytes r.2 e)) =
      decode d (win bytes p e) := by
  rw [parseNode]
  by_cases hp : p < e
  · simp only [hp, ↓reduceIte]
    rw [win_cons bytes hp he]
    by_cases ht : (tagNum (getB bytes p) == 31) = true
    · simp only [ht, ↓reduceIte]
      rw [decode_badId _ _ _ (idOk_of_tagNum _ (by simpa using ht))]; rfl
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : idOk (getB bytes p) = false
      · simp only [hi, Bool.not_false, ↓reduceIte]; rw [decode_badId _ _ _ hi]; rfl
      · have hi' : idOk (getB bytes p) = true := by simpa using hi
        simp only [hi', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrl := readLenB_spec bytes (p + 1) e he
        unfold decode
        simp only [splitTlv]
        cases hr : readLenB bytes (p + 1) e with
        | error _ =>
          rw [hr] at hrl; simp only [Except.toOption, Option.map_none] at hrl
          rw [← hrl]; rfl
        | ok x =>
          obtain ⟨len, cs⟩ := x
          rw [hr] at hrl; simp only [Except.toOption, Option.map_some] at hrl
          rw [← hrl]
          obtain ⟨hb1, hb2⟩ := readLenB_bounds hr
          simp only [length_win _ _ _ he]
          by_cases hl : e - cs < len
          · simp [hl, Except.toOption]
          · simp only [hl, ↓reduceIte, take_win, drop_win,
              show min e (cs + len) = cs + len by omega]
            by_cases hc : isCons (getB bytes p) = true
            · simp only [hc, ↓reduceIte]
              cases d with
              | zero => simp [Except.toOption, Spec.Der.build_zero, hi', hc]
              | succ d' =>
                have hk := hkids d' rfl _ cs (cs + len) [] (Nat.le_refl _) (by omega)
                rw [Spec.Der.build_succ]
                simp only [hi', hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [List.reverse_nil, Node.toTlvList, List.nil_append] at hk
                cases hpk : parseKids bytes d' cs (cs + len) [] with
                | error _ =>
                  rw [hpk] at hk
                  simp only [Except.toOption, Option.map_none] at hk
                  cases hs : splitAll (win bytes cs (cs + len)) with
                  | none => rfl
                  | some xs =>
                    rw [hs] at hk
                    simp only [Option.bind_some] at hk
                    simp only
                    cases hm : xs.mapM (fun x => build d' x.1 x.2) with
                    | none => rfl
                    | some _ => rw [hm] at hk; simp at hk
                | ok kids =>
                  rw [hpk] at hk
                  simp only [Except.toOption, Option.map_some] at hk
                  simp only [Except.toOption, Option.map_some, Node.toTlv]
                  cases hs : splitAll (win bytes cs (cs + len)) with
                  | none => rw [hs] at hk; simp at hk
                  | some xs =>
                    rw [hs] at hk
                    simp only [Option.bind_some] at hk
                    simp only
                    cases hm : xs.mapM (fun x => build d' x.1 x.2) with
                    | none => rw [hm] at hk; simp at hk
                    | some us =>
                      rw [hm] at hk
                      simp only [Option.map_some, Option.some.injEq] at hk
                      simp [hk]
            · have hc' : isCons (getB bytes p) = false := by simpa using hc
              simp only [hc', Bool.false_eq_true, ↓reduceIte]
              rw [Spec.Der.build_prim _ _ _ hc', contentOkB_eq _ _ _ _ (by omega)]
              cases contentOk (getB bytes p) (win bytes cs (cs + len)) <;>
                simp [Except.toOption, hi', Node.toTlv]
  · simp only [hp, ↓reduceIte, Except.toOption, Option.map_none]
    rw [win_nil bytes (by omega)]; rfl

/-- **One value: the decoder agrees with the spec.** On the window `[p, e)`, `parseNode` at
depth `d` succeeds exactly when `Spec.Der.decode d` does, with the same value, and the spec's
rest is the window after the node. -/
theorem parseNode_spec (bytes : ByteArray) : ∀ (d p e : Nat), e ≤ bytes.size →
    (parseNode bytes d p e).toOption.map (fun r => (r.1.toTlv bytes, win bytes r.2 e)) =
      decode d (win bytes p e) := by
  intro d
  induction d with
  | zero => exact fun p e he => parseNode_spec_step bytes 0 p e he (fun _ h => absurd h (by omega))
  | succ d ih =>
    exact fun p e he => parseNode_spec_step bytes (d + 1) p e he (fun d' hd' => by
      cases hd'; exact parseKids_spec bytes d ih)
/-- A successful `parsePrefixIn` is a successful `parseNode` on the clamped window. -/
theorem parsePrefixIn_node {lim : Limits} {bytes : ByteArray} {p e : Nat} {r : Node × Nat}
    (h : parsePrefixIn lim bytes p e = .ok r) :
    parseNode bytes lim.maxDerDepth p (min e bytes.size) = .ok r := by
  unfold parsePrefixIn at h
  split at h
  · split at h
    · exact h
    · split at h
      · simp at h
      · exact h
  · exact h

/-- **Equivalence, one value with the rest reported** (Plan.md §5.1 step 3): on a window
`[p, e)` inside the input, `parsePrefixIn` succeeds exactly when
`Spec.Der.decodeBounded maxDerDepth maxDerBytes` does, with the same value
(`Node.toTlv`), and the spec's rest is the window after the returned position. -/
theorem parsePrefixIn_spec (lim : Limits) (bytes : ByteArray) (p e : Nat)
    (he : e ≤ bytes.size) :
    (parsePrefixIn lim bytes p e).toOption.map (fun r => (r.1.toTlv bytes, win bytes r.2 e)) =
      decodeBounded lim.maxDerDepth lim.maxDerBytes (win bytes p e) := by
  have hmin : min e bytes.size = e := Nat.min_eq_left he
  have hn := parseNode_spec bytes lim.maxDerDepth p e he
  unfold decodeBounded
  -- the facts a successful node decode gives about the encoded length
  have hlen : ∀ nd q, parseNode bytes lim.maxDerDepth p e = .ok (nd, q) →
      (encode (nd.toTlv bytes)).length = q - p ∧
      decode lim.maxDerDepth (win bytes p e) = some (nd.toTlv bytes, win bytes q e) := by
    intro nd q hpn
    rw [hpn] at hn
    simp only [Except.toOption, Option.map_some] at hn
    obtain ⟨_, _, _, hpq, hqe⟩ := parseNode_shape hpn
    obtain ⟨h1, _, _⟩ := Spec.Der.encode_decode hn.symm
    rw [win_append bytes (Nat.le_of_lt hpq) hqe] at h1
    have h2 := List.append_cancel_right h1
    refine ⟨?_, hn.symm⟩
    rw [← h2, length_win _ _ _ (Nat.le_trans hqe he)]
  unfold parsePrefixIn
  rw [hmin]
  cases hr : readLenB bytes (p + 1) e with
  | error _ =>
    cases hpn : parseNode bytes lim.maxDerDepth p e with
    | error _ =>
      rw [hpn] at hn; simp only [Except.toOption, Option.map_none] at hn
      rw [← hn]; rfl
    | ok r =>
      obtain ⟨_, _⟩ := r
      have := (parseNode_shape hpn).1; rw [hr] at this; simp at this
  | ok x =>
    obtain ⟨len, cs⟩ := x
    simp only
    cases hpn : parseNode bytes lim.maxDerDepth p e with
    | error _ =>
      rw [hpn] at hn; simp only [Except.toOption, Option.map_none] at hn
      rw [← hn]
      split
      · rfl
      · split <;> rfl
    | ok r =>
      obtain ⟨nd, q⟩ := r
      obtain ⟨l1, l2⟩ := hlen nd q hpn
      obtain ⟨s1, s2, _, _, hqe⟩ := parseNode_shape hpn
      rw [hr] at s1
      simp only [Except.ok.injEq, Prod.mk.injEq] at s1
      obtain ⟨rfl, rfl⟩ := s1
      rw [l2]
      simp only [Node.stop] at s2
      simp only [l1, s2, show ¬ (e - nd.cstart < nd.len) by omega, ↓reduceIte]
      by_cases hm : lim.maxDerBytes < nd.cstart + nd.len - p
      · simp [hm, Except.toOption, show ¬ (nd.cstart + nd.len - p ≤ lim.maxDerBytes) by omega]
      · simp [hm, Except.toOption, show nd.cstart + nd.len - p ≤ lim.maxDerBytes by omega]

/-- **Equivalence, the whole window as one value**: on a window `[p, e)` inside the input,
`parseIn` succeeds exactly when `Spec.Der.decodeExact maxDerDepth maxDerBytes` does, with the
same value. -/
theorem parseIn_spec (lim : Limits) (bytes : ByteArray) (p e : Nat) (he : e ≤ bytes.size) :
    (parseIn lim bytes p e).toOption.map (Node.toTlv bytes) =
      decodeExact lim.maxDerDepth lim.maxDerBytes (win bytes p e) := by
  have hmin : min e bytes.size = e := Nat.min_eq_left he
  have hs := parsePrefixIn_spec lim bytes p e he
  unfold parseIn decodeExact
  cases hpp : parsePrefixIn lim bytes p e with
  | error _ =>
    rw [hpp] at hs; simp only [Except.toOption, Option.map_none] at hs
    rw [← hs]; rfl
  | ok r =>
    obtain ⟨nd, q⟩ := r
    rw [hpp] at hs; simp only [Except.toOption, Option.map_some] at hs
    rw [← hs, hmin]
    obtain ⟨_, _, _, _, hqe⟩ := parseNode_shape (parsePrefixIn_node hpp)
    by_cases hq : q < e
    · rw [win_cons bytes hq he]; simp [hq, Except.toOption]
    · rw [win_nil bytes (by omega)]; simp [hq, Except.toOption]

/-- **Strict prefix**: when one value parses from `p` but stops before the end of the window,
`parseIn` reports the trailing bytes at their offset. -/
theorem parseIn_trailing {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (h : parsePrefixIn lim bytes p e = .ok (n, q)) (hq : q < min e bytes.size) :
    parseIn lim bytes p e = .error (.trailing q) := by
  simp [parseIn, h, hq]

/-- When the value fills the window, `parseIn` returns it. -/
theorem parseIn_of_prefix {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (h : parsePrefixIn lim bytes p e = .ok (n, q)) (hq : min e bytes.size ≤ q) :
    parseIn lim bytes p e = .ok n := by
  simp [parseIn, h, show ¬ q < min e bytes.size by omega]

/-- **The span of a decoded value**: the bytes `[p, q)` that `parsePrefixIn` consumed are the
canonical encoding of the decoded value, which is well-formed, within the depth and size
bounds, and the node records that span. -/
theorem parsePrefixIn_span {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (he : e ≤ bytes.size) (h : parsePrefixIn lim bytes p e = .ok (n, q)) :
    win bytes p q = encode (n.toTlv bytes) ∧ Spec.Der.wf (n.toTlv bytes) = true ∧
      Spec.Der.depth (n.toTlv bytes) ≤ lim.maxDerDepth ∧
      (encode (n.toTlv bytes)).length ≤ lim.maxDerBytes ∧
      n.start = p ∧ n.stop = q ∧ p < q ∧ q ≤ e := by
  have hs := parsePrefixIn_spec lim bytes p e he
  rw [h] at hs
  simp only [Except.toOption, Option.map_some] at hs
  have hpn := parsePrefixIn_node h
  rw [Nat.min_eq_left he] at hpn
  obtain ⟨_, s2, s3, hpq, hqe⟩ := parseNode_shape hpn
  unfold decodeBounded at hs
  cases hd : decode lim.maxDerDepth (win bytes p e) with
  | none => rw [hd] at hs; simp at hs
  | some r =>
    obtain ⟨t, rest⟩ := r
    rw [hd] at hs
    by_cases hm : (encode t).length ≤ lim.maxDerBytes
    · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨d1, d2, d3⟩ := Spec.Der.encode_decode hd
      rw [win_append bytes (Nat.le_of_lt hpq) hqe] at d1
      exact ⟨List.append_cancel_right d1, d2, d3, hm, s3, s2.symm, hpq, hqe⟩
    · simp [hm] at hs

/-- **The size bound**: a value `parsePrefixIn` accepts spans at most `maxDerBytes` bytes. -/
theorem parsePrefixIn_size {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (he : e ≤ bytes.size) (h : parsePrefixIn lim bytes p e = .ok (n, q)) :
    q - p ≤ lim.maxDerBytes := by
  obtain ⟨sp, _, _, sm, _, _, _, hqe⟩ := parsePrefixIn_span he h
  have := length_win bytes p q (Nat.le_trans hqe he)
  rw [sp] at this
  omega

/-- The bytes of an extracted range are the window. -/
theorem extract_toList (bytes : ByteArray) (a b : Nat) :
    (bytes.extract a b).data.toList = win bytes a b := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **The re-tag step and its round trip** (RFC 5652 §5.4): for a constructed value that
`parsePrefixIn` decoded (the `[0] IMPLICIT` signed attributes), `retagSet` gives exactly the
canonical encoding of the value re-tagged as a universal SET (`Spec.Der.retag`), and those bytes
decode back to the re-tagged value with nothing left over. -/
theorem retagSet_spec {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    {out : ByteArray} (he : e ≤ bytes.size) (h : parsePrefixIn lim bytes p e = .ok (n, q))
    (hr : retagSet bytes n = some out) :
    out.data.toList = encode (retag (n.toTlv bytes)) ∧
      decode lim.maxDerDepth out.data.toList = some (retag (n.toTlv bytes), []) := by
  obtain ⟨sp, swf, sd, _, sst, sstop, hpq, hqe⟩ := parsePrefixIn_span he h
  cases n with
  | prim => simp [retagSet] at hr
  | cons id s cs len kids =>
    simp only [retagSet, Option.some.injEq] at hr
    subst hr
    simp only [Node.start] at sst
    simp only [Node.stop, Node.cstart, Node.len] at sstop
    subst sst; subst sstop
    have hq : s + 1 ≤ cs + len := hpq
    have he' : cs + len ≤ bytes.size := Nat.le_trans hqe he
    have hdata : (ByteArray.mk #[0x31] ++ bytes.extract (s + 1) (cs + len)).data.toList =
        0x31 :: win bytes (s + 1) (cs + len) := by
      rw [ByteArray.data_append, Array.toList_append, extract_toList]
      rfl
    have henc : encode (retag (Node.toTlv bytes (.cons id s cs len kids))) =
        0x31 :: win bytes (s + 1) (cs + len) := by
      simp only [Node.toTlv]
      rw [Spec.Der.encode_retag, ← (show Node.toTlv bytes (.cons id s cs len kids) =
        .cons id (Node.toTlvList bytes kids) from rfl), ← sp, win_cons bytes hpq he']
      rfl
    rw [hdata, henc]
    refine ⟨rfl, ?_⟩
    rw [← henc]
    have := Spec.Der.decode_encode_retag _ lim.maxDerDepth [] swf sd
    rwa [List.append_nil] at this
/-! ## Every node records its encoding -/

mutual
/-- **A node and all its descendants record their encodings**: the bytes `[start, stop)` of
each are the canonical encoding of the value it denotes. -/
def Node.Spanned (bytes : ByteArray) : Node → Prop
  | .prim id s cs len => win bytes s (cs + len) = encode (Node.toTlv bytes (.prim id s cs len))
  | .cons id s cs len kids =>
    win bytes s (cs + len) = encode (Node.toTlv bytes (.cons id s cs len kids)) ∧
      Node.SpannedList bytes kids
/-- Every node of a list is `Spanned`. -/
def Node.SpannedList (bytes : ByteArray) : List Node → Prop
  | [] => True
  | n :: ns => Node.Spanned bytes n ∧ Node.SpannedList bytes ns
end

/-- `SpannedList` is "every element is `Spanned`". -/
theorem spannedList_iff (bytes : ByteArray) (ns : List Node) :
    Node.SpannedList bytes ns ↔ ∀ n ∈ ns, Node.Spanned bytes n := by
  induction ns with
  | nil => simp [Node.SpannedList]
  | cons n ns ih => simp [Node.SpannedList, ih]

/-- A successful `parseNode` consumed exactly the encoding of its value. -/
theorem parseNode_span {bytes : ByteArray} {d p e q : Nat} {n : Node} (he : e ≤ bytes.size)
    (h : parseNode bytes d p e = .ok (n, q)) : win bytes p q = encode (n.toTlv bytes) := by
  have hn := parseNode_spec bytes d p e he
  rw [h] at hn
  simp only [Except.toOption, Option.map_some] at hn
  obtain ⟨_, _, _, hpq, hqe⟩ := parseNode_shape h
  obtain ⟨h1, _, _⟩ := Spec.Der.encode_decode hn.symm
  rw [win_append bytes (Nat.le_of_lt hpq) hqe] at h1
  exact List.append_cancel_right h1

/-- The sibling loop returns `Spanned` nodes when single decodes do. -/
theorem parseKids_spanned (bytes : ByteArray) (d : Nat)
    (hnode : ∀ p e q n, e ≤ bytes.size → parseNode bytes d p e = .ok (n, q) →
      Node.Spanned bytes n) :
    ∀ (m p e : Nat) (acc ks : List Node), e - p ≤ m → e ≤ bytes.size →
      (∀ k ∈ acc, Node.Spanned bytes k) → parseKids bytes d p e acc = .ok ks →
      ∀ k ∈ ks, Node.Spanned bytes k := by
  intro m
  induction m with
  | zero =>
    intro p e acc ks hm he hacc h
    rw [parseKids] at h
    simp only [show ¬ p < e by omega, ↓reduceIte, Except.ok.injEq] at h
    subst h
    intro k hk; exact hacc k (List.mem_reverse.mp hk)
  | succ m ih =>
    intro p e acc ks hm he hacc h
    rw [parseKids] at h
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i nd q hpn
        obtain ⟨_, _, _, hpq, hqe⟩ := parseNode_shape hpn
        simp only [hpq, ↓reduceIte] at h
        refine ih q e (nd :: acc) ks (by omega) he ?_ h
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hnode p e q _ he hpn
        · exact hacc k hk
    · simp only [hp, ↓reduceIte, Except.ok.injEq] at h
      subst h
      intro k hk; exact hacc k (List.mem_reverse.mp hk)

/-- **Every node `parseNode` returns, and all its descendants, record their encodings.** -/
theorem parseNode_spanned (bytes : ByteArray) : ∀ (d p e q : Nat) (n : Node), e ≤ bytes.size →
    parseNode bytes d p e = .ok (n, q) → Node.Spanned bytes n := by
  intro d
  induction d with
  | zero =>
    intro p e q n he h
    have hsp := parseNode_span he h
    obtain ⟨_, hq, hs, _, _⟩ := parseNode_shape h
    rw [parseNode] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact hsp
                · simp at h
    · simp at h
  | succ d ih =>
    intro p e q n he h
    have hsp := parseNode_span he h
    rw [parseNode] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i len cs hr
            have hb := readLenB_bounds hr
            split at h
            · simp at h
            · split at h
              · split at h
                · simp at h
                · rename_i _ d' hd'
                  have hdd : d' = d := by omega
                  subst hdd
                  split at h
                  · simp at h
                  · rename_i kids hk
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    refine ⟨hsp, ?_⟩
                    rw [spannedList_iff]
                    exact parseKids_spanned bytes d' (fun p e q n he h => ih p e q n he h) _ cs
                      (cs + len) [] kids (Nat.le_refl _) (by omega) (by simp) hk
              · split at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact hsp
                · simp at h
    · simp at h

/-- **Every node of a decoded tree records its encoding** (`Node.Spanned`): for the
TBSCertificate inside a certificate, or the signed attributes inside a `SignerInfo`, the bytes
`[start, stop)` are exactly the canonical encoding of that value. -/
theorem parsePrefixIn_spanned {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (he : e ≤ bytes.size) (h : parsePrefixIn lim bytes p e = .ok (n, q)) :
    Node.Spanned bytes n := by
  have hpn := parsePrefixIn_node h
  rw [Nat.min_eq_left he] at hpn
  exact parseNode_spanned bytes _ p e q n he hpn

/-! ## The accessors agree with the typed-value spec (task 14.16) -/

open SafePdf.Spec.Der (decInt decOid decBool decBits Value)

/-- Past the end of the input a window is empty. -/
theorem win_past (bytes : ByteArray) {i j : Nat} (h : bytes.size ≤ i) : win bytes i j = [] := by
  simp only [win]
  rw [List.drop_eq_nil_of_le (by simpa using h)]
  simp

/-- A window with a first byte inside the input, whatever its end. -/
theorem win_cons' (bytes : ByteArray) {i j : Nat} (h : i < j) (hi : i < bytes.size) :
    win bytes i j = getB bytes i :: win bytes (i + 1) j := by
  have hi' : i < bytes.data.toList.length := by simpa using hi
  unfold win
  rw [List.drop_eq_getElem_cons hi', show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons,
    getB_eq bytes hi]

/-- **The byte fold is the list fold** of the window, with no bound on the window's end (both
stop at the end of the input). -/
theorem foldB_win_all {σ : Type} (f : σ → UInt8 → σ) (bytes : ByteArray) :
    ∀ (n i j : Nat) (s : σ), j - i = n → foldB f s bytes i j = (win bytes i j).foldl f s := by
  intro n
  induction n with
  | zero =>
    intro i j s hn
    rw [foldB, win_nil bytes (by omega)]
    simp only [show ¬ (i < j ∧ i < bytes.size) by omega, ↓reduceDIte, List.foldl_nil]
  | succ n ih =>
    intro i j s hn
    rw [foldB]
    by_cases hi : i < bytes.size
    · have hc : i < j ∧ i < bytes.size := ⟨by omega, hi⟩
      rw [win_cons' bytes hc.1 hi]
      simp only [hc, and_self, ↓reduceDIte, List.foldl_cons]
      rw [ih (i + 1) j _ (by omega), getB_eq bytes hi]
      rfl
    · rw [win_past bytes (by omega)]
      simp [hi]

/-- `getB` at the start of a non-empty window is its first byte. -/
theorem getB_win0 (bytes : ByteArray) {i j : Nat} (h : i < j) (hj : j ≤ bytes.size) :
    getB bytes i = (win bytes i j).getD 0 0 := by
  rw [getD_win _ _ _ _ hj]; simp [show 0 < j - i by omega]

/-- `2 ^ (8 · k) = 256 ^ k`. -/
theorem two_pow_eight_mul (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

namespace Node

/-- **`natVal` is the big-endian value of the content bytes** (`Spec.Der.beNat`). -/
theorem natVal_eq (bytes : ByteArray) (n : Node) :
    n.natVal bytes = beNat (win bytes n.cstart n.stop) := by
  unfold natVal
  rw [foldB_win_all _ bytes _ _ _ _ rfl]
  rfl

/-- **`intVal` is the INTEGER decoder** of the content bytes (`Spec.Der.decInt`), for a node
inside the input. -/
theorem intVal_eq (bytes : ByteArray) (n : Node) (h : n.stop ≤ bytes.size) :
    n.intVal bytes = decInt (win bytes n.cstart n.stop) := by
  unfold intVal decInt
  rw [← natVal_eq, length_win _ _ _ h, getD_win _ _ _ _ h, two_pow_eight_mul]
  simp only [stop, Nat.add_sub_cancel_left, Nat.add_zero]
  by_cases hl : 0 < n.len
  · simp [hl]
  · have : ¬ (0x80 : UInt8) ≤ 0 := by decide
    simp [hl, this]

/-- **`boolVal` is the BOOLEAN decoder** of the content bytes (`Spec.Der.decBool`), for a
non-empty node inside the input. -/
theorem boolVal_eq (bytes : ByteArray) (n : Node) (h0 : 0 < n.len) (h : n.stop ≤ bytes.size) :
    n.boolVal bytes = decBool (win bytes n.cstart n.stop) := by
  unfold boolVal decBool
  rw [getB_win0 bytes (by unfold stop; omega) h]

/-- **`oidArcs` is the OBJECT IDENTIFIER decoder** of the content bytes
(`Spec.Der.decOid`). -/
theorem oidArcs_eq (bytes : ByteArray) (n : Node) :
    n.oidArcs bytes = decOid (win bytes n.cstart n.stop) := by
  unfold oidArcs decOid Spec.Der.subIds
  rw [foldB_win_all _ bytes _ _ _ _ rfl]
  rfl

/-- **`bitBytes` is the bytes of the BIT STRING decoder** of the content bytes
(`Spec.Der.decBits`). -/
theorem bitBytes_eq (bytes : ByteArray) (n : Node) :
    (n.bitBytes bytes).data.toList = (decBits (win bytes n.cstart n.stop)).2 := by
  unfold bitBytes
  rw [extract_toList, ← drop_win]
  cases win bytes n.cstart n.stop <;> rfl

/-- **`bitUnused` is the unused-bit count of the BIT STRING decoder** of the content bytes,
for a non-empty node inside the input. -/
theorem bitUnused_eq (bytes : ByteArray) (n : Node) (h0 : 0 < n.len) (h : n.stop ≤ bytes.size) :
    n.bitUnused bytes = (decBits (win bytes n.cstart n.stop)).1 := by
  unfold bitUnused
  rw [getB_win0 bytes (by unfold stop; omega) h]
  cases win bytes n.cstart n.stop <;> rfl

/-- The comparison fold of `contentEq` over a list: the flag stays true exactly while the
list matches `expected` from index `k`. -/
theorem foldl_contentEq (expected : ByteArray) : ∀ (w : List UInt8) (a : Bool) (k : Nat),
    k + w.length ≤ expected.size →
    w.foldl (fun (s : Bool × Nat) b => (s.1 && getB expected s.2 == b, s.2 + 1)) (a, k) =
      (a && w == win expected k (k + w.length), k + w.length)
  | [], a, k, _ => by
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    rw [win_nil expected (Nat.le_refl k)]; simp
  | b :: w, a, k, h => by
    simp only [List.length_cons] at h
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_contentEq expected w _ (k + 1) (by omega),
      win_cons expected (show k < k + (w.length + 1) by omega) (by omega)]
    simp only [show k + 1 + w.length = k + (w.length + 1) by omega, List.cons_beq_cons,
      Bool.and_assoc]
    congr 2
    rw [show (getB expected k == b) = (b == getB expected k) from by
      cases hq : (b == getB expected k)
      · simp only [beq_eq_false_iff_ne, ne_eq] at hq ⊢; exact fun e => hq e.symm
      · simp only [beq_iff_eq] at hq ⊢; exact hq.symm]

/-- The window of the whole input is its byte list. -/
theorem win_all (bytes : ByteArray) : win bytes 0 bytes.size = bytes.data.toList := by
  unfold win
  simp only [List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (by simp)

/-- **`contentEq` is equality of the content bytes** with `expected`, for a node inside the
input (so OBJECT IDENTIFIERs compared in place are compared by their content). -/
theorem contentEq_eq (bytes : ByteArray) (n : Node) (expected : ByteArray)
    (h : n.stop ≤ bytes.size) :
    n.contentEq bytes expected = (win bytes n.cstart n.stop == expected.data.toList) := by
  unfold contentEq
  have hl : (win bytes n.cstart n.stop).length = n.len := by
    rw [length_win _ _ _ h]; simp [stop]
  rw [foldB_win_all _ bytes _ _ _ _ rfl]
  by_cases he : n.len = expected.size
  · rw [foldl_contentEq expected _ true 0 (by rw [hl]; omega)]
    simp only [he, beq_self_eq_true, Bool.true_and, Nat.zero_add]
    rw [hl, he, win_all]
  · have hf : (n.len == expected.size) = false := by simp [he]
    rw [hf, Bool.false_and]
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg List.length heq
    simp only [hl, Array.length_toList] at this
    exact he this

end Node

/-! ### Every node of a decoded tree lies inside the input -/

mutual
/-- **A node and all its descendants end by `e`** (`stop ≤ e`), the hypothesis of the
accessor equations above. -/
def Node.InBounds (e : Nat) : Node → Prop
  | .prim _ _ cs len => cs + len ≤ e
  | .cons _ _ cs len kids => cs + len ≤ e ∧ Node.InBoundsList e kids
/-- Every node of a list is `InBounds`. -/
def Node.InBoundsList (e : Nat) : List Node → Prop
  | [] => True
  | n :: ns => Node.InBounds e n ∧ Node.InBoundsList e ns
end

/-- `InBoundsList` is "every element is `InBounds`". -/
theorem inBoundsList_iff (e : Nat) (ns : List Node) :
    Node.InBoundsList e ns ↔ ∀ n ∈ ns, Node.InBounds e n := by
  induction ns with
  | nil => simp [Node.InBoundsList]
  | cons n ns ih => simp [Node.InBoundsList, ih]

/-- An `InBounds` node ends by `e`. -/
theorem Node.InBounds.stop_le {e : Nat} {n : Node} (h : n.InBounds e) : n.stop ≤ e := by
  cases n with
  | prim => exact h
  | cons => exact h.1

/-- The children of an `InBounds` node are `InBounds`. -/
theorem Node.InBounds.child {e : Nat} {n k : Node} {i : Nat} (h : n.InBounds e)
    (hk : n.child? i = some k) : k.InBounds e := by
  cases n with
  | prim => simp [Node.child?, Node.kids] at hk
  | cons id s cs len kids =>
    simp only [Node.child?, Node.kids] at hk
    exact (inBoundsList_iff e kids).mp h.2 k (List.mem_of_getElem? hk)

/-- What a successful `parseNode` returning a constructed node did: it had depth to spare,
decoded the children filling the content, and the content ends inside the window. -/
theorem parseNode_cons {bytes : ByteArray} {d p e q : Nat} {id : UInt8} {s cs len : Nat}
    {kids : List Node} (h : parseNode bytes d p e = .ok (.cons id s cs len kids, q)) :
    ∃ d', d = d' + 1 ∧ parseKids bytes d' cs (cs + len) [] = .ok kids ∧ cs + len ≤ e := by
  rw [parseNode] at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i len' cs' hr
          have hb := readLenB_bounds hr
          split at h
          · simp at h
          · split at h
            · split at h
              · simp at h
              · rename_i d' hd'
                split at h
                · simp at h
                · rename_i kids' hk
                  simp only [Except.ok.injEq, Prod.mk.injEq, Node.cons.injEq] at h
                  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
                  exact ⟨_, by omega, hk, by omega⟩
            · split at h
              · simp at h
              · simp at h
  · simp at h

/-- The sibling loop returns `InBounds` nodes when single decodes do. -/
theorem parseKids_inBounds (bytes : ByteArray) (d E : Nat)
    (hnode : ∀ p e q n, e ≤ E → parseNode bytes d p e = .ok (n, q) → Node.InBounds E n) :
    ∀ (m p e : Nat) (acc ks : List Node), e - p ≤ m → e ≤ E →
      (∀ k ∈ acc, Node.InBounds E k) → parseKids bytes d p e acc = .ok ks →
      ∀ k ∈ ks, Node.InBounds E k := by
  intro m
  induction m with
  | zero =>
    intro p e acc ks hm he hacc h
    rw [parseKids] at h
    simp only [show ¬ p < e by omega, ↓reduceIte, Except.ok.injEq] at h
    subst h
    intro k hk; exact hacc k (List.mem_reverse.mp hk)
  | succ m ih =>
    intro p e acc ks hm he hacc h
    rw [parseKids] at h
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i nd q hpn
        obtain ⟨_, _, _, hpq, hqe⟩ := parseNode_shape hpn
        simp only [hpq, ↓reduceIte] at h
        refine ih q e (nd :: acc) ks (by omega) he ?_ h
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hnode p e q _ he hpn
        · exact hacc k hk
    · simp only [hp, ↓reduceIte, Except.ok.injEq] at h
      subst h
      intro k hk; exact hacc k (List.mem_reverse.mp hk)

/-- **Every node `parseNode` returns, and all its descendants, end inside the window.** -/
theorem parseNode_inBounds (bytes : ByteArray) : ∀ (d p e q E : Nat) (n : Node), e ≤ E →
    parseNode bytes d p e = .ok (n, q) → Node.InBounds E n := by
  intro d
  induction d with
  | zero =>
    intro p e q E n he h
    cases n with
    | prim id s cs len =>
      obtain ⟨_, hq, _, _, hqe⟩ := parseNode_shape h
      simp only [Node.stop, Node.cstart, Node.len] at hq
      show cs + len ≤ E; omega
    | cons id s cs len kids =>
      obtain ⟨d', hd, _, _⟩ := parseNode_cons h
      omega
  | succ d ih =>
    intro p e q E n he h
    cases n with
    | prim id s cs len =>
      obtain ⟨_, hq, _, _, hqe⟩ := parseNode_shape h
      simp only [Node.stop, Node.cstart, Node.len] at hq
      show cs + len ≤ E; omega
    | cons id s cs len kids =>
      obtain ⟨d', hd, hk, hle⟩ := parseNode_cons h
      obtain rfl : d' = d := by omega
      refine ⟨by omega, (inBoundsList_iff E kids).mpr ?_⟩
      exact parseKids_inBounds bytes d' E (fun p e q n he h => ih p e q E n he h) _ cs (cs + len)
        [] kids (Nat.le_refl _) (by omega) (by simp) hk

/-- **Every node of a decoded tree lies inside the input**, so the accessor equations
(`Node.intVal_eq`, `Node.boolVal_eq`, `Node.bitUnused_eq`, `Node.contentEq_eq`) apply to all
of them (descend with `Node.InBounds.child`). -/
theorem parsePrefixIn_inBounds {lim : Limits} {bytes : ByteArray} {p e q : Nat} {n : Node}
    (he : e ≤ bytes.size) (h : parsePrefixIn lim bytes p e = .ok (n, q)) :
    n.InBounds bytes.size := by
  have hpn := parsePrefixIn_node h
  rw [Nat.min_eq_left he] at hpn
  exact parseNode_inBounds bytes _ p e q bytes.size n he hpn

/-- `parseIn` returns a node inside the input. -/
theorem parseIn_inBounds {lim : Limits} {bytes : ByteArray} {p e : Nat} {n : Node}
    (he : e ≤ bytes.size) (h : parseIn lim bytes p e = .ok n) : n.InBounds bytes.size := by
  unfold parseIn at h
  split at h
  · simp at h
  · rename_i n' q hp
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      exact parsePrefixIn_inBounds he hp

/-! ### The accessors read the typed values -/

/-- The spec value of a primitive node is its identifier and its content window. -/
theorem toTlv_prim (bytes : ByteArray) (id : UInt8) (s cs len : Nat) :
    Node.toTlv bytes (.prim id s cs len) = .prim id (win bytes cs (cs + len)) := rfl

/-- A node with a typed value is primitive: that value's DER value is the node's identifier
and content window, and it is encodable. -/
theorem value_prim {bytes : ByteArray} {n : Node} {v : Value}
    (h : Value.ofTlv (n.toTlv bytes) = some v) :
    v.toTlv = .prim n.id (win bytes n.cstart n.stop) ∧ v.ok = true := by
  cases n with
  | cons => simp [Node.toTlv, Value.ofTlv] at h
  | prim id s cs len => exact Spec.Der.Value.toTlv_ofTlv h

/-- **`intVal` reads the INTEGER**: on a node (inside the input) whose typed value is the
INTEGER `z`, `intVal` is `z`. -/
theorem Node.intVal_of_value {bytes : ByteArray} {n : Node} {z : Int}
    (h : Value.ofTlv (n.toTlv bytes) = some (.int z)) (hb : n.stop ≤ bytes.size) :
    n.intVal bytes = z := by
  obtain ⟨e, _⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  rw [Node.intVal_eq _ _ hb, ← e.2, Spec.Der.decInt_encInt]

/-- **`natVal` reads a non-negative INTEGER**: on a node whose typed value is the INTEGER
`z ≥ 0`, `natVal` is `z`. -/
theorem Node.natVal_of_value {bytes : ByteArray} {n : Node} {z : Int}
    (h : Value.ofTlv (n.toTlv bytes) = some (.int z)) (hz : 0 ≤ z) :
    (n.natVal bytes : Int) = z := by
  obtain ⟨e, _⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  have hd := Spec.Der.decInt_encInt z
  rw [e.2] at hd
  rw [Node.natVal_eq]
  unfold decInt at hd
  have hlt := Spec.Der.beNat_lt (win bytes n.cstart n.stop)
  split at hd <;> omega

/-- **`oidArcs` reads the OBJECT IDENTIFIER**: on a node whose typed value is the OBJECT
IDENTIFIER with arcs `a`, `oidArcs` is `a`. -/
theorem Node.oidArcs_of_value {bytes : ByteArray} {n : Node} {a : List Nat}
    (h : Value.ofTlv (n.toTlv bytes) = some (.oid a)) : n.oidArcs bytes = a := by
  obtain ⟨e, hok⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  simp only [Value.ok, Bool.and_eq_true] at hok
  rw [Node.oidArcs_eq, ← e.2, Spec.Der.decOid_encOid _ hok.1]

/-- **`boolVal` reads the BOOLEAN**: on a node (inside the input) whose typed value is the
BOOLEAN `b`, `boolVal` is `b`. -/
theorem Node.boolVal_of_value {bytes : ByteArray} {n : Node} {b : Bool}
    (h : Value.ofTlv (n.toTlv bytes) = some (.bool b)) (hb : n.stop ≤ bytes.size) :
    n.boolVal bytes = b := by
  obtain ⟨e, _⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  have hl := congrArg List.length e.2
  rw [length_win _ _ _ hb] at hl
  simp only [Spec.Der.encBool, List.length_singleton, Node.stop, Nat.add_sub_cancel_left] at hl
  rw [Node.boolVal_eq _ _ (by omega) hb, ← e.2, Spec.Der.decBool_encBool]

/-- **`bitBytes` reads the BIT STRING's bytes**: on a node whose typed value is the BIT STRING
`(u, r)`, `bitBytes` is `r`. -/
theorem Node.bitBytes_of_value {bytes : ByteArray} {n : Node} {u : Nat} {r : List UInt8}
    (h : Value.ofTlv (n.toTlv bytes) = some (.bits u r)) :
    (n.bitBytes bytes).data.toList = r := by
  obtain ⟨e, hok⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  simp only [Value.ok, Bool.and_eq_true] at hok
  rw [Node.bitBytes_eq, ← e.2, Spec.Der.decBits_encBits _ hok.1]

/-- **`bitUnused` reads the BIT STRING's unused-bit count**: on a node (inside the input)
whose typed value is the BIT STRING `(u, r)`, `bitUnused` is `u`. -/
theorem Node.bitUnused_of_value {bytes : ByteArray} {n : Node} {u : Nat} {r : List UInt8}
    (h : Value.ofTlv (n.toTlv bytes) = some (.bits u r)) (hb : n.stop ≤ bytes.size) :
    n.bitUnused bytes = u := by
  obtain ⟨e, hok⟩ := value_prim h
  simp only [Value.toTlv, Value.content, Tlv.prim.injEq] at e
  simp only [Value.ok, Bool.and_eq_true] at hok
  have hl := congrArg List.length e.2
  rw [length_win _ _ _ hb] at hl
  simp only [Spec.Der.encBits, List.length_cons, Node.stop, Nat.add_sub_cancel_left] at hl
  rw [Node.bitUnused_eq _ _ (by omega) hb, ← e.2, Spec.Der.decBits_encBits _ hok.1]

/-- **A two-digit field read in place is the spec's `dig2L`** of the content window (the
bridge for X.509's time parsing, `Core.Sig.X509.dig2`). -/
theorem Node.dig2_eq (bytes : ByteArray) (n : Node) (i : Nat) (hi : i + 1 < n.len)
    (hb : n.stop ≤ bytes.size) :
    ((getB bytes (n.cstart + i)).toNat - 48) * 10 + ((getB bytes (n.cstart + i + 1)).toNat - 48) =
      Spec.Der.dig2L (win bytes n.cstart n.stop) i := by
  unfold Spec.Der.dig2L Spec.Der.dig
  rw [getD_win _ _ _ _ hb, getD_win _ _ _ _ hb]
  simp only [Node.stop, Nat.add_sub_cancel_left, show i < n.len by omega, hi, ↓reduceIte,
    Nat.add_assoc]

end SafePdf.Core.Der
