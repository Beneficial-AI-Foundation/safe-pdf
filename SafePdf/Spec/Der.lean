/-!
# ASN.1 DER subset — denotational spec (Plan.md §5.1, §6 Phase 14; task 14.1)

The small, obviously-correct (and slow) reference for the DER layer that CMS and X.509
(tasks 14.5, 14.6) are parsed with. The efficient decoder `SafePdf.Core.Der` (over a
`ByteArray` window) is proven equal to it there (`Core.Der.parsePrefixIn_spec`,
`Core.Der.parseIn_spec`).

## What a DER value is

A value is a tree `Tlv`: a **primitive** node is an identifier byte and its content bytes, a
**constructed** node an identifier byte and its children. Its encoding (`encode`) is the
identifier byte, the content length in DER's canonical form (`encLen`: one byte below 128,
else `0x80 + k` followed by the `k` minimal big-endian bytes) and the content (the children's
encodings, concatenated). A value is **well-formed** (`wf`) when

* its identifier byte is supported (`idOk`): single-byte tags only (tag number below 31; no
  CMS or X.509 structure uses the high-tag-number form), and in the universal class only the
  types CMS/X.509 need — SEQUENCE and SET (constructed), and primitive BOOLEAN, INTEGER, BIT
  STRING, OCTET STRING, NULL, OBJECT IDENTIFIER, ENUMERATED, UTCTime, GeneralizedTime and the
  string types (UTF8, Numeric, Printable, T61, Videotex, IA5, Visible, General, Universal,
  BMP); DER forbids constructed strings, and universal tag 0 (end-of-contents) only appears
  with indefinite lengths;
* the constructed bit of the identifier agrees with the node kind;
* primitive contents satisfy DER's canonical-form rules (`contentOk`): BOOLEAN is one byte
  `00` or `FF`; INTEGER and ENUMERATED are non-empty and minimal (no redundant leading `00` or
  `FF`); BIT STRING has an unused-bit count ≤ 7, zero for an empty string, and zero unused bits;
  NULL is empty; an OBJECT IDENTIFIER is non-empty, every sub-identifier minimal (no leading
  `80`) and the last one terminated; UTCTime is `YYMMDDHHMMSSZ`; GeneralizedTime is
  `YYYYMMDDHHMMSS[.f*]Z` with no trailing zero in the fraction; BMPString has even length and
  UniversalString a multiple of four;
* every content length is encodable (`maxLen` = 256¹²⁶).

**Not checked here** (stated, by design): the character sets of the string types and the field
ranges of the time types (left to the X.509 interpretation, 14.5: OpenSSL accepts e.g. `@` in a
PrintableString, and M14 asks for agreement with it), and the DER ordering of SET OF elements
(order is preserved, so the round trips hold either way; signed attributes are hashed as
received). Because only canonical lengths are accepted, indefinite lengths (`80`), the
reserved length byte `FF`, and non-minimal long-form lengths are all rejected.

## The decoder and the theorems

`decode d l` reads one value from the front of `l` with nesting depth at most `d` (`depth`:
a primitive is 0, a constructed node one more than its deepest child) and returns it with the
**rest** of the input — trailing bytes are reported, never dropped. It is defined by splitting
headers (`splitTlv`, `splitAll`) and building the tree (`build`), structural on `d`.

* `decode_encode` — decode ∘ encode = id: a well-formed value of depth ≤ `d`, followed by any
  bytes, decodes to itself and exactly those bytes.
* `encode_decode` — encode ∘ decode = id on accepted inputs: whatever `decode` accepts is the
  canonical encoding of a well-formed value followed by the reported rest.
* `encode_injective` — the canonical encoding is unambiguous.
* `decodeExact` (whole input, depth and size bounds): `decodeExact_encode`,
  `decodeExact_some`, and `decodeExact_trailing` (a strict prefix is rejected).
* `retag` — the one encode step signature verification needs (RFC 5652 §5.4: the signed
  attributes, sent as `[0] IMPLICIT`, are digested as a universal SET OF): `encode_retag`
  (only the identifier byte changes) and `decode_encode_retag` (the re-tagged bytes decode to
  the re-tagged value).
-/

namespace SafePdf.Spec.Der

/-! ## Values -/

/-- A DER value: a primitive node (identifier byte, content bytes) or a constructed node
(identifier byte, children). -/
inductive Tlv where
  /-- A primitive value: its identifier byte and its content bytes. -/
  | prim (id : UInt8) (content : List UInt8)
  /-- A constructed value: its identifier byte and its children, in order. -/
  | cons (id : UInt8) (kids : List Tlv)
  deriving Inhabited

/-- The identifier byte of a value. -/
def Tlv.id : Tlv → UInt8
  | .prim i _ => i
  | .cons i _ => i

/-- Whether an identifier byte has the constructed bit (`0x20`) set. -/
def isCons (id : UInt8) : Bool := id &&& 0x20 != 0

/-- The tag number of an identifier byte (its low five bits; 31 announces the multi-byte
high-tag-number form, which is not supported). -/
def tagNum (id : UInt8) : UInt8 := id &&& 0x1f

/-- The tag class of an identifier byte: 0 universal, 1 application, 2 context-specific,
3 private. -/
def tagClass (id : UInt8) : UInt8 := id >>> 6

/-- The supported primitive universal tag numbers: BOOLEAN 1, INTEGER 2, BIT STRING 3, OCTET
STRING 4, NULL 5, OBJECT IDENTIFIER 6, ENUMERATED 10, UTF8String 12, NumericString 18,
PrintableString 19, T61String 20, VideotexString 21, IA5String 22, UTCTime 23,
GeneralizedTime 24, VisibleString 26, GeneralString 27, UniversalString 28, BMPString 30. -/
def universalPrim : List UInt8 := [1, 2, 3, 4, 5, 6, 10, 12, 18, 19, 20, 21, 22, 23, 24, 26, 27,
  28, 30]

/-- **Supported identifier bytes**: a single-byte tag; in the universal class SEQUENCE (16) and
SET (17) constructed, the types of `universalPrim` primitive, nothing else. Other classes
(application, context-specific, private) may be primitive or constructed (IMPLICIT tagging
hides the underlying type). -/
def idOk (id : UInt8) : Bool :=
  tagNum id != 31 &&
  (tagClass id != 0 ||
    (if tagNum id == 16 || tagNum id == 17 then isCons id
     else !isCons id && universalPrim.contains (tagNum id)))

/-- Whether a byte is an ASCII digit. -/
def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- One step of the OBJECT IDENTIFIER check: the state is (the next byte starts a
sub-identifier, no sub-identifier so far started with `0x80`). -/
def oidStep (s : Bool × Bool) (b : UInt8) : Bool × Bool :=
  (b < 0x80, s.2 && !(s.1 && b == 0x80))

/-- **A view of primitive content**, the interface the content checks read through: the length,
the byte at an index (0 past the end), whether a range holds only digits, and the OBJECT
IDENTIFIER scan (a thunk, so implementations compute it only for OIDs). The spec's view of a
list is `listView`; the efficient decoder builds one over a `ByteArray` window and proves it
equal (`Core.Der.byteView_eq`). -/
structure View where
  /-- The content length. -/
  n : Nat
  /-- The byte at an index (0 past the end). -/
  get : Nat → UInt8
  /-- Whether every byte in `[i, j)` is a digit. -/
  digits : Nat → Nat → Bool
  /-- The OBJECT IDENTIFIER scan: no sub-identifier starts with `0x80`. -/
  oid : Unit → Bool

/-- The view of a content list. -/
def listView (c : List UInt8) : View where
  n := c.length
  get i := c.getD i 0
  digits i j := ((c.drop i).take (j - i)).all isDigit
  oid _ := (c.foldl oidStep (true, true)).2

/-- **DER content rules** of the primitive universal types, through a view (see the module
doc). Context-specific and other non-universal primitives are unconstrained. -/
def contentOkV (id : UInt8) (v : View) : Bool :=
  let n := v.n
  let g := v.get
  if id == 0x01 then n == 1 && (g 0 == 0 || g 0 == 0xFF)
  else if id == 0x02 || id == 0x0A then
    n ≥ 1 && !(n ≥ 2 && ((g 0 == 0 && g 1 < 0x80) || (g 0 == 0xFF && g 1 ≥ 0x80)))
  else if id == 0x03 then
    n ≥ 1 && g 0 ≤ 7 &&
      (if n == 1 then g 0 == 0 else g (n - 1) &&& ((1 <<< g 0) - 1) == 0)
  else if id == 0x05 then n == 0
  else if id == 0x06 then n ≥ 1 && g (n - 1) < 0x80 && v.oid ()
  else if id == 0x17 then n == 13 && v.digits 0 12 && g 12 == 0x5A
  else if id == 0x18 then
    n ≥ 15 && v.digits 0 14 && g (n - 1) == 0x5A &&
      (n == 15 || (n ≥ 17 && g 14 == 0x2E && v.digits 15 (n - 1) && g (n - 2) != 0x30))
  else if id == 0x1E then n % 2 == 0
  else if id == 0x1C then n % 4 == 0
  else true

/-- The DER content rules on a content list. -/
def contentOk (id : UInt8) (c : List UInt8) : Bool := contentOkV id (listView c)

/-! ## Lengths -/

/-- The largest encodable content length plus one: the long form has at most 126 length
bytes (`0xFF` is reserved). -/
def maxLen : Nat := 256 ^ 126

/-- A big-endian byte string as a number. -/
def beNat (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

/-- The minimal big-endian bytes of a number (one byte for `v < 256`; no leading zero byte for
`v > 0`). -/
def beBytes (v : Nat) : List UInt8 :=
  if v < 256 then [v.toUInt8] else beBytes (v / 256) ++ [(v % 256).toUInt8]
termination_by v
decreasing_by omega

/-- **The DER length octets** of a content length: short form below 128, else `0x80 + k`
followed by the `k` minimal big-endian bytes. -/
def encLen (v : Nat) : List UInt8 :=
  if v < 128 then [v.toUInt8] else (0x80 + (beBytes v).length).toUInt8 :: beBytes v

/-- **Reads DER length octets**, returning the length and the rest. Rejects the indefinite form
(`0x80`), the reserved byte `0xFF`, truncated long forms and every non-minimal long form (a
leading zero byte, or a value below 128). -/
def readLen : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: r =>
    if b < 0x80 then some (b.toNat, r)
    else if b == 0x80 || b == 0xFF then none
    else
      let n := (b &&& 0x7f).toNat
      if r.length < n then none
      else if r.getD 0 0 == 0 || beNat (r.take n) < 128 then none
      else some (beNat (r.take n), r.drop n)

/-! ## Encoding -/

mutual
/-- **The DER encoding** of a value: identifier, canonical length, content. -/
def encode : Tlv → List UInt8
  | .prim id c => id :: encLen c.length ++ c
  | .cons id ks => id :: encLen (encodeList ks).length ++ encodeList ks
/-- The concatenated encodings of a list of values. -/
def encodeList : List Tlv → List UInt8
  | [] => []
  | t :: ts => encode t ++ encodeList ts
end

/-- The content bytes of a value (the children's encodings for a constructed one). -/
def Tlv.body : Tlv → List UInt8
  | .prim _ c => c
  | .cons _ ks => encodeList ks

mutual
/-- **Well-formedness** (see the module doc): supported identifier, constructed bit agreeing with
the node kind, DER content rules, encodable lengths, recursively. -/
def wf : Tlv → Bool
  | .prim id c => idOk id && !isCons id && contentOk id c && decide (c.length < maxLen)
  | .cons id ks => idOk id && isCons id && wfList ks && decide ((encodeList ks).length < maxLen)
/-- Every value of a list is well-formed. -/
def wfList : List Tlv → Bool
  | [] => true
  | t :: ts => wf t && wfList ts
end

mutual
/-- The nesting depth: 0 for a primitive, one more than the deepest child for a constructed
value (so an empty SEQUENCE has depth 1). -/
def depth : Tlv → Nat
  | .prim _ _ => 0
  | .cons _ ks => depthList ks + 1
/-- The largest depth in a list (0 for the empty list). -/
def depthList : List Tlv → Nat
  | [] => 0
  | t :: ts => max (depth t) (depthList ts)
end

/-! ## Decoding -/

/-- **Splits one TLV** off the front: identifier byte, content bytes, rest. Does not look
inside the content. -/
def splitTlv : List UInt8 → Option (UInt8 × List UInt8 × List UInt8)
  | [] => none
  | id :: r =>
    match readLen r with
    | none => none
    | some (n, r') => if r'.length < n then none else some (id, r'.take n, r'.drop n)

/-- `readLen` consumes bytes. -/
theorem readLen_length {r r' : List UInt8} {n : Nat} (h : readLen r = some (n, r')) :
    r'.length < r.length := by
  cases r with
  | nil => simp [readLen] at h
  | cons b r =>
    simp only [readLen] at h
    split at h
    · simp at h; obtain ⟨_, rfl⟩ := h; simp
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp at h; obtain ⟨_, rfl⟩ := h; simp; omega

/-- `splitTlv` consumes bytes: the rest is shorter than the input. -/
theorem splitTlv_lt {l : List UInt8} {id : UInt8} {c rest : List UInt8}
    (h : splitTlv l = some (id, c, rest)) : rest.length < l.length := by
  cases l with
  | nil => simp [splitTlv] at h
  | cons b r =>
    simp only [splitTlv] at h
    split at h
    · simp at h
    · rename_i n r' hr
      have := readLen_length hr
      split at h
      · simp at h
      · simp at h; obtain ⟨_, _, rfl⟩ := h; simp; omega

set_option linter.unusedVariables false in
/-- **Splits a content list into sibling TLVs** (identifier, content) that fill it exactly. -/
def splitAll (l : List UInt8) : Option (List (UInt8 × List UInt8)) :=
  match l with
  | [] => some []
  | b :: bs =>
    match h : splitTlv (b :: bs) with
    | none => none
    | some (id, c, rest) => (splitAll rest).map ((id, c) :: ·)
termination_by l.length
decreasing_by exact splitTlv_lt h

/-- **Builds the value** with identifier `id` and content `c`, nesting depth at most `d`:
checks the identifier, then either the content rules (primitive) or splits the content into
children and builds each with depth `d - 1` (constructed; none at depth 0). -/
def build : Nat → UInt8 → List UInt8 → Option Tlv
  | d, id, c =>
    if !idOk id then none
    else if isCons id then
      match d with
      | 0 => none
      | d + 1 =>
        match splitAll c with
        | none => none
        | some xs => (xs.mapM fun x => build d x.1 x.2).map (Tlv.cons id)
    else if contentOk id c then some (.prim id c) else none

/-- **Decodes one DER value** of depth at most `d` from the front of `l`, returning it and the
rest of the input (trailing bytes are reported, not dropped). -/
def decode (d : Nat) (l : List UInt8) : Option (Tlv × List UInt8) :=
  match splitTlv l with
  | none => none
  | some (id, c, rest) => (build d id c).map (·, rest)

/-- **Decodes one value with a size bound**: as `decode`, and the value's encoding is at most
`m` bytes long. -/
def decodeBounded (d m : Nat) (l : List UInt8) : Option (Tlv × List UInt8) :=
  match decode d l with
  | none => none
  | some (t, rest) => if (encode t).length ≤ m then some (t, rest) else none

/-- **Decodes exactly one value**, depth ≤ `d`, encoding ≤ `m` bytes, filling the whole input
(a strict prefix is rejected). -/
def decodeExact (d m : Nat) (l : List UInt8) : Option Tlv :=
  match decodeBounded d m l with
  | some (t, []) => some t
  | _ => none

/-- **Re-tagging** (RFC 5652 §5.4): a constructed value with its identifier replaced by the
universal SET (`0x31`), as the signed attributes are digested. Primitive values are left
alone. -/
def retag : Tlv → Tlv
  | .cons _ ks => .cons 0x31 ks
  | t => t

/-! ## Big-endian numbers -/

/-- Induction from the right over byte lists. -/
theorem revInd {P : List UInt8 → Prop} (h0 : P []) (h1 : ∀ l b, P l → P (l ++ [b])) :
    ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact h0
  | cons b r ih => simpa using h1 _ b ih

/-- The first element of a non-empty list is the first element of any extension of it. -/
theorem getD0_append {l : List UInt8} (m : List UInt8) (h : l ≠ []) :
    (l ++ m).getD 0 0 = l.getD 0 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- The big-endian fold never decreases its accumulator. -/
theorem foldl_be_ge (l : List UInt8) (a : Nat) :
    a ≤ l.foldl (fun a b => a * 256 + b.toNat) a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.foldl_cons]; exact Nat.le_trans (by omega) (ih _)

/-- `beNat` of a list with one more byte at the end. -/
theorem beNat_append (l : List UInt8) (b : UInt8) :
    beNat (l ++ [b]) = beNat l * 256 + b.toNat := by
  simp [beNat, List.foldl_append]

/-- A `k`-byte big-endian number is below `256 ^ k`. -/
theorem beNat_lt (l : List UInt8) : beNat l < 256 ^ l.length := by
  induction l using revInd with
  | h0 => simp [beNat]
  | h1 l b ih =>
    rw [beNat_append]; simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    have := b.toNat_lt; omega

/-- A list whose first byte is not zero has a positive `beNat`. -/
theorem beNat_pos {l : List UInt8} (hne : l ≠ []) (hh : l.getD 0 0 ≠ 0) : 0 < beNat l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only [List.getD_cons_zero] at hh
    have h1 : 0 < a.toNat := by
      rcases Nat.eq_zero_or_pos a.toNat with h | h
      · exact absurd (UInt8.toNat_inj.mp (by simpa using h)) hh
      · exact h
    have := foldl_be_ge l (0 * 256 + a.toNat)
    simp only [beNat, List.foldl_cons]; omega

/-- Unfolding equation of `beBytes`. -/
theorem beBytes_eq (v : Nat) :
    beBytes v = if v < 256 then [v.toUInt8] else beBytes (v / 256) ++ [(v % 256).toUInt8] := by
  rw [beBytes]

/-- `beBytes` inverts `beNat`. -/
theorem beNat_beBytes (v : Nat) : beNat (beBytes v) = v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [beBytes_eq]
    split
    · simp [beNat]; omega
    · rw [beNat_append, ih _ (by omega)]; simp; omega

/-- `beBytes` is never empty. -/
theorem beBytes_ne_nil (v : Nat) : beBytes v ≠ [] := by
  rw [beBytes_eq]; split <;> simp

/-- The first byte of `beBytes v` is not zero when `v > 0`. -/
theorem beBytes_head (v : Nat) (hv : 0 < v) : (beBytes v).getD 0 0 ≠ 0 := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [beBytes_eq]
    split
    · simp only [List.getD_cons_zero]
      intro h
      have := congrArg UInt8.toNat h
      simp at this; omega
    · have hne := beBytes_ne_nil (v / 256)
      rw [getD0_append _ hne]
      exact ih _ (by omega) (by omega)

/-- `beBytes v` has at most `k` bytes when `v < 256 ^ k` and `k ≥ 1`. -/
theorem beBytes_length_le (v k : Nat) (hv : v < 256 ^ k) (hk : 1 ≤ k) :
    (beBytes v).length ≤ k := by
  induction v using Nat.strongRecOn generalizing k with
  | _ v ih =>
    rw [beBytes_eq]
    split
    · simpa using hk
    · rename_i h256
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · have : k = 1 := by omega
          subst this; simp at hv; omega
        · exact h
      have hv' : v / 256 < 256 ^ (k - 1) := by
        have : 256 ^ k = 256 ^ (k - 1) * 256 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have := ih (v / 256) (by omega) (k - 1) hv' (by omega)
      simp only [List.length_append, List.length_singleton]; omega

/-- `beBytes` recovers a minimal big-endian byte string. -/
theorem beBytes_beNat (l : List UInt8) (hne : l ≠ []) (hh : l.getD 0 0 ≠ 0) :
    beBytes (beNat l) = l := by
  induction l using revInd with
  | h0 => exact absurd rfl hne
  | h1 l b ih =>
    rw [beNat_append]
    by_cases hl : l = []
    · subst hl
      simp only [List.nil_append, List.getD_cons_zero] at hh
      have hb : b.toNat < 256 := b.toNat_lt
      simp [beNat]
      rw [beBytes_eq]; simp [hb]
    · have hh' : l.getD 0 0 ≠ 0 := by
        rwa [getD0_append _ hl] at hh
      have hp := beNat_pos hl hh'
      have hb : b.toNat < 256 := b.toNat_lt
      rw [beBytes_eq]; simp only [show ¬ (beNat l * 256 + b.toNat < 256) by omega, ↓reduceIte]
      have h1 : (beNat l * 256 + b.toNat) / 256 = beNat l := by omega
      have h2 : (beNat l * 256 + b.toNat) % 256 = b.toNat := by omega
      rw [h1, h2, ih hl hh']; simp

/-! ## Lengths -/

/-- `maxLen` is at least 256. -/
theorem maxLen_ge : 256 ≤ maxLen := by
  unfold maxLen
  exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ 126 by decide))

/-- The facts about the first long-form length byte `0x80 + k`, for `1 ≤ k ≤ 126`. -/
theorem lenByte_facts : ∀ k : Fin 127, 1 ≤ k.val →
    ¬ ((0x80 + k.val).toUInt8 < 0x80) ∧ (0x80 + k.val).toUInt8 ≠ 0x80 ∧
    (0x80 + k.val).toUInt8 ≠ 0xFF ∧ ((0x80 + k.val).toUInt8 &&& 0x7f).toNat = k.val := by
  decide

/-- Every long-form first length byte is `0x80 + k` with `1 ≤ k ≤ 126`, `k` its low bits. -/
theorem lenByte_inv : ∀ b : UInt8, ¬ b < 0x80 → b ≠ 0x80 → b ≠ 0xFF →
    1 ≤ (b &&& 0x7f).toNat ∧ (b &&& 0x7f).toNat ≤ 126 ∧
    (0x80 + (b &&& 0x7f).toNat).toUInt8 = b := by
  decide

/-- **Length round trip, encode then read**: an encodable length followed by any bytes reads
back as itself and those bytes. -/
theorem readLen_encLen (v : Nat) (r : List UInt8) (hv : v < maxLen) :
    readLen (encLen v ++ r) = some (v, r) := by
  unfold encLen
  split
  · rename_i h
    have h1 : v.toUInt8 < 0x80 := by
      rw [UInt8.lt_iff_toNat_lt]; simp; omega
    simp [readLen, h1]; omega
  · rename_i h
    have hp : 0 < v := by omega
    have hk1 : 1 ≤ (beBytes v).length := by
      cases hb : beBytes v with
      | nil => exact absurd hb (beBytes_ne_nil v)
      | cons _ _ => simp
    have hk2 : (beBytes v).length ≤ 126 := beBytes_length_le v 126 hv (by decide)
    obtain ⟨f1, f2, f3, f4⟩ := lenByte_facts ⟨(beBytes v).length, by omega⟩ hk1
    simp only at f1 f2 f3 f4
    simp only [List.cons_append, readLen]
    have hh := beBytes_head v hp
    have hg : (beBytes v ++ r).getD 0 0 = (beBytes v).getD 0 0 :=
      getD0_append _ (beBytes_ne_nil v)
    rw [f4, hg, List.take_left' rfl, List.drop_left' rfl, beNat_beBytes]
    simp only [f1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, f2, f3, or_self, List.length_append,
      hh, decide_eq_true_eq, h, show ¬((beBytes v).length + r.length < (beBytes v).length) by omega]

/-- **Length round trip, read then encode**: whatever `readLen` accepts is the canonical length
encoding of an encodable length, followed by the rest. -/
theorem readLen_some {r r' : List UInt8} {v : Nat} (h : readLen r = some (v, r')) :
    r = encLen v ++ r' ∧ v < maxLen := by
  cases r with
  | nil => simp [readLen] at h
  | cons b r =>
    simp only [readLen] at h
    split at h
    · rename_i hb
      simp at h; obtain ⟨rfl, rfl⟩ := h
      have hb' : b.toNat < 128 := by rw [UInt8.lt_iff_toNat_lt] at hb; simpa using hb
      refine ⟨?_, by have := maxLen_ge; omega⟩
      simp [encLen, hb']
    · rename_i hb
      split at h
      · simp at h
      · rename_i hb2
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hb2
        obtain ⟨g1, g2, g3⟩ := lenByte_inv b hb hb2.1 hb2.2
        split at h
        · simp at h
        · rename_i hlen
          split at h
          · simp at h
          · rename_i hmin
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hmin
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            have hlt : (r.take (b &&& 0x7f).toNat).length = (b &&& 0x7f).toNat := by
              rw [List.length_take]; omega
            have hne : r.take (b &&& 0x7f).toNat ≠ [] := by
              intro h0; rw [h0, List.length_nil] at hlt; omega
            have hh : (r.take (b &&& 0x7f).toNat).getD 0 0 ≠ 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_take]
              simp only [show 0 < (b &&& 0x7f).toNat by omega, ↓reduceIte]
              rw [← List.getD_eq_getElem?_getD]; exact hmin.1
            refine ⟨?_, ?_⟩
            · unfold encLen
              simp only [show ¬ (beNat (r.take (b &&& 0x7f).toNat) < 128) by omega, ↓reduceIte]
              rw [beBytes_beNat _ hne hh, hlt, g3]
              simp
            · have := beNat_lt (r.take (b &&& 0x7f).toNat)
              rw [hlt] at this
              exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) g2)

/-! ## Headers -/

/-- The encoding of a value is its identifier, its canonical length and its content. -/
theorem encode_eq (t : Tlv) : encode t = t.id :: encLen t.body.length ++ t.body := by
  cases t <;> simp [encode, Tlv.id, Tlv.body]

/-- `encodeList` of a cons. -/
theorem encodeList_cons (t : Tlv) (ts : List Tlv) :
    encodeList (t :: ts) = encode t ++ encodeList ts := by
  simp [encodeList]

/-- **Header round trip, encode then split**: the encoding of a value with an encodable content
length, followed by any bytes, splits into its identifier, its content and those bytes. -/
theorem splitTlv_encode (t : Tlv) (r : List UInt8) (h : t.body.length < maxLen) :
    splitTlv (encode t ++ r) = some (t.id, t.body, r) := by
  rw [encode_eq]
  simp only [List.cons_append, splitTlv, List.append_assoc, readLen_encLen _ _ h,
    List.length_append]
  simp only [show ¬ (t.body.length + r.length < t.body.length) by omega, ↓reduceIte,
    List.take_left' rfl, List.drop_left' rfl]

/-- **Header round trip, split then encode**: whatever `splitTlv` accepts is an identifier, the
canonical length of an encodable content, that content, and the rest. -/
theorem splitTlv_some {l : List UInt8} {id : UInt8} {c rest : List UInt8}
    (h : splitTlv l = some (id, c, rest)) :
    l = id :: encLen c.length ++ c ++ rest ∧ c.length < maxLen := by
  cases l with
  | nil => simp [splitTlv] at h
  | cons b r =>
    simp only [splitTlv] at h
    split at h
    · simp at h
    · rename_i n r' hr
      obtain ⟨hr1, hr2⟩ := readLen_some hr
      split at h
      · simp at h
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hl : (r'.take n).length = n := by rw [List.length_take]; omega
        refine ⟨?_, by omega⟩
        rw [hl, hr1]; simp

/-- `splitAll` of the empty list. -/
theorem splitAll_nil : splitAll [] = some [] := by
  rw [splitAll]

/-- `splitAll` after a successful split. -/
theorem splitAll_of_some {l : List UInt8} {id : UInt8} {c rest : List UInt8}
    (h : splitTlv l = some (id, c, rest)) :
    splitAll l = (splitAll rest).map ((id, c) :: ·) := by
  cases l with
  | nil => simp [splitTlv] at h
  | cons b bs =>
    rw [splitAll]
    split
    · rename_i h'; rw [h] at h'; simp at h'
    · rename_i id' c' rest' h'
      rw [h] at h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl

/-- `splitAll` after a failed split of a non-empty list. -/
theorem splitAll_of_none {l : List UInt8} (hne : l ≠ []) (h : splitTlv l = none) :
    splitAll l = none := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b bs =>
    rw [splitAll]
    split
    · rfl
    · rename_i h'; rw [h] at h'; simp at h'

/-- The canonical encoding of an (identifier, content) pair. -/
def encPair (x : UInt8 × List UInt8) : List UInt8 := x.1 :: encLen x.2.length ++ x.2

/-- **Splitting the children's encodings** gives back their identifiers and contents. -/
theorem splitAll_encodeList (ts : List Tlv) (h : ∀ t ∈ ts, t.body.length < maxLen) :
    splitAll (encodeList ts) = some (ts.map fun t => (t.id, t.body)) := by
  induction ts with
  | nil => simp [encodeList, splitAll_nil]
  | cons t ts ih =>
    rw [encodeList_cons, splitAll_of_some (splitTlv_encode t _ (h t (by simp))),
      ih (fun u hu => h u (by simp [hu]))]
    simp

/-- **What `splitAll` accepts** is the concatenation of the canonical encodings of the pairs it
returns, each with an encodable content length. -/
theorem splitAll_some : ∀ (n : Nat) (l : List UInt8) (xs : List (UInt8 × List UInt8)),
    l.length ≤ n → splitAll l = some xs →
    l = (xs.map encPair).flatten ∧ ∀ x ∈ xs, x.2.length < maxLen := by
  intro n
  induction n with
  | zero =>
    intro l xs hl h
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [splitAll_nil] at h; simp at h; subst h; simp
  | succ n ih =>
    intro l xs hl h
    cases hs : splitTlv l with
    | none =>
      by_cases hne : l = []
      · subst hne; rw [splitAll_nil] at h; simp at h; subst h; simp
      · rw [splitAll_of_none hne hs] at h; simp at h
    | some r =>
      obtain ⟨id, c, rest⟩ := r
      have hlt := splitTlv_lt hs
      obtain ⟨hl1, hl2⟩ := splitTlv_some hs
      rw [splitAll_of_some hs] at h
      cases hr : splitAll rest with
      | none => rw [hr] at h; simp at h
      | some ys =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨e1, e2⟩ := ih rest ys (by omega) hr
        refine ⟨?_, ?_⟩
        · rw [hl1, e1]; simp [encPair]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hl2
          · exact e2 x hx

/-! ## Well-formedness and depth -/

/-- `wfList` is "every element is well-formed". -/
theorem wfList_iff (ts : List Tlv) : wfList ts = true ↔ ∀ t ∈ ts, wf t = true := by
  induction ts with
  | nil => simp [wfList]
  | cons t ts ih => simp [wfList, ih]

/-- `depthList` is at most `d` iff every element's depth is. -/
theorem depthList_le (ts : List Tlv) (d : Nat) : depthList ts ≤ d ↔ ∀ t ∈ ts, depth t ≤ d := by
  induction ts with
  | nil => simp [depthList]
  | cons t ts ih => simp [depthList, Nat.max_le, ih]

/-- A well-formed value's content length is encodable. -/
theorem wf_body_lt {t : Tlv} (h : wf t = true) : t.body.length < maxLen := by
  cases t with
  | prim id c => simp [wf, Tlv.body] at h ⊢; exact h.2
  | cons id ks => simp [wf, Tlv.body] at h ⊢; exact h.2

/-! ## Building -/

/-- `build` at depth 0. -/
theorem build_zero (id : UInt8) (c : List UInt8) :
    build 0 id c = if !idOk id then none else if isCons id then none
      else if contentOk id c then some (.prim id c) else none := by
  rw [build]

/-- `build` at depth `d + 1`. -/
theorem build_succ (d : Nat) (id : UInt8) (c : List UInt8) :
    build (d + 1) id c = if !idOk id then none else if isCons id then
        (match splitAll c with
         | none => none
         | some xs => (xs.mapM fun x => build d x.1 x.2).map (Tlv.cons id))
      else if contentOk id c then some (.prim id c) else none := by
  rw [build]

/-- A primitive's `build` does not depend on the depth. -/
theorem build_prim (d : Nat) (id : UInt8) (c : List UInt8) (h : isCons id = false) :
    build d id c = if idOk id && contentOk id c then some (.prim id c) else none := by
  cases d with
  | zero => rw [build_zero]; cases idOk id <;> simp [h]
  | succ d => rw [build_succ]; cases idOk id <;> simp [h]

mutual
/-- **Building a well-formed value from its identifier and content** gives it back, at any
depth bound at least its depth. -/
theorem build_wf : ∀ (t : Tlv) (d : Nat), wf t = true → depth t ≤ d →
    build d t.id t.body = some t
  | .prim id c, d, hw, _ => by
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hw
    simp only [Tlv.id, Tlv.body]
    rw [build_prim d id c h2]; simp [h1, h3]
  | .cons id ks, d, hw, hd => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hw
    simp only [depth] at hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Tlv.id, Tlv.body]
    rw [build_succ]
    have hb : ∀ t ∈ ks, t.body.length < maxLen :=
      fun t ht => wf_body_lt ((wfList_iff ks).mp h3 t ht)
    simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      splitAll_encodeList ks hb, build_wfList ks d' h3 (by omega), Option.map_some]
/-- `build_wf` for each element of a list (the `mapM` over the split children). -/
theorem build_wfList : ∀ (ks : List Tlv) (d : Nat), wfList ks = true → depthList ks ≤ d →
    (ks.map fun t => (t.id, t.body)).mapM (fun x => build d x.1 x.2) = some ks
  | [], _, _, _ => rfl
  | k :: ks, d, hw, hd => by
    simp only [wfList, Bool.and_eq_true] at hw
    simp only [depthList, Nat.max_le] at hd
    simp only [List.map_cons, List.mapM_cons, build_wf k d hw.1 hd.1,
      build_wfList ks d hw.2 hd.2]
    rfl
end

/-- The children built by `mapM` re-encode to the split content, are well-formed and have
depth at most `d`, given the same facts for single children. -/
theorem mapM_build {d : Nat}
    (ih : ∀ (id : UInt8) (c : List UInt8) (t : Tlv), c.length < maxLen →
      build d id c = some t → t.id = id ∧ t.body = c ∧ wf t = true ∧ depth t ≤ d) :
    ∀ (xs : List (UInt8 × List UInt8)) (ts : List Tlv), (∀ x ∈ xs, x.2.length < maxLen) →
      xs.mapM (fun x => build d x.1 x.2) = some ts →
      encodeList ts = (xs.map encPair).flatten ∧ wfList ts = true ∧ depthList ts ≤ d
  | [], ts, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h
    simp [encodeList, wfList, depthList]
  | x :: xs, ts, hx, h => by
    simp only [List.mapM_cons] at h
    cases h1 : build d x.1 x.2 with
    | none => rw [h1] at h; simp at h
    | some t =>
      rw [h1] at h
      cases h2 : xs.mapM (fun x => build d x.1 x.2) with
      | none => rw [h2] at h; simp at h
      | some us =>
        rw [h2] at h; simp at h
        subst h
        obtain ⟨a1, a2, a3, a4⟩ := ih x.1 x.2 t (hx x (by simp)) h1
        obtain ⟨b1, b2, b3⟩ := mapM_build ih xs us (fun y hy => hx y (by simp [hy])) h2
        refine ⟨?_, ?_, ?_⟩
        · rw [encodeList_cons, b1, encode_eq, a1, a2]; simp [encPair]
        · simp [wfList, a3, b2]
        · simp only [depthList]; omega

/-- **What `build` accepts**: the built value has the given identifier and content, is
well-formed, and has depth at most `d`. -/
theorem build_some : ∀ (d : Nat) (id : UInt8) (c : List UInt8) (t : Tlv), c.length < maxLen →
    build d id c = some t → t.id = id ∧ t.body = c ∧ wf t = true ∧ depth t ≤ d := by
  intro d
  induction d with
  | zero =>
    intro id c t hc h
    rw [build_zero] at h
    cases hi : idOk id <;> cases hk : isCons id <;> cases hco : contentOk id c <;>
      simp [hi, hk, hco] at h
    subst h
    simp [Tlv.id, Tlv.body, wf, hi, hk, hco, hc, depth]
  | succ d ih =>
    intro id c t hc h
    rw [build_succ] at h
    cases hi : idOk id <;> cases hk : isCons id <;> simp only [hi, hk, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    · cases hco : contentOk id c <;> simp [hco] at h
      subst h
      simp [Tlv.id, Tlv.body, wf, hi, hk, hco, hc, depth]
    · cases hs : splitAll c with
      | none => rw [hs] at h; simp at h
      | some xs =>
        rw [hs] at h
        simp only at h
        cases hm : xs.mapM (fun x => build d x.1 x.2) with
        | none => rw [hm] at h; simp at h
        | some ts =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨s1, s2⟩ := splitAll_some c.length c xs (Nat.le_refl _) hs
          obtain ⟨m1, m2, m3⟩ := mapM_build ih xs ts s2 hm
          have hb : encodeList ts = c := by rw [m1, ← s1]
          refine ⟨rfl, hb, ?_, ?_⟩
          · simp [wf, hi, hk, m2, hb, hc]
          · simp [depth]; omega

/-! ## The round trips -/

/-- **decode ∘ encode = id**: a well-formed value of depth at most `d`, followed by any bytes,
decodes to itself, and the rest is exactly those bytes. -/
theorem decode_encode (t : Tlv) (d : Nat) (r : List UInt8) (hw : wf t = true)
    (hd : depth t ≤ d) : decode d (encode t ++ r) = some (t, r) := by
  unfold decode
  rw [splitTlv_encode t r (wf_body_lt hw)]
  simp [build_wf t d hw hd]

/-- **encode ∘ decode = id on accepted inputs**: whatever `decode` accepts is the canonical
encoding of a well-formed value of depth at most `d`, followed by the reported rest. -/
theorem encode_decode {d : Nat} {l rest : List UInt8} {t : Tlv}
    (h : decode d l = some (t, rest)) :
    l = encode t ++ rest ∧ wf t = true ∧ depth t ≤ d := by
  unfold decode at h
  split at h
  · simp at h
  · rename_i id c r hs
    obtain ⟨hl, hc⟩ := splitTlv_some hs
    cases hb : build d id c with
    | none => rw [hb] at h; simp at h
    | some u =>
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨b1, b2, b3, b4⟩ := build_some d id c u hc hb
      refine ⟨?_, b3, b4⟩
      rw [hl, encode_eq, b1, b2]

/-- **The encoding is unambiguous**: two well-formed values with the same encoding are equal. -/
theorem encode_injective {t u : Tlv} (ht : wf t = true) (hu : wf u = true)
    (h : encode t = encode u) : t = u := by
  have h1 := decode_encode t (max (depth t) (depth u)) [] ht (Nat.le_max_left _ _)
  have h2 := decode_encode u (max (depth t) (depth u)) [] hu (Nat.le_max_right _ _)
  rw [h, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact h1.1.symm

/-- **Whole-input decoding of an encoding**: a well-formed value of depth ≤ `d` whose encoding
has at most `m` bytes is decoded exactly. -/
theorem decodeExact_encode (t : Tlv) (d m : Nat) (hw : wf t = true) (hd : depth t ≤ d)
    (hm : (encode t).length ≤ m) : decodeExact d m (encode t) = some t := by
  have := decode_encode t d [] hw hd
  rw [List.append_nil] at this
  simp [decodeExact, decodeBounded, this, hm]

/-- **What whole-input decoding accepts** is exactly the canonical encoding of a well-formed
value within the bounds. -/
theorem decodeExact_some {d m : Nat} {l : List UInt8} {t : Tlv} (h : decodeExact d m l = some t) :
    l = encode t ∧ wf t = true ∧ depth t ≤ d ∧ (encode t).length ≤ m := by
  unfold decodeExact decodeBounded at h
  cases hd : decode d l with
  | none => rw [hd] at h; simp at h
  | some r =>
    obtain ⟨u, rest⟩ := r
    rw [hd] at h
    obtain ⟨e1, e2, e3⟩ := encode_decode hd
    by_cases hm : (encode u).length ≤ m
    · simp only [hm, ↓reduceIte] at h
      cases rest with
      | nil => simp at h; subst h; simpa [e1] using ⟨e2, e3, hm⟩
      | cons _ _ => simp at h
    · simp [hm] at h

/-- **Strict prefix**: a well-formed value's encoding followed by trailing bytes is not a whole
input (the trailing bytes are reported by `decode`, `decode_encode`). -/
theorem decodeExact_trailing (t : Tlv) (d m : Nat) (r : List UInt8) (hw : wf t = true)
    (hd : depth t ≤ d) (hr : r ≠ []) : decodeExact d m (encode t ++ r) = none := by
  have := decode_encode t d r hw hd
  unfold decodeExact decodeBounded
  rw [this]
  cases r with
  | nil => exact absurd rfl hr
  | cons _ _ => by_cases hm : (encode t).length ≤ m <;> simp [hm]

/-! ## Re-tagging the signed attributes -/

/-- Re-tagging changes only the identifier byte of a constructed value's encoding. -/
theorem encode_retag (id : UInt8) (ks : List Tlv) :
    encode (retag (.cons id ks)) = 0x31 :: (encode (.cons id ks)).tail := by
  simp [retag, encode]

/-- Re-tagging keeps well-formedness (`0x31`, universal SET, is a supported constructed
identifier). -/
theorem wf_retag (t : Tlv) (h : wf t = true) : wf (retag t) = true := by
  cases t with
  | prim id c => exact h
  | cons id ks =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [retag, wf, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by decide, by decide⟩, h.1.2⟩, h.2⟩

/-- Re-tagging keeps the depth. -/
theorem depth_retag (t : Tlv) : depth (retag t) = depth t := by
  cases t <;> rfl

/-- **The re-tag round trip**: the re-tagged encoding of a well-formed value decodes to the
re-tagged value (and the rest is reported). -/
theorem decode_encode_retag (t : Tlv) (d : Nat) (r : List UInt8) (hw : wf t = true)
    (hd : depth t ≤ d) : decode d (encode (retag t) ++ r) = some (retag t, r) :=
  decode_encode (retag t) d r (wf_retag t hw) (by rw [depth_retag]; exact hd)


end SafePdf.Spec.Der
