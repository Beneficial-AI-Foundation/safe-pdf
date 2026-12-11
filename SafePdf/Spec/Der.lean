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

## Typed values (task 14.16)

`Value` is what X.509 and CMS read out of primitive content: BOOLEAN, INTEGER as an `Int`, BIT
STRING (unused bits, bytes), OBJECT IDENTIFIER as its arcs, UTCTime and GeneralizedTime as
calendar fields (`TimeFields`). Each type has a decoder on content bytes and an encoder, with
both round trips (decode ∘ encode = id on encodable values; encode ∘ decode = id on content
that passes the DER rule `contentOk`), and the encoding passes `contentOk`:

* INTEGER — `decInt` (two's complement, big-endian) / `encInt` (minimal):
  `decInt_encInt` (every `Int`), `encInt_ok`, `encInt_decInt`;
* OBJECT IDENTIFIER — `decOid` (base-128 sub-identifiers, the first split as `40·a + b` with
  `a ∈ {0, 1, 2}`) / `encOid` (minimal): `decOid_encOid` (for `oidArcsOk` arcs), `encOid_ok`,
  `encOid_decOid`, `decOid_ok`;
* BOOLEAN — `decBool` / `encBool`: `decBool_encBool`, `encBool_ok`, `encBool_decBool`;
* BIT STRING — `decBits` / `encBits`: `decBits_encBits` (for `bitsOk` values: at most 7 unused
  bits, none for no bytes, zero padding), `encBits_ok`, `encBits_decBits`, `decBits_ok`;
* UTCTime `YYMMDDHHMMSSZ` (years 1950–2049) — `decUtc` / `encUtc`: `decUtc_encUtc`,
  `encUtc_ok`, `encUtc_decUtc`; GeneralizedTime `YYYYMMDDHHMMSSZ` (the form X.509 accepts: no
  fraction) — `decGen` / `encGen`: `decGen_encGen`, `encGen_ok`, `encGen_decGen`. Field
  ranges (month 1–12, …) are not DER's: they stay with X.509 (`Time.ofFields?`).

Together: `Value.toTlv` / `Value.ofTlv` with `Value.ofTlv_toTlv`, `Value.toTlv_ofTlv`,
`Value.wf_toTlv` and `Value.decode_encode`. The efficient accessors of `Core.Der` are proven
equal to these decoders on a node's content bytes (`Core.Der.Node.intVal_eq` and siblings).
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

/-! ## Typed values (task 14.16)

The values X.509 and CMS read out of primitive content, each with a decoder (`decInt`,
`decOid`, `decBool`, `decBits`, `decUtc`, `decGen`), an encoder and both round trips. -/

/-! ### INTEGER -/

/-- The big-endian fold from any accumulator. -/
theorem foldl_be_acc (l : List UInt8) (a : Nat) :
    l.foldl (fun a b => a * 256 + b.toNat) a = a * 256 ^ l.length + beNat l := by
  induction l generalizing a with
  | nil => simp [beNat]
  | cons b l ih =>
    simp only [List.foldl_cons, beNat, List.length_cons]
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    generalize 256 ^ l.length = P
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_assoc a 256 P, Nat.mul_comm 256 P]
    omega

/-- `beNat` of a list with one more byte in front. -/
theorem beNat_cons (a : UInt8) (l : List UInt8) :
    beNat (a :: l) = a.toNat * 256 ^ l.length + beNat l := by
  have := foldl_be_acc l (0 * 256 + a.toNat)
  simp only [Nat.zero_mul, Nat.zero_add] at this
  simp only [beNat, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact this

/-- The bytewise complement of a byte string (`255 - b`, i.e. `~~~b`). -/
def compl (l : List UInt8) : List UInt8 := l.map (fun b => 255 - b)

/-- A byte and its complement add up to 255. -/
theorem byte_compl_toNat : ∀ b : UInt8, (255 - b).toNat + b.toNat = 255 := by decide
/-- Complementing a byte twice gives it back. -/
theorem byte_compl_compl : ∀ b : UInt8, 255 - (255 - b) = b := by decide

/-- A byte string and its complement add up to `256 ^ length - 1`. -/
theorem beNat_compl (l : List UInt8) : beNat (compl l) + beNat l + 1 = 256 ^ l.length := by
  induction l using revInd with
  | h0 => simp [compl, beNat]
  | h1 l b ih =>
    simp only [compl, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [beNat_append, beNat_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have := byte_compl_toNat b
    omega

/-- Complementing twice gives the byte string back. -/
theorem compl_compl (l : List UInt8) : compl (compl l) = l := by
  simp [compl, List.map_map, Function.comp_def, byte_compl_compl]

/-- The complement has the same length. -/
theorem length_compl (l : List UInt8) : (compl l).length = l.length := by simp [compl]

/-- The complement of a non-empty byte string. -/
theorem compl_cons (a : UInt8) (l : List UInt8) : compl (a :: l) = (255 - a) :: compl l := rfl


/-- The first byte of the complement of a non-empty byte string. -/
theorem getD0_compl (l : List UInt8) (h : l ≠ []) : (compl l).getD 0 0 = 255 - l.getD 0 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- A number below 256 is one byte. -/
theorem beBytes_small {v : Nat} (h : v < 256) : beBytes v = [v.toUInt8] := by
  rw [beBytes_eq]; simp [h]

/-- The DER INTEGER content of a number: minimal two's complement (one `00` in front of a
non-negative number whose top bit is set; one `FF` in front of a negative one whose top bit is
clear). -/
def encInt (z : Int) : List UInt8 :=
  if 0 ≤ z then
    let b := beBytes z.toNat
    if 0x80 ≤ b.getD 0 0 then 0 :: b else b
  else
    let b := compl (beBytes (-z - 1).toNat)
    if b.getD 0 0 < 0x80 then 0xFF :: b else b

/-- **The value of DER INTEGER content**, two's complement big-endian (0 for empty content). -/
def decInt (c : List UInt8) : Int :=
  if 0x80 ≤ c.getD 0 0 then (beNat c : Int) - ((256 ^ c.length : Nat) : Int) else beNat c

/-- The INTEGER minimality rule by cases: non-empty, and the first nine bits not all equal. -/
def intMin : List UInt8 → Bool
  | [] => false
  | [_] => true
  | a :: b :: _ => !((a == 0 && b < 0x80) || (a == 0xFF && 0x80 ≤ b))

/-- The DER content rule of an INTEGER is `intMin`. -/
theorem contentOk_int (c : List UInt8) : contentOk 0x02 c = intMin c := by
  match c with
  | [] => rfl
  | [_] => simp [contentOk, contentOkV, listView, intMin]
  | a :: b :: r => simp [contentOk, contentOkV, listView, intMin]

/-- The complement of a byte is zero exactly for `FF`. -/
theorem byte_compl_zero : ∀ b : UInt8, (255 - b = 0) = (b = 0xFF) := by decide
/-- A byte with the top bit set is not zero. -/
theorem byte_ne_zero_of_hi : ∀ b : UInt8, 0x80 ≤ b → b ≠ 0 := by decide

/-- **decode ∘ encode = id** for INTEGER content. -/
theorem decInt_encInt (z : Int) : decInt (encInt z) = z := by
  unfold encInt
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    have hB := beNat_beBytes z.toNat
    by_cases hh : 0x80 ≤ (beBytes z.toNat).getD 0 0
    · simp only [hh, ↓reduceIte, decInt, List.getD_cons_zero, beNat_cons]
      simp [hB]; omega
    · simp only [hh, ↓reduceIte, decInt, hB]; omega
  · simp only [hz, ↓reduceIte]
    have hB := beNat_beBytes (-z - 1).toNat
    have hC := beNat_compl (beBytes (-z - 1).toNat)
    rw [hB] at hC
    generalize hc : compl (beBytes (-z - 1).toNat) = C at hC ⊢
    have hl : C.length = (beBytes (-z - 1).toNat).length := by rw [← hc, length_compl]
    by_cases hh : C.getD 0 0 < 0x80
    · simp only [hh, ↓reduceIte, decInt, List.getD_cons_zero, beNat_cons, List.length_cons]
      have : (0x80 : UInt8) ≤ 0xFF := by decide
      simp only [this, ↓reduceIte, UInt8.reduceToNat, Nat.pow_succ]
      rw [hl]; omega
    · simp only [hh, ↓reduceIte, decInt]
      have : (0x80 : UInt8) ≤ C.getD 0 0 := by
        rw [UInt8.lt_iff_toNat_lt] at hh; rw [UInt8.le_iff_toNat_le]; simp at hh ⊢; omega
      simp only [this, ↓reduceIte]
      rw [hl]; omega

/-- A `beBytes` string of two or more bytes does not start with `00`. -/
theorem beBytes_lead (v : Nat) : ∀ a b r, beBytes v = a :: b :: r → a ≠ 0 := by
  intro a b r h
  by_cases hs : v < 256
  · rw [beBytes_small hs] at h; simp at h
  · have := beBytes_head v (by omega)
    rw [h] at this; simpa using this

/-- The non-negative branch of `encInt` is minimal. -/
theorem intMin_pos (B : List UInt8) (h1 : B ≠ []) (h2 : ∀ a b r, B = a :: b :: r → a ≠ 0) :
    intMin (if 0x80 ≤ B.getD 0 0 then 0 :: B else B) = true := by
  match B, h1, h2 with
  | [x], _, _ =>
    by_cases hh : 0x80 ≤ x
    · simp [hh, intMin]
    · simp [hh, intMin]
  | a :: b :: r, _, h2 =>
    have hne := h2 a b r rfl
    by_cases hh : 0x80 ≤ a
    · simp [hh, intMin]
    · simp only [List.getD_cons_zero, hh, ↓reduceIte, intMin]
      have : a ≠ 0xFF := by intro h; subst h; exact hh (by decide)
      simp [this, hne]

/-- The negative branch of `encInt` is minimal on one byte. -/
theorem intMin_neg1 : ∀ x : UInt8,
    intMin (if (compl [x]).getD 0 0 < 0x80 then 0xFF :: compl [x] else compl [x]) = true := by
  decide

/-- The negative branch of `encInt` is minimal. -/
theorem intMin_neg (B : List UInt8) (h1 : B ≠ []) (h2 : ∀ a b r, B = a :: b :: r → a ≠ 0) :
    intMin (if (compl B).getD 0 0 < 0x80 then 0xFF :: compl B else compl B) = true := by
  match B, h1, h2 with
  | [x], _, _ => exact intMin_neg1 x
  | a :: b :: r, _, h2 =>
    have hne := h2 a b r rfl
    simp only [compl_cons, List.getD_cons_zero]
    by_cases hh : 255 - a < 0x80
    · simp only [hh, ↓reduceIte, intMin]
      have : ¬ (0x80 ≤ 255 - a) := by
        rw [UInt8.lt_iff_toNat_lt] at hh; rw [UInt8.le_iff_toNat_le]; simp at hh ⊢; omega
      simp [this]
    · simp only [hh, ↓reduceIte, intMin]
      have h0 : ¬ (255 - a = 0xFF) := by
        intro h; apply hne; have := byte_compl_compl a; rw [h] at this; rw [← this]; decide
      have h1 : ¬ (255 - a = 0) := by
        intro h; rw [byte_compl_zero] at h; subst h; exact hh (by decide)
      simp [h0, h1]

/-- **The encoding is DER**: `encInt` content passes the INTEGER content rule. -/
theorem encInt_ok (z : Int) : contentOk 0x02 (encInt z) = true := by
  rw [contentOk_int]
  unfold encInt
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    exact intMin_pos _ (beBytes_ne_nil _) (beBytes_lead _)
  · simp only [hz, ↓reduceIte]
    exact intMin_neg _ (beBytes_ne_nil _) (beBytes_lead _)

/-- The complement of a byte other than `FF` is not zero. -/
theorem byte_compl_ne_zero : ∀ b : UInt8, b ≠ 0xFF → 255 - b ≠ 0 := by decide
/-- A byte without the top bit is below `0x80`. -/
theorem byte_not_hi : ∀ b : UInt8, ¬ (0x80 ≤ b) → b < 0x80 := by decide

/-- **encode ∘ decode = id** on DER INTEGER content: minimal content is the encoding of its
value. -/
theorem encInt_decInt (c : List UInt8) (h : contentOk 0x02 c = true) : encInt (decInt c) = c := by
  rw [contentOk_int] at h
  match c, h with
  | a :: rest, h =>
  by_cases ha : 0x80 ≤ a
  · -- negative
    have hlt := beNat_lt (a :: rest)
    have hcm := beNat_compl (a :: rest)
    have hd : decInt (a :: rest) = (beNat (a :: rest) : Int) - ((256 ^ (a :: rest).length : Nat) : Int) := by
      simp [decInt, ha]
    rw [hd]
    unfold encInt
    have hneg : ¬ (0 ≤ (beNat (a :: rest) : Int) - ((256 ^ (a :: rest).length : Nat) : Int)) := by
      omega
    simp only [hneg, ↓reduceIte]
    have hm : (-((beNat (a :: rest) : Int) - ((256 ^ (a :: rest).length : Nat) : Int)) - 1).toNat =
        beNat (compl (a :: rest)) := by omega
    rw [hm]
    by_cases hF : a = 0xFF
    · subst hF
      match rest, h with
      | [], _ =>
        rw [show beNat (compl [0xFF]) = 0 by decide, beBytes_small (by decide)]; decide
      | b :: r, h =>
        simp only [intMin] at h
        have hb : b < 0x80 := by
          simp only [Bool.not_or, Bool.and_eq_true, Bool.not_and, Bool.not_eq_true',
            beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_false_iff_not] at h
          exact byte_not_hi b h.2
        have e1 : compl ((0xFF : UInt8) :: b :: r) = 0 :: compl (b :: r) := rfl
        rw [e1, beNat_cons]
        simp only [UInt8.reduceToNat, Nat.zero_mul, Nat.zero_add]
        rw [beBytes_beNat _ (by simp [compl]) (by
          rw [getD0_compl _ (by simp)]; exact byte_compl_ne_zero b (by
            intro h; subst h; exact absurd hb (by decide)))]
        rw [compl_compl]
        simp [hb]
    · rw [beBytes_beNat _ (by simp [compl]) (by
        rw [getD0_compl _ (by simp)]; exact byte_compl_ne_zero a hF)]
      rw [compl_compl]
      have : ¬ ((a :: rest).getD 0 0 < 0x80) := by
        simp only [List.getD_cons_zero]; intro h'; exact absurd ha (by
          rw [UInt8.lt_iff_toNat_lt] at h'; rw [UInt8.le_iff_toNat_le]; simp at h' ⊢; omega)
      simp only [this, ↓reduceIte]
  · -- non-negative
    have hd : decInt (a :: rest) = (beNat (a :: rest) : Int) := by simp [decInt, ha]
    rw [hd]
    unfold encInt
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    by_cases h0 : a = 0
    · subst h0
      match rest, h with
      | [], _ =>
        rw [show beNat [0] = 0 by decide, beBytes_small (by decide)]; decide
      | b :: r, h =>
        simp only [intMin] at h
        have hb : 0x80 ≤ b := by
          simp only [beq_self_eq_true, Bool.true_and, Bool.not_or, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact Classical.byContradiction fun hc => h.1 (byte_not_hi b hc)
        rw [beNat_cons]
        simp only [UInt8.reduceToNat, Nat.zero_mul, Nat.zero_add]
        rw [beBytes_beNat _ (by simp) (by simpa using byte_ne_zero_of_hi b hb)]
        simp [hb]
    · rw [beBytes_beNat _ (by simp) (by simpa using h0)]
      simp [ha]

/-! ### OBJECT IDENTIFIER -/

/-- One step of reading OBJECT IDENTIFIER sub-identifiers (state: the finished
sub-identifiers, last first, and the one being read): a byte below `0x80` ends the current
sub-identifier, any other byte adds seven bits to it. -/
def arcStep (s : List Nat × Nat) (b : UInt8) : List Nat × Nat :=
  if b < 0x80 then ((s.2 * 128 + (b &&& 0x7f).toNat) :: s.1, 0)
  else (s.1, s.2 * 128 + (b &&& 0x7f).toNat)

/-- The sub-identifiers of OBJECT IDENTIFIER content (an unterminated last one is dropped). -/
def subIds (c : List UInt8) : List Nat := (c.foldl arcStep ([], 0)).1.reverse

/-- The arcs from the sub-identifiers: the first sub-identifier `40·a + b` is split into the
first two arcs, `a` being 0, 1 or 2 (X.690 §8.19.4). -/
def splitFirst : List Nat → List Nat
  | [] => []
  | a :: rest =>
    if a < 40 then 0 :: a :: rest else if a < 80 then 1 :: (a - 40) :: rest
    else 2 :: (a - 80) :: rest

/-- **The arcs of OBJECT IDENTIFIER content.** -/
def decOid (c : List UInt8) : List Nat := splitFirst (subIds c)

/-- The high groups of a sub-identifier: its base-128 digits above the last one, most
significant first, each with the continuation bit (`0x80`) set; none for 0. -/
def b128Hi (v : Nat) : List UInt8 :=
  if v = 0 then [] else b128Hi (v / 128) ++ [(v % 128 + 128).toUInt8]
termination_by v
decreasing_by omega

/-- The minimal base-128 encoding of a sub-identifier: the high groups, then the last seven
bits without the continuation bit. -/
def b128 (v : Nat) : List UInt8 := b128Hi (v / 128) ++ [(v % 128).toUInt8]

/-- The encodings of a list of sub-identifiers, concatenated. -/
def encSubIds : List Nat → List UInt8
  | [] => []
  | v :: vs => b128 v ++ encSubIds vs

/-- The sub-identifiers of a list of arcs: the first two arcs joined as `40·a + b`. -/
def joinFirst : List Nat → List Nat
  | a :: b :: rest => (40 * a + b) :: rest
  | l => l

/-- **The OBJECT IDENTIFIER content of a list of arcs.** -/
def encOid (arcs : List Nat) : List UInt8 := encSubIds (joinFirst arcs)

/-- **Encodable arcs** (X.690 §8.19.4): at least two; the first is 0, 1 or 2, and the second is
below 40 when the first is 0 or 1. -/
def oidArcsOk : List Nat → Bool
  | a :: b :: _ => a ≤ 2 && (a == 2 || b < 40)
  | _ => false

/-- The value of a group of continuation bytes (the low seven bits of each, big-endian). -/
def b128Val (h : List UInt8) : Nat := h.foldl (fun a b => a * 128 + (b &&& 0x7f).toNat) 0

/-- Unfolding equation of `b128Hi`. -/
theorem b128Hi_eq (v : Nat) :
    b128Hi v = if v = 0 then [] else b128Hi (v / 128) ++ [(v % 128 + 128).toUInt8] := by
  rw [b128Hi]

/-- Facts about a continuation byte `x + 128`, for `x < 128`. -/
theorem byte_hi_facts : ∀ x : Fin 128,
    ¬ ((x.val + 128).toUInt8 < 0x80) ∧ (((x.val + 128).toUInt8 &&& 0x7f).toNat = x.val) ∧
    ((x.val + 128).toUInt8 == 0x80) = (x.val == 0) := by decide

/-- Facts about a final byte `x`, for `x < 128`. -/
theorem byte_lo_facts : ∀ x : Fin 128,
    x.val.toUInt8 < 0x80 ∧ ((x.val.toUInt8 &&& 0x7f).toNat = x.val) := by decide

/-- A byte below `0x80` is not `0x80`. -/
theorem byte_lt_ne80 : ∀ b : UInt8, b < 0x80 → (b == 0x80) = false := by decide

/-- Reading a continuation byte adds its seven bits to the pending sub-identifier. -/
theorem arcStep_hi (acc : List Nat) (cur : Nat) {x : Nat} (hx : x < 128) :
    arcStep (acc, cur) (x + 128).toUInt8 = (acc, cur * 128 + x) := by
  have f1 : ¬ ((x + 128).toUInt8 < 0x80) := (byte_hi_facts ⟨x, hx⟩).1
  have f2 : ((x + 128).toUInt8 &&& 0x7f).toNat = x := (byte_hi_facts ⟨x, hx⟩).2.1
  unfold arcStep; simp only [f1, ↓reduceIte, f2]

/-- Reading a final byte finishes the pending sub-identifier. -/
theorem arcStep_lo (acc : List Nat) (cur : Nat) {x : Nat} (hx : x < 128) :
    arcStep (acc, cur) x.toUInt8 = ((cur * 128 + x) :: acc, 0) := by
  have f1 : x.toUInt8 < 0x80 := (byte_lo_facts ⟨x, hx⟩).1
  have f2 : (x.toUInt8 &&& 0x7f).toNat = x := (byte_lo_facts ⟨x, hx⟩).2
  unfold arcStep; simp only [f1, ↓reduceIte, f2]

/-- Reading the high groups of `v` leaves `v` pending. -/
theorem foldl_b128Hi (acc : List Nat) (v : Nat) :
    (b128Hi v).foldl arcStep (acc, 0) = (acc, v) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [b128Hi_eq]
    split
    · simp_all
    · rw [List.foldl_append, ih _ (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [arcStep_hi _ _ (by omega)]
      congr 1; omega

/-- Reading the encoding of one sub-identifier pushes it. -/
theorem foldl_b128 (acc : List Nat) (v : Nat) :
    (b128 v).foldl arcStep (acc, 0) = (v :: acc, 0) := by
  unfold b128
  rw [List.foldl_append, foldl_b128Hi]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [arcStep_lo _ _ (by omega)]
  congr 2; omega

/-- Reading the encoding of sub-identifiers pushes them all. -/
theorem foldl_encSubIds (acc : List Nat) (vs : List Nat) :
    (encSubIds vs).foldl arcStep (acc, 0) = (vs.reverse ++ acc, 0) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih => simp [encSubIds, List.foldl_append, foldl_b128, ih]

/-- **Sub-identifiers round trip**, encode then read. -/
theorem subIds_encSubIds (vs : List Nat) : subIds (encSubIds vs) = vs := by
  simp [subIds, foldl_encSubIds]

/-- The OBJECT IDENTIFIER scan over the high groups: no `0x80` group starts it, and the state
says whether a sub-identifier starts next. -/
theorem foldl_oidStep_b128Hi (v : Nat) :
    (b128Hi v).foldl oidStep (true, true) = (decide (v = 0), true) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [b128Hi_eq]
    split
    · simp_all
    · rename_i hv
      rw [List.foldl_append, ih _ (by omega)]
      have f1 : ¬ ((v % 128 + 128).toUInt8 < 0x80) := (byte_hi_facts ⟨v % 128, by omega⟩).1
      have f3 : ((v % 128 + 128).toUInt8 == 0x80) = (v % 128 == 0) :=
        (byte_hi_facts ⟨v % 128, by omega⟩).2.2
      simp only [List.foldl_cons, List.foldl_nil, oidStep, f1, decide_false, f3]
      by_cases h : v / 128 = 0
      · simp [h, hv, show v % 128 = v by omega]
      · simp [h, hv]

/-- The OBJECT IDENTIFIER scan accepts one encoded sub-identifier. -/
theorem foldl_oidStep_b128 (v : Nat) : (b128 v).foldl oidStep (true, true) = (true, true) := by
  unfold b128
  rw [List.foldl_append, foldl_oidStep_b128Hi]
  have f1 : (v % 128).toUInt8 < 0x80 := (byte_lo_facts ⟨v % 128, by omega⟩).1
  simp only [List.foldl_cons, List.foldl_nil, oidStep, f1, decide_true]
  simp [byte_lt_ne80 _ f1]

/-- The DER content rule of an OBJECT IDENTIFIER, without the view: non-empty, the last byte
ends a sub-identifier, no sub-identifier starts with `0x80`. -/
theorem contentOk_oid (c : List UInt8) : contentOk 0x06 c =
    (!c.isEmpty && decide (c.getD (c.length - 1) 0 < 0x80) && (c.foldl oidStep (true, true)).2) := by
  cases c with
  | nil => rfl
  | cons a r => simp [contentOk, contentOkV, listView]

/-- The OBJECT IDENTIFIER scan accepts encoded sub-identifiers. -/
theorem foldl_encSubIds_oidStep (vs : List Nat) :
    (encSubIds vs).foldl oidStep (true, true) = (true, true) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [encSubIds, List.foldl_append, foldl_oidStep_b128, ih]

/-- The encoding of at least one sub-identifier ends with a byte below `0x80`. -/
theorem encSubIds_last : ∀ vs : List Nat, vs ≠ [] →
    ∃ X x, encSubIds vs = X ++ [x] ∧ x < 0x80
  | [], h => absurd rfl h
  | [v], _ => ⟨b128Hi (v / 128), (v % 128).toUInt8, by simp [encSubIds, b128],
      (byte_lo_facts ⟨v % 128, by omega⟩).1⟩
  | v :: w :: ws, _ => by
    obtain ⟨X, x, h1, h2⟩ := encSubIds_last (w :: ws) (by simp)
    exact ⟨b128 v ++ X, x, by simp only [encSubIds] at h1 ⊢; rw [h1]; simp, h2⟩

/-- The last byte of `X ++ [x]` is `x`. -/
theorem getD_last_append (X : List UInt8) (x : UInt8) :
    (X ++ [x]).getD ((X ++ [x]).length - 1) 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- **The encoding is DER**: the sub-identifiers of at least one arc encode to content that
passes the OBJECT IDENTIFIER rule. -/
theorem encSubIds_ok (vs : List Nat) (h : vs ≠ []) : contentOk 0x06 (encSubIds vs) = true := by
  rw [contentOk_oid, foldl_encSubIds_oidStep]
  obtain ⟨X, x, h1, h2⟩ := encSubIds_last vs h
  rw [h1, getD_last_append]
  simp [h2]

/-- A continuation byte is its low seven bits plus 128; it is not `0x80` iff they are not zero. -/
theorem byte_hi_lo : ∀ b : UInt8, 0x80 ≤ b → ((b &&& 0x7f).toNat + 128).toUInt8 = b ∧
    (b ≠ 0x80 → 0 < (b &&& 0x7f).toNat) := by decide

/-- A byte below `0x80` is its low seven bits. -/
theorem byte_lo_lo : ∀ b : UInt8, b < 0x80 → (b &&& 0x7f).toNat.toUInt8 = b ∧
    (b &&& 0x7f).toNat < 128 := by decide

/-- The low seven bits of a byte are below 128. -/
theorem byte_and_lt : ∀ b : UInt8, (b &&& 0x7f).toNat < 128 := by decide

/-- `b128Val` of a group with one more byte at the end. -/
theorem b128Val_append (h : List UInt8) (b : UInt8) :
    b128Val (h ++ [b]) = b128Val h * 128 + (b &&& 0x7f).toNat := by
  simp [b128Val, List.foldl_append]

/-- The base-128 fold never decreases its accumulator. -/
theorem foldl_b128_ge (l : List UInt8) (a : Nat) :
    a ≤ l.foldl (fun a b => a * 128 + (b &&& 0x7f).toNat) a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.foldl_cons]; exact Nat.le_trans (by omega) (ih _)

/-- A group of continuation bytes not starting with `0x80` has a positive value. -/
theorem b128Val_pos {h : List UInt8} (hne : h ≠ []) (hhi : ∀ b ∈ h, 0x80 ≤ b)
    (h0 : h.getD 0 0 ≠ 0x80) : 0 < b128Val h := by
  cases h with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only [List.getD_cons_zero] at h0
    have := (byte_hi_lo a (hhi a (by simp))).2 h0
    have := foldl_b128_ge l (0 * 128 + (a &&& 0x7f).toNat)
    simp only [b128Val, List.foldl_cons]; omega

/-- A minimal group of continuation bytes is the high-group encoding of its value. -/
theorem b128Hi_b128Val (h : List UInt8) : (∀ b ∈ h, 0x80 ≤ b) → h.getD 0 0 ≠ 0x80 →
    b128Hi (b128Val h) = h := by
  induction h using revInd with
  | h0 => intro _ _; rw [b128Hi_eq]; rfl
  | h1 h x ih =>
    intro hhi h0
    have hx : 0x80 ≤ x := hhi x (by simp)
    have hhi' : ∀ b ∈ h, 0x80 ≤ b := fun b hb => hhi b (by simp [hb])
    obtain ⟨e1, e2⟩ := byte_hi_lo x hx
    have hpos : 0 < b128Val (h ++ [x]) := by
      rw [b128Val_append]
      by_cases hn : h = []
      · subst hn; simp only [List.nil_append, List.getD_cons_zero] at h0
        have := e2 h0; omega
      · have := b128Val_pos hn hhi' (by rwa [getD0_append _ hn] at h0); omega
    rw [b128Hi_eq]
    simp only [show ¬ (b128Val (h ++ [x]) = 0) by omega, ↓reduceIte]
    rw [b128Val_append]
    have hlt := byte_and_lt x
    rw [show (b128Val h * 128 + (x &&& 0x7f).toNat) / 128 = b128Val h by omega,
      show (b128Val h * 128 + (x &&& 0x7f).toNat) % 128 = (x &&& 0x7f).toNat by omega, e1]
    by_cases hn : h = []
    · subst hn; rw [b128Val, List.foldl_nil, b128Hi_eq]; rfl
    · rw [ih hhi' (by rwa [getD0_append _ hn] at h0)]

/-- A minimal group ended by a byte below `0x80` is the encoding of its value. -/
theorem b128_group (h : List UInt8) (b : UInt8) (hhi : ∀ b ∈ h, 0x80 ≤ b)
    (h0 : h.getD 0 0 ≠ 0x80) (hb : b < 0x80) :
    b128 (b128Val h * 128 + (b &&& 0x7f).toNat) = h ++ [b] := by
  obtain ⟨e1, e2⟩ := byte_lo_lo b hb
  unfold b128
  rw [show (b128Val h * 128 + (b &&& 0x7f).toNat) / 128 = b128Val h by omega,
    show (b128Val h * 128 + (b &&& 0x7f).toNat) % 128 = (b &&& 0x7f).toNat by omega, e1,
    b128Hi_b128Val h hhi h0]

/-- Once the OBJECT IDENTIFIER scan has failed it stays failed. -/
theorem foldl_oidStep_false (c : List UInt8) (s : Bool) :
    (c.foldl oidStep (s, false)).2 = false := by
  induction c generalizing s with
  | nil => rfl
  | cons b c ih => simp only [List.foldl_cons, oidStep, Bool.false_and]; exact ih _

/-- `encSubIds` of an append. -/
theorem encSubIds_append (a b : List Nat) : encSubIds (a ++ b) = encSubIds a ++ encSubIds b := by
  induction a with
  | nil => rfl
  | cons v a ih => simp [encSubIds, ih]

/-- The last byte of a non-empty list is the last byte of its tail. -/
theorem getD_last_cons (b : UInt8) (c : List UInt8) (h : c ≠ []) :
    (b :: c).getD ((b :: c).length - 1) 0 = c.getD (c.length - 1) 0 := by
  cases c with
  | nil => exact absurd rfl h
  | cons x c => simp

/-- **The sub-identifier reader, inverted**: from a pending minimal group `h`, reading valid
OBJECT IDENTIFIER bytes `c` and re-encoding what was read gives back `h ++ c`. -/
theorem encSubIds_foldl : ∀ (c h : List UInt8) (acc : List Nat),
    (∀ b ∈ h, 0x80 ≤ b) → h.getD 0 0 ≠ 0x80 → (c = [] → h = []) →
    (c ≠ [] → c.getD (c.length - 1) 0 < 0x80) →
    (c.foldl oidStep (h.isEmpty, true)).2 = true →
    encSubIds (c.foldl arcStep (acc, b128Val h)).1.reverse = encSubIds acc.reverse ++ h ++ c := by
  intro c
  induction c with
  | nil => intro h acc _ _ hn _ _; rw [hn rfl]; simp
  | cons b c ih =>
    intro h acc hhi h0 _ hlast hscan
    simp only [List.foldl_cons] at hscan ⊢
    have hok : (h.isEmpty && b == 0x80) = false := by
      cases hq : (h.isEmpty && b == 0x80)
      · rfl
      · simp only [oidStep, hq, Bool.not_true, Bool.and_false] at hscan
        rw [foldl_oidStep_false] at hscan; exact absurd hscan (by simp)
    simp only [oidStep, hok, Bool.not_false, Bool.and_true] at hscan
    by_cases hb : b < 0x80
    · have hst : arcStep (acc, b128Val h) b = ((b128Val h * 128 + (b &&& 0x7f).toNat) :: acc,
          b128Val []) := by simp [arcStep, hb, b128Val]
      rw [hst]
      have hlast' : c ≠ [] → c.getD (c.length - 1) 0 < 0x80 := fun hc => by
        rw [← getD_last_cons b c hc]; exact hlast (by simp)
      rw [ih [] _ (by simp) (by simp) (fun _ => rfl) hlast' (by simpa [hb] using hscan)]
      simp only [List.reverse_cons, encSubIds_append, encSubIds, List.append_nil,
        b128_group h b hhi h0 hb]
      simp
    · have hhb : 0x80 ≤ b := by
        rw [UInt8.lt_iff_toNat_lt] at hb; rw [UInt8.le_iff_toNat_le]; simp at hb ⊢; omega
      have hst : arcStep (acc, b128Val h) b = (acc, b128Val (h ++ [b])) := by
        simp [arcStep, hb, b128Val_append]
      rw [hst]
      have hc : c ≠ [] := by
        rintro rfl; exact hb (by simpa using hlast (by simp))
      have hhi' : ∀ x ∈ h ++ [b], 0x80 ≤ x := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hhi x hx
        · exact hhb
      have h0' : (h ++ [b]).getD 0 0 ≠ 0x80 := by
        by_cases hn : h = []
        · subst hn; simp only [List.isEmpty_nil, Bool.true_and, beq_eq_false_iff_ne] at hok
          simpa using hok
        · rwa [getD0_append _ hn]
      rw [ih (h ++ [b]) acc hhi' h0' (fun h' => absurd h' hc)
        (fun _ => by rw [← getD_last_cons b c hc]; exact hlast (by simp))
        (by rw [show (h ++ [b]).isEmpty = false by cases h <;> rfl]; simpa [hb] using hscan)]
      simp

/-- **Sub-identifiers round trip**, read then encode: valid OBJECT IDENTIFIER content is the
encoding of its sub-identifiers. -/
theorem encSubIds_subIds (c : List UInt8) (h : contentOk 0x06 c = true) :
    encSubIds (subIds c) = c := by
  rw [contentOk_oid] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hne, hl⟩, hs⟩ := h
  have := encSubIds_foldl c [] [] (by simp) (by simp) (fun _ => rfl) (fun _ => hl) hs
  simpa [subIds, b128Val, encSubIds] using this

/-- Joining the first two arcs inverts splitting them. -/
theorem joinFirst_splitFirst (l : List Nat) : joinFirst (splitFirst l) = l := by
  match l with
  | [] => rfl
  | a :: rest =>
    simp only [splitFirst]
    split
    · simp [joinFirst]
    · split
      · simp [joinFirst]; omega
      · simp [joinFirst]; omega

/-- Splitting the first sub-identifier inverts joining encodable arcs. -/
theorem splitFirst_joinFirst (arcs : List Nat) (h : oidArcsOk arcs = true) :
    splitFirst (joinFirst arcs) = arcs := by
  match arcs, h with
  | a :: b :: rest, h =>
    simp only [oidArcsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [joinFirst, splitFirst]
    rcases h2 with rfl | h2
    · simp only [show ¬ (40 * 2 + b < 40) by omega, show ¬ (40 * 2 + b < 80) by omega,
        ↓reduceIte]; simp
    · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [h2]
      · simp only [show ¬ (40 * 1 + b < 40) by omega, show 40 * 1 + b < 80 by omega, ↓reduceIte]
        simp
      · simp only [show ¬ (40 * 2 + b < 40) by omega, show ¬ (40 * 2 + b < 80) by omega,
          ↓reduceIte]; simp

/-- Encodable arcs give at least one sub-identifier. -/
theorem joinFirst_ne_nil (arcs : List Nat) (h : oidArcsOk arcs = true) : joinFirst arcs ≠ [] := by
  match arcs, h with
  | _ :: _ :: _, _ => simp [joinFirst]

/-- **decode ∘ encode = id** for OBJECT IDENTIFIER content: encodable arcs read back. -/
theorem decOid_encOid (arcs : List Nat) (h : oidArcsOk arcs = true) :
    decOid (encOid arcs) = arcs := by
  rw [decOid, encOid, subIds_encSubIds, splitFirst_joinFirst arcs h]

/-- **The encoding is DER**: encodable arcs give content passing the OBJECT IDENTIFIER rule. -/
theorem encOid_ok (arcs : List Nat) (h : oidArcsOk arcs = true) :
    contentOk 0x06 (encOid arcs) = true :=
  encSubIds_ok _ (joinFirst_ne_nil arcs h)

/-- **encode ∘ decode = id** on OBJECT IDENTIFIER content: valid content is the encoding of
its arcs. -/
theorem encOid_decOid (c : List UInt8) (h : contentOk 0x06 c = true) : encOid (decOid c) = c := by
  rw [encOid, decOid, joinFirst_splitFirst, encSubIds_subIds c h]

/-- The arcs of valid OBJECT IDENTIFIER content are encodable. -/
theorem decOid_ok (c : List UInt8) (h : contentOk 0x06 c = true) : oidArcsOk (decOid c) = true := by
  have he := encSubIds_subIds c h
  have hne : subIds c ≠ [] := by
    intro h0
    rw [h0] at he
    rw [contentOk_oid, ← he] at h
    simp [encSubIds] at h
  unfold decOid
  match subIds c, hne with
  | a :: rest, _ =>
    simp only [splitFirst]
    split
    · simp [oidArcsOk]; omega
    · split
      · simp [oidArcsOk]; omega
      · simp [oidArcsOk]

/-! ### BOOLEAN -/

/-- **The value of BOOLEAN content** (DER: `FF` is true, `00` false). -/
def decBool (c : List UInt8) : Bool := c.getD 0 0 == 0xFF

/-- The BOOLEAN content of a value. -/
def encBool (b : Bool) : List UInt8 := [if b then 0xFF else 0]

/-- **decode ∘ encode = id** for BOOLEAN content. -/
theorem decBool_encBool (b : Bool) : decBool (encBool b) = b := by cases b <;> rfl

/-- **The encoding is DER**: `encBool` passes the BOOLEAN content rule. -/
theorem encBool_ok (b : Bool) : contentOk 0x01 (encBool b) = true := by cases b <;> decide

/-- **encode ∘ decode = id** on BOOLEAN content. -/
theorem encBool_decBool (c : List UInt8) (h : contentOk 0x01 c = true) :
    encBool (decBool c) = c := by
  match c, h with
  | [x], h =>
    simp [contentOk, contentOkV, listView] at h
    rcases h with rfl | rfl <;> rfl
  | [], h => simp [contentOk, contentOkV, listView] at h
  | _ :: _ :: _, h => simp [contentOk, contentOkV, listView] at h

/-! ### BIT STRING -/

/-- **The value of BIT STRING content**: the number of unused bits (the first byte) and the
bytes holding the bits. -/
def decBits (c : List UInt8) : Nat × List UInt8 :=
  match c with
  | [] => (0, [])
  | u :: r => (u.toNat, r)

/-- The BIT STRING content of a value. -/
def encBits (v : Nat × List UInt8) : List UInt8 := v.1.toUInt8 :: v.2

/-- **An encodable BIT STRING value** (X.690 §11.2): at most 7 unused bits, none when there are
no bytes, and the unused bits of the last byte zero. -/
def bitsOk (v : Nat × List UInt8) : Bool :=
  v.1 ≤ 7 &&
    (if v.2 = [] then v.1 == 0
     else v.2.getD (v.2.length - 1) 0 &&& ((1 <<< v.1.toUInt8) - 1) == 0)

/-- A byte is zero iff its number is. -/
theorem byte_beq_zero : ∀ u : UInt8, (u == 0) = (u.toNat == 0) := by decide

/-- The DER content rule of a BIT STRING is `bitsOk` of its value (for non-empty content). -/
theorem contentOk_bits (u : UInt8) (r : List UInt8) :
    contentOk 0x03 (u :: r) = bitsOk (u.toNat, r) := by
  have hu : u.toNat.toUInt8 = u := by simp
  cases r with
  | nil => simp [contentOk, contentOkV, listView, bitsOk, UInt8.le_iff_toNat_le, byte_beq_zero]
  | cons x r =>
    simp [contentOk, contentOkV, listView, bitsOk, UInt8.le_iff_toNat_le, hu]

/-- **decode ∘ encode = id** for BIT STRING content. -/
theorem decBits_encBits (v : Nat × List UInt8) (h : bitsOk v = true) : decBits (encBits v) = v := by
  have : v.1 ≤ 7 := by simp [bitsOk] at h; exact h.1
  obtain ⟨u, r⟩ := v
  simp only at this
  simp [decBits, encBits]; omega

/-- **The encoding is DER**: an encodable value passes the BIT STRING content rule. -/
theorem encBits_ok (v : Nat × List UInt8) (h : bitsOk v = true) :
    contentOk 0x03 (encBits v) = true := by
  have hv := decBits_encBits v h
  unfold encBits at hv ⊢
  rw [contentOk_bits]
  simp only [decBits] at hv
  rw [hv]; exact h

/-- **encode ∘ decode = id** on BIT STRING content. -/
theorem encBits_decBits (c : List UInt8) (h : contentOk 0x03 c = true) :
    encBits (decBits c) = c := by
  match c, h with
  | [], h => simp [contentOk, contentOkV, listView] at h
  | u :: r, _ => simp [decBits, encBits]

/-- The value of valid BIT STRING content is encodable. -/
theorem decBits_ok (c : List UInt8) (h : contentOk 0x03 c = true) : bitsOk (decBits c) = true := by
  match c, h with
  | [], h => simp [contentOk, contentOkV, listView] at h
  | u :: r, h => rw [contentOk_bits] at h; exact h

/-! ### UTCTime and GeneralizedTime -/

/-- The calendar fields of a UTCTime or GeneralizedTime (UTC; whole seconds). DER checks only
the shape (digits, `Z`); the ranges are left to X.509 (`Core.Sig.X509.Time.ofFields?`). -/
structure TimeFields where
  /-- The year (UTCTime: 1950–2049; GeneralizedTime: 0–9999). -/
  year : Nat
  /-- The month field. -/
  month : Nat
  /-- The day field. -/
  day : Nat
  /-- The hour field. -/
  hour : Nat
  /-- The minute field. -/
  minute : Nat
  /-- The second field. -/
  second : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The value of an ASCII digit byte. -/
def dig (b : UInt8) : Nat := b.toNat - 48

/-- The two-digit decimal number at index `i` (as `Core.Sig.X509.dig2` reads it). -/
def dig2L (c : List UInt8) (i : Nat) : Nat := dig (c.getD i 0) * 10 + dig (c.getD (i + 1) 0)

/-- Two decimal digits of a number below 100. -/
def enc2 (v : Nat) : List UInt8 := [(48 + v / 10 % 10).toUInt8, (48 + v % 10).toUInt8]

/-- The UTCTime year of a two-digit year (RFC 5280 §4.1.2.5.1: 50–99 are 19xx, 00–49 20xx). -/
def utcYear (yy : Nat) : Nat := if yy < 50 then 2000 + yy else 1900 + yy

/-- **The fields of UTCTime content** `YYMMDDHHMMSSZ`. -/
def decUtc (c : List UInt8) : TimeFields :=
  ⟨utcYear (dig2L c 0), dig2L c 2, dig2L c 4, dig2L c 6, dig2L c 8, dig2L c 10⟩

/-- The UTCTime content of calendar fields. -/
def encUtc (t : TimeFields) : List UInt8 :=
  enc2 (t.year % 100) ++ enc2 t.month ++ enc2 t.day ++ enc2 t.hour ++ enc2 t.minute ++
    enc2 t.second ++ [0x5A]

/-- **Fields a UTCTime can carry**: year 1950–2049, every other field two digits. -/
def utcOk (t : TimeFields) : Bool :=
  1950 ≤ t.year && t.year < 2050 && t.month < 100 && t.day < 100 && t.hour < 100 &&
    t.minute < 100 && t.second < 100

/-- **The fields of GeneralizedTime content** `YYYYMMDDHHMMSSZ` (the form RFC 5280 §4.1.2.5.2
and X.509 accept: no fractional seconds). -/
def decGen (c : List UInt8) : TimeFields :=
  ⟨dig2L c 0 * 100 + dig2L c 2, dig2L c 4, dig2L c 6, dig2L c 8, dig2L c 10, dig2L c 12⟩

/-- The GeneralizedTime content (`YYYYMMDDHHMMSSZ`) of calendar fields. -/
def encGen (t : TimeFields) : List UInt8 :=
  enc2 (t.year / 100) ++ enc2 (t.year % 100) ++ enc2 t.month ++ enc2 t.day ++ enc2 t.hour ++
    enc2 t.minute ++ enc2 t.second ++ [0x5A]

/-- **Fields a GeneralizedTime without fraction can carry**: year below 10000, every other field
two digits. -/
def genOk (t : TimeFields) : Bool :=
  t.year < 10000 && t.month < 100 && t.day < 100 && t.hour < 100 && t.minute < 100 &&
    t.second < 100

/-- A digit byte is `48` plus its value, below 10. -/
theorem byte_digit : ∀ b : UInt8, isDigit b = true → (48 + dig b).toUInt8 = b ∧ dig b < 10 := by
  decide

/-- `48 + v` is a digit byte of value `v`, for `v < 10`. -/
theorem digit_enc : ∀ v : Fin 10,
    isDigit (48 + v.val).toUInt8 = true ∧ dig (48 + v.val).toUInt8 = v.val := by decide

/-- `48 + v` is a digit byte, for `v < 10`. -/
theorem isDigit_enc {v : Nat} (h : v < 10) : isDigit (48 + v).toUInt8 = true := (digit_enc ⟨v, h⟩).1
/-- The value of the digit byte `48 + v` is `v`, for `v < 10`. -/
theorem dig_enc {v : Nat} (h : v < 10) : dig (48 + v).toUInt8 = v := (digit_enc ⟨v, h⟩).2

/-- `48 + v % 10` is a digit byte (in `simp` normal form). -/
theorem isDigit_mod (v : Nat) : isDigit (48 + UInt8.ofNat (v % 10)) = true := by
  have := isDigit_enc (Nat.mod_lt v (show 0 < 10 by decide)); simpa using this

/-- Two digit bytes are the two-digit encoding of their value. -/
theorem enc2_dig {x y : UInt8} (hx : isDigit x = true) (hy : isDigit y = true) :
    enc2 (dig x * 10 + dig y) = [x, y] := by
  obtain ⟨ex, lx⟩ := byte_digit x hx
  obtain ⟨ey, ly⟩ := byte_digit y hy
  unfold enc2
  rw [show (dig x * 10 + dig y) / 10 % 10 = dig x by omega,
    show (dig x * 10 + dig y) % 10 = dig y by omega, ex, ey]

/-- The value of two digit bytes is below 100. -/
theorem dig2_lt {x y : UInt8} (hx : isDigit x = true) (hy : isDigit y = true) :
    dig x * 10 + dig y < 100 := by
  have := (byte_digit x hx).2; have := (byte_digit y hy).2; omega

/-- The UTCTime year gives back its two digits. -/
theorem utcYear_mod {v : Nat} (h : v < 100) : utcYear v % 100 = v := by
  unfold utcYear; split <;> omega

/-- The UTCTime year of two digits is 1950–2049. -/
theorem utcYear_range {v : Nat} (h : v < 100) : 1950 ≤ utcYear v ∧ utcYear v < 2050 := by
  unfold utcYear; split <;> omega

/-- A list of length `n + 1` is a byte followed by a list of length `n`. -/
theorem cons_of_length {c : List UInt8} {n : Nat} (h : c.length = n + 1) :
    ∃ b c', c = b :: c' ∧ c'.length = n := by
  cases c with
  | nil => simp at h
  | cons b c' => exact ⟨b, c', rfl, by simpa using h⟩

/-- **decode ∘ encode = id** for UTCTime content. -/
theorem decUtc_encUtc (t : TimeFields) (h : utcOk t = true) : decUtc (encUtc t) = t := by
  obtain ⟨y, mo, d, hh, mi, s⟩ := t
  simp only [utcOk, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [decUtc, encUtc, enc2, dig2L, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega),
    dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega),
    dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega)]
  simp only [TimeFields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold utcYear) <;> (try split) <;> omega

/-- **The encoding is DER**: UTCTime fields encode to content passing the UTCTime rule. -/
theorem encUtc_ok (t : TimeFields) : contentOk 0x17 (encUtc t) = true := by
  simp only [encUtc, enc2, List.cons_append, List.nil_append]
  simp [contentOk, contentOkV, listView, isDigit_mod]

/-- **encode ∘ decode = id** on UTCTime content, and its fields are ones a UTCTime carries. -/
theorem encUtc_decUtc (c : List UInt8) (h : contentOk 0x17 c = true) :
    encUtc (decUtc c) = c ∧ utcOk (decUtc c) = true := by
  have hlen : c.length = 13 := by
    simp only [contentOk, contentOkV, listView] at h; simp at h; exact h.1.1
  obtain ⟨b0, c0, rfl, l0⟩ := cons_of_length hlen
  obtain ⟨b1, c1, rfl, l1⟩ := cons_of_length l0
  obtain ⟨b2, c2, rfl, l2⟩ := cons_of_length l1
  obtain ⟨b3, c3, rfl, l3⟩ := cons_of_length l2
  obtain ⟨b4, c4, rfl, l4⟩ := cons_of_length l3
  obtain ⟨b5, c5, rfl, l5⟩ := cons_of_length l4
  obtain ⟨b6, c6, rfl, l6⟩ := cons_of_length l5
  obtain ⟨b7, c7, rfl, l7⟩ := cons_of_length l6
  obtain ⟨b8, c8, rfl, l8⟩ := cons_of_length l7
  obtain ⟨b9, c9, rfl, l9⟩ := cons_of_length l8
  obtain ⟨b10, c10, rfl, l10⟩ := cons_of_length l9
  obtain ⟨b11, c11, rfl, l11⟩ := cons_of_length l10
  obtain ⟨b12, c12, rfl, l12⟩ := cons_of_length l11
  obtain rfl := List.eq_nil_of_length_eq_zero l12
  simp [contentOk, contentOkV, listView] at h
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, rfl⟩ := h
  simp only [decUtc, encUtc, dig2L, List.getD_cons_succ, List.getD_cons_zero]
  rw [utcYear_mod (dig2_lt h0 h1), enc2_dig h0 h1, enc2_dig h2 h3, enc2_dig h4 h5,
    enc2_dig h6 h7, enc2_dig h8 h9, enc2_dig h10 h11]
  refine ⟨rfl, ?_⟩
  have := dig2_lt h0 h1; have := dig2_lt h2 h3; have := dig2_lt h4 h5
  have := dig2_lt h6 h7; have := dig2_lt h8 h9; have := dig2_lt h10 h11
  have := utcYear_range (dig2_lt h0 h1)
  simp only [utcOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

/-- **decode ∘ encode = id** for GeneralizedTime content. -/
theorem decGen_encGen (t : TimeFields) (h : genOk t = true) : decGen (encGen t) = t := by
  obtain ⟨y, mo, d, hh, mi, s⟩ := t
  simp only [genOk, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [decGen, encGen, enc2, dig2L, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega),
    dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega),
    dig_enc (by omega), dig_enc (by omega), dig_enc (by omega), dig_enc (by omega),
    dig_enc (by omega), dig_enc (by omega)]
  simp only [TimeFields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The encoding is DER**: GeneralizedTime fields encode to 15 bytes of content passing the
GeneralizedTime rule. -/
theorem encGen_ok (t : TimeFields) :
    contentOk 0x18 (encGen t) = true ∧ (encGen t).length = 15 := by
  simp only [encGen, enc2, List.cons_append, List.nil_append]
  simp [contentOk, contentOkV, listView, isDigit_mod]

/-- **encode ∘ decode = id** on GeneralizedTime content without fraction (15 bytes), and its
fields are ones such a GeneralizedTime carries. -/
theorem encGen_decGen (c : List UInt8) (h : contentOk 0x18 c = true) (hlen : c.length = 15) :
    encGen (decGen c) = c ∧ genOk (decGen c) = true := by
  obtain ⟨b0, c0, rfl, l0⟩ := cons_of_length hlen
  obtain ⟨b1, c1, rfl, l1⟩ := cons_of_length l0
  obtain ⟨b2, c2, rfl, l2⟩ := cons_of_length l1
  obtain ⟨b3, c3, rfl, l3⟩ := cons_of_length l2
  obtain ⟨b4, c4, rfl, l4⟩ := cons_of_length l3
  obtain ⟨b5, c5, rfl, l5⟩ := cons_of_length l4
  obtain ⟨b6, c6, rfl, l6⟩ := cons_of_length l5
  obtain ⟨b7, c7, rfl, l7⟩ := cons_of_length l6
  obtain ⟨b8, c8, rfl, l8⟩ := cons_of_length l7
  obtain ⟨b9, c9, rfl, l9⟩ := cons_of_length l8
  obtain ⟨b10, c10, rfl, l10⟩ := cons_of_length l9
  obtain ⟨b11, c11, rfl, l11⟩ := cons_of_length l10
  obtain ⟨b12, c12, rfl, l12⟩ := cons_of_length l11
  obtain ⟨b13, c13, rfl, l13⟩ := cons_of_length l12
  obtain ⟨b14, c14, rfl, l14⟩ := cons_of_length l13
  obtain rfl := List.eq_nil_of_length_eq_zero l14
  simp [contentOk, contentOkV, listView] at h
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, rfl⟩ := h
  have e0 := dig2_lt h0 h1; have e1 := dig2_lt h2 h3
  simp only [decGen, encGen, dig2L, List.getD_cons_succ, List.getD_cons_zero]
  rw [show ((dig b0 * 10 + dig b1) * 100 + (dig b2 * 10 + dig b3)) / 100 = dig b0 * 10 + dig b1
      by omega,
    show ((dig b0 * 10 + dig b1) * 100 + (dig b2 * 10 + dig b3)) % 100 = dig b2 * 10 + dig b3
      by omega,
    enc2_dig h0 h1, enc2_dig h2 h3, enc2_dig h4 h5, enc2_dig h6 h7, enc2_dig h8 h9,
    enc2_dig h10 h11, enc2_dig h12 h13]
  refine ⟨rfl, ?_⟩
  have := dig2_lt h4 h5; have := dig2_lt h6 h7; have := dig2_lt h8 h9
  have := dig2_lt h10 h11; have := dig2_lt h12 h13
  simp only [genOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

/-! ### The typed values -/

/-- **A typed DER value**, as X.509 and CMS read it: BOOLEAN, INTEGER (an `Int`), BIT STRING
(unused bits and bytes), OBJECT IDENTIFIER (its arcs), UTCTime and GeneralizedTime (calendar
fields). -/
inductive Value where
  /-- A BOOLEAN. -/
  | bool (b : Bool)
  /-- An INTEGER. -/
  | int (z : Int)
  /-- A BIT STRING: the number of unused bits and the bytes holding the bits. -/
  | bits (unused : Nat) (bytes : List UInt8)
  /-- An OBJECT IDENTIFIER: its arcs. -/
  | oid (arcs : List Nat)
  /-- A UTCTime. -/
  | utcTime (t : TimeFields)
  /-- A GeneralizedTime (without fractional seconds). -/
  | genTime (t : TimeFields)
  deriving DecidableEq, Repr, Inhabited

/-- The universal tag (identifier byte) of a typed value. -/
def Value.tag : Value → UInt8
  | .bool _ => 0x01
  | .int _ => 0x02
  | .bits _ _ => 0x03
  | .oid _ => 0x06
  | .utcTime _ => 0x17
  | .genTime _ => 0x18

/-- **The content bytes of a typed value** (its encoder). -/
def Value.content : Value → List UInt8
  | .bool b => encBool b
  | .int z => encInt z
  | .bits u r => encBits (u, r)
  | .oid a => encOid a
  | .utcTime t => encUtc t
  | .genTime t => encGen t

/-- **The DER value of a typed value**: a primitive with its tag and content. -/
def Value.toTlv (v : Value) : Tlv := .prim v.tag v.content

/-- **An encodable typed value**: the fields fit the type (`bitsOk`, `oidArcsOk`, `utcOk`,
`genOk`) and the content length is encodable. -/
def Value.ok (v : Value) : Bool :=
  (match v with
   | .bool _ | .int _ => true
   | .bits u r => bitsOk (u, r)
   | .oid a => oidArcsOk a
   | .utcTime t => utcOk t
   | .genTime t => genOk t) && decide (v.content.length < maxLen)

/-- **Decodes typed content** with identifier `id`: the DER content rule, then the decoder of
the type; `none` for content that breaks the rule, for a GeneralizedTime with a fraction (not
accepted by X.509), and for other identifiers. -/
def decValue (id : UInt8) (c : List UInt8) : Option Value :=
  if !contentOk id c then none
  else if id == 0x01 then some (.bool (decBool c))
  else if id == 0x02 then some (.int (decInt c))
  else if id == 0x03 then some (.bits (decBits c).1 (decBits c).2)
  else if id == 0x06 then some (.oid (decOid c))
  else if id == 0x17 then some (.utcTime (decUtc c))
  else if id == 0x18 && c.length == 15 then some (.genTime (decGen c))
  else none

/-- **The typed value of a DER value** (`none` for constructed values, other types and
unencodable lengths). -/
def Value.ofTlv : Tlv → Option Value
  | .prim id c => if c.length < maxLen then decValue id c else none
  | .cons _ _ => none

/-- **decode ∘ encode = id** for typed values. -/
theorem Value.ofTlv_toTlv (v : Value) (h : v.ok = true) : Value.ofTlv v.toTlv = some v := by
  simp only [Value.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, hl⟩ := h
  simp only [Value.ofTlv, Value.toTlv, hl, ↓reduceIte, decValue]
  cases v with
  | bool b => simp [Value.tag, Value.content, encBool_ok, decBool_encBool]
  | int z => simp [Value.tag, Value.content, encInt_ok, decInt_encInt]
  | bits u r =>
    simp only at hf
    simp [Value.tag, Value.content, encBits_ok _ hf, decBits_encBits _ hf]
  | oid a =>
    simp only at hf
    simp [Value.tag, Value.content, encOid_ok _ hf, decOid_encOid _ hf]
  | utcTime t =>
    simp only at hf
    simp [Value.tag, Value.content, encUtc_ok, decUtc_encUtc _ hf]
  | genTime t =>
    simp only at hf
    simp [Value.tag, Value.content, (encGen_ok t).1, (encGen_ok t).2, decGen_encGen _ hf]

/-- **encode ∘ decode = id** on typed values: whatever `Value.ofTlv` accepts is the DER value of
an encodable typed value. -/
theorem Value.toTlv_ofTlv {t : Tlv} {v : Value} (h : Value.ofTlv t = some v) :
    v.toTlv = t ∧ v.ok = true := by
  match t, h with
  | .prim id c, h =>
    simp only [Value.ofTlv] at h
    split at h
    · rename_i hl
      unfold decValue at h
      split at h
      · simp at h
      · rename_i hc
        have hc' : contentOk id c = true := by simpa using hc
        split at h
        · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
          simp only [Option.some.injEq] at h; subst h
          simp [Value.toTlv, Value.tag, Value.content, encBool_decBool c hc', Value.ok, hl]
        split at h
        · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
          simp only [Option.some.injEq] at h; subst h
          simp [Value.toTlv, Value.tag, Value.content, encInt_decInt c hc', Value.ok, hl]
        split at h
        · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
          simp only [Option.some.injEq] at h; subst h
          have e := encBits_decBits c hc'
          have hb := decBits_ok c hc'
          simp only [Value.toTlv, Value.tag, Value.content, Value.ok]
          generalize decBits c = p at e hb ⊢
          obtain ⟨u, r⟩ := p
          simp only at e hb ⊢
          simp [e, hb, hl]
        split at h
        · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
          simp only [Option.some.injEq] at h; subst h
          simp [Value.toTlv, Value.tag, Value.content, encOid_decOid c hc', Value.ok, hl,
            decOid_ok c hc']
        split at h
        · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨e1, e2⟩ := encUtc_decUtc c hc'
          simp [Value.toTlv, Value.tag, Value.content, e1, e2, Value.ok, hl]
        split at h
        · rename_i hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi; obtain ⟨rfl, hi⟩ := hi
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨e1, e2⟩ := encGen_decGen c hc' hi
          simp [Value.toTlv, Value.tag, Value.content, e1, e2, Value.ok, hl]
        · simp at h
    · simp at h

/-- The DER value of an encodable typed value is well-formed. -/
theorem Value.wf_toTlv (v : Value) (h : v.ok = true) : wf v.toTlv = true := by
  have h' := h
  simp only [Value.ok, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hr := Value.ofTlv_toTlv v h
  simp only [Value.ofTlv, Value.toTlv, h'.2, ↓reduceIte, decValue] at hr
  have hc : contentOk v.tag v.content = true := by
    cases hc : contentOk v.tag v.content
    · rw [hc] at hr; simp at hr
    · rfl
  have hid : idOk v.tag = true ∧ isCons v.tag = false := by cases v <;> simp only [Value.tag] <;> exact ⟨by decide, by decide⟩
  simp [wf, Value.toTlv, hid.1, hid.2, hc, h'.2]

/-- **Typed values through the DER decoder**: the encoding of an encodable typed value, followed
by any bytes, decodes to its DER value, whose typed value is the original. -/
theorem Value.decode_encode (v : Value) (d : Nat) (r : List UInt8) (h : v.ok = true) :
    decode d (encode v.toTlv ++ r) = some (v.toTlv, r) ∧ Value.ofTlv v.toTlv = some v :=
  ⟨Spec.Der.decode_encode v.toTlv d r (Value.wf_toTlv v h) (by simp [Value.toTlv, depth]),
    Value.ofTlv_toTlv v h⟩

end SafePdf.Spec.Der
