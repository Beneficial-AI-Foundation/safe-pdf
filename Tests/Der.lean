import SafePdf.Core.Der
import SafePdf.Core.Crypt.Sha2

/-!
# DER layer vectors (task 14.1; Plan.md §6 Phase 14)

Tests of `SafePdf.Core.Der` against hand-made encodings, real certificates and a CMS
`SignedData`, malformed inputs, and the spec (`SafePdf.Spec.Der`):

* **hand-made vectors**: every supported primitive type at its DER boundary (minimal and
  non-minimal INTEGERs, BOOLEAN `00`/`FF`/other, NULL, OIDs with a leading `80` or an
  unterminated sub-identifier, BIT STRING unused bits, UTCTime/GeneralizedTime shapes, BMP
  length), context tags, the accessors (`intVal`, `natVal`, `oidArcs`, `boolVal`,
  `contentEq`);
* **malformed**: empty and truncated input, the high-tag-number form, universal tag 0, a
  constructed OCTET STRING, a primitive SEQUENCE, the indefinite length, the reserved length
  byte, non-minimal long-form lengths, a length past the end of the input and of the enclosing
  value, a huge length (`84 FF FF FF FF`), a depth bomb (65 and 100 000 nested SEQUENCEs), the
  size bound, trailing bytes (reported at their offset; `parsePrefix` returns the end);
* **fixtures** (`Tests/fixtures-der/`, generated once with throwaway keys by OpenSSL 3.5:
  `openssl req -x509 -newkey rsa:2048` (keyUsage, EKU) and `-newkey ec` (P-256), and
  `openssl cms -sign -binary -md sha256` over `content.bin`, checked with
  `openssl cms -verify -noverify`): node counts, constructed-node counts and depths agree with
  `openssl asn1parse`; every node's span re-encodes to its bytes (`Spec.Der.encode`); the CMS
  `messageDigest` attribute equals our SHA-256 of `content.bin`; **the re-tagged signed
  attributes** (`retagSet`) hash to the SHA-256 that the RSA signature carries
  (`24c59d8b…4639`, recovered from the signature with `openssl pkeyutl -verifyrecover`);
* **spec agreement** (sanity check of `parseIn_spec`, which is proven): on every truncation of
  the CMS fixture and on single-byte mutations of the EC certificate, `Core.Der.parse` and
  `Spec.Der.decodeExact` accept the same inputs with the same values;
* **typed values** (task 14.16; sanity checks of the proven round trips and accessor
  equations): INTEGER and OBJECT IDENTIFIER encoder vectors, `decInt ∘ encInt` on 20 801
  integers, every valid INTEGER / OBJECT IDENTIFIER / BIT STRING content of one or two bytes
  re-encoded, UTCTime/GeneralizedTime vectors, and on every primitive node of the three
  fixtures the accessors equal the spec decoders and the typed value's fields.
-/

namespace SafePdf.Tests.Der

open SafePdf
open SafePdf.Core.Der

/-- Report a failed check. -/
def check (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"der: FAILED {name}"
  return 1

/-- Bytes from a list. -/
def bs (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- The default limits. -/
def lim : Limits := {}

/-- The error of a whole-input parse, if any. -/
def errOf (l : List UInt8) (lim : Limits := lim) : Option DerError :=
  match parse lim (bs l) with
  | .ok _ => none
  | .error e => some e

/-- Whether a whole-input parse succeeds. -/
def ok (l : List UInt8) : Bool := (errOf l).isNone

/-- The node of a whole-input parse. -/
def nodeOf (l : List UInt8) : Option Node := (parse lim (bs l)).toOption

/-- ASCII bytes. -/
def asc (s : String) : List UInt8 := s.toUTF8.toList

/-- A primitive TLV with a short length. -/
def tlv (id : UInt8) (c : List UInt8) : List UInt8 := id :: c.length.toUInt8 :: c

/-- `n` nested SEQUENCEs around an empty one, built with the spec's canonical lengths. -/
def nest (n : Nat) : ByteArray := Id.run do
  -- built inside out as a reversed list of chunks would need per-level copies; sizes stay small
  -- for the depths used here (the 100 000-level bomb uses `nestFlat`)
  let mut b : List UInt8 := [0x30, 0x00]
  for _ in [0:n] do
    b := 0x30 :: Spec.Der.encLen b.length ++ b
  return bs b

/-- A depth bomb: `n` nested SEQUENCEs (valid canonical lengths) around an empty one, written
front to back (headers only, so the input is about 5 bytes per level). -/
def bomb (n : Nat) : ByteArray := Id.run do
  -- sizes of the levels, inside out
  let mut sizes : Array Nat := #[2]
  for _ in [0:n] do
    let s := sizes.back?.getD 2
    sizes := sizes.push (1 + (Spec.Der.encLen s).length + s)
  let mut b := ByteArray.emptyWithCapacity (sizes.back?.getD 0)
  for k in [0:n] do
    -- level k (outermost first) wraps the level of size sizes[n - 1 - k]
    b := b.push 0x30
    for x in Spec.Der.encLen (sizes.getD (n - 1 - k) 0) do
      b := b.push x
  return (b.push 0x30).push 0x00

/-- Hexadecimal bytes. -/
def hex (s : String) : ByteArray := Id.run do
  let v (c : Char) : UInt8 := if c.isDigit then (c.toNat - 48).toUInt8
    else (c.toLower.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (v (cs.getD (2 * i) '0') * 16 + v (cs.getD (2 * i + 1) '0'))
  return out

/-- Hand-made vectors: (name, encoding, accepted?). -/
def vectors : List (String × List UInt8 × Bool) :=
  [ ("INTEGER 5", tlv 0x02 [5], true),
    ("INTEGER 0", tlv 0x02 [0], true),
    ("INTEGER 128", tlv 0x02 [0, 0x80], true),
    ("INTEGER -128", tlv 0x02 [0x80], true),
    ("INTEGER -129", tlv 0x02 [0xFF, 0x7F], true),
    ("INTEGER empty", tlv 0x02 [], false),
    ("INTEGER 00 7F non-minimal", tlv 0x02 [0, 0x7F], false),
    ("INTEGER FF 80 non-minimal", tlv 0x02 [0xFF, 0x80], false),
    ("ENUMERATED 00 01 non-minimal", tlv 0x0A [0, 1], false),
    ("BOOLEAN FF", tlv 0x01 [0xFF], true),
    ("BOOLEAN 00", tlv 0x01 [0], true),
    ("BOOLEAN 01", tlv 0x01 [1], false),
    ("BOOLEAN two bytes", tlv 0x01 [0, 0], false),
    ("NULL", tlv 0x05 [], true),
    ("NULL with content", tlv 0x05 [0], false),
    ("OID sha256WithRSA", tlv 0x06 [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B], true),
    ("OID empty", tlv 0x06 [], false),
    ("OID leading 80", tlv 0x06 [0x2A, 0x80, 0x01], false),
    ("OID unterminated", tlv 0x06 [0x2A, 0x81], false),
    ("BIT STRING 07 80", tlv 0x03 [7, 0x80], true),
    ("BIT STRING 07 81 (unused bit set)", tlv 0x03 [7, 0x81], false),
    ("BIT STRING empty 00", tlv 0x03 [0], true),
    ("BIT STRING empty 01", tlv 0x03 [1], false),
    ("BIT STRING 08 unused", tlv 0x03 [8, 0], false),
    ("BIT STRING no byte", tlv 0x03 [], false),
    ("OCTET STRING", tlv 0x04 [1, 2, 3], true),
    ("UTCTime", tlv 0x17 (asc "250101120000Z"), true),
    ("UTCTime no seconds", tlv 0x17 (asc "2501011200Z"), false),
    ("UTCTime offset", tlv 0x17 (asc "250101120000+0100"), false),
    ("GeneralizedTime", tlv 0x18 (asc "20250101120000Z"), true),
    ("GeneralizedTime fraction", tlv 0x18 (asc "20250101120000.5Z"), true),
    ("GeneralizedTime trailing zero", tlv 0x18 (asc "20250101120000.50Z"), false),
    ("GeneralizedTime empty fraction", tlv 0x18 (asc "20250101120000.Z"), false),
    ("GeneralizedTime no Z", tlv 0x18 (asc "20250101120000"), false),
    ("BMPString odd", tlv 0x1E [0, 0x41, 0], false),
    ("BMPString", tlv 0x1E [0, 0x41], true),
    ("UniversalString 3 bytes", tlv 0x1C [0, 0, 0x41], false),
    ("PrintableString with @ (charset not checked)", tlv 0x13 (asc "a@b"), true),
    ("UTF8String", tlv 0x0C (asc "safe"), true),
    ("SEQUENCE {}", [0x30, 0], true),
    ("SET { INTEGER, NULL }", [0x31, 5, 2, 1, 1, 5, 0], true),
    ("[0] EXPLICIT INTEGER 2", [0xA0, 3, 2, 1, 2], true),
    ("[1] IMPLICIT primitive", [0x81, 2, 0xAB, 0xCD], true),
    ("APPLICATION 1 constructed", [0x61, 0], true),
    ("private 2 primitive", [0xC2, 1, 0], true),
    ("long form 81 80", 0x04 :: 0x81 :: 0x80 :: List.replicate 128 7, true),
    ("long form 82 01 00", 0x04 :: 0x82 :: 0x01 :: 0x00 :: List.replicate 256 7, true) ]

/-- Malformed inputs: (name, encoding, expected error). -/
def malformed : List (String × List UInt8 × DerError) :=
  [ ("empty", [], .truncated 0),
    ("identifier only", [0x30], .truncated 1),
    ("high-tag form", [0x1F, 0x81, 0x01, 0], .highTag 0),
    ("universal tag 0", [0x00, 0x00], .badTag 0),
    ("unknown universal tag 9 (REAL)", [0x09, 0x00], .badTag 0),
    ("constructed OCTET STRING", [0x24, 0x00], .badTag 0),
    ("primitive SEQUENCE", [0x10, 0x00], .badTag 0),
    ("indefinite length", [0x30, 0x80, 0x05, 0x00, 0x00, 0x00], .indefiniteLength 1),
    ("reserved length byte", [0x04, 0xFF], .reservedLength 1),
    ("non-minimal 81 05", [0x04, 0x81, 0x05, 1, 2, 3, 4, 5], .nonMinimalLength 1),
    ("non-minimal 82 00 80", 0x04 :: 0x82 :: 0x00 :: 0x80 :: List.replicate 128 7,
      .nonMinimalLength 1),
    ("truncated long form", [0x04, 0x82, 0x01], .truncated 1),
    ("length past end", [0x04, 0x05, 1, 2], .lengthPastEnd 0),
    ("huge length", [0x04, 0x84, 0xFF, 0xFF, 0xFF, 0xFF, 0], .lengthPastEnd 0),
    ("huge length, 126 length bytes", 0x04 :: 0xFE :: List.replicate 126 0xFF, .lengthPastEnd 0),
    ("child past parent", [0x30, 0x03, 0x04, 0x05, 1, 2, 3, 4, 5], .lengthPastEnd 2),
    ("parent past end", [0x30, 0x03, 0x02, 0x01], .lengthPastEnd 0),
    ("child past parent window", [0x30, 0x02, 0x02, 0x01, 0x05], .lengthPastEnd 2),
    ("child INTEGER non-minimal", [0x30, 0x04, 0x02, 0x02, 0x00, 0x01], .badContent 2),
    ("trailing byte", [0x05, 0x00, 0x00], .trailing 2),
    ("zero byte in a child list", [0x30, 0x03, 0x05, 0x00, 0x00], .badTag 4),
    ("header cut by the parent", [0x30, 0x03, 0x05, 0x00, 0x05, 0x00], .truncated 5) ]

/-- The fixtures directory. -/
def dir : System.FilePath := "Tests" / "fixtures-der"

/-- Counts (nodes, constructed nodes) of a tree. -/
partial def counts (n : Node) : Nat × Nat :=
  n.kids.foldl (fun (a, c) k => let (a', c') := counts k; (a + a', c + c'))
    (1, if n.kids.isEmpty && (n matches .prim ..) then 0 else 1)

/-- Every node's span re-encodes to its bytes (the `Node.Spanned` property, checked). -/
partial def spansOk (bytes : ByteArray) (n : Node) : Bool :=
  (bytes.extract n.start n.stop).data.toList == Spec.Der.encode (n.toTlv bytes) &&
    n.kids.all (spansOk bytes)

/-- Spec and core agree on one input (values compared through their encodings). -/
def agrees (b : ByteArray) : Bool :=
  let c := (parse lim b).toOption.map (fun n => Spec.Der.encode (n.toTlv b))
  let s := (Spec.Der.decodeExact lim.maxDerDepth lim.maxDerBytes b.data.toList).map
    Spec.Der.encode
  c == s

/-- Follows a path of child indexes. -/
def path (n : Node) : List Nat → Option Node
  | [] => some n
  | i :: is => (n.child? i).bind (path · is)

/-! ## Typed values (task 14.16) -/

/-- The primitive nodes of a tree, in order. -/
partial def prims (n : Node) : List Node :=
  match n with
  | .prim .. => [n]
  | .cons _ _ _ _ ks => ks.flatMap prims

/-- All byte lists of length `k` (`256 ^ k` of them; small `k` only). -/
def allBytes : Nat → List (List UInt8)
  | 0 => [[]]
  | k + 1 => (List.range 256).flatMap fun b => (allBytes k).map (b.toUInt8 :: ·)

/-- The accessor/spec agreement checks on a primitive node of `b`: whether they hold, and the
node's typed kind ("" when it has no typed value). -/
def nodeTyped (b : ByteArray) (n : Node) : Bool × String :=
  let w := win b n.cstart n.stop
  -- the accessors equal the spec decoders on the content window
  let acc := n.natVal b == Spec.Der.beNat w && n.intVal b == Spec.Der.decInt w &&
    n.oidArcs b == Spec.Der.decOid w && (n.bitBytes b).data.toList == (Spec.Der.decBits w).2 &&
    n.contentEq b ⟨w.toArray⟩ &&
    (n.len == 0 || (n.boolVal b == Spec.Der.decBool w &&
      n.bitUnused b == (Spec.Der.decBits w).1))
  match Spec.Der.Value.ofTlv (n.toTlv b) with
  | none => (acc, "")
  | some v =>
    let back := Spec.Der.encode v.toTlv == Spec.Der.encode (n.toTlv b) && v.ok
    let field := match v with
      | .int z => (n.intVal b == z && (decide (z < 0) || (n.natVal b : Int) == z), "INTEGER")
      | .oid a => (n.oidArcs b == a &&
          n.contentEq b ⟨(Spec.Der.encOid a).toArray⟩, "OBJECT IDENTIFIER")
      | .bool x => (n.boolVal b == x, "BOOLEAN")
      | .bits u r => (n.bitUnused b == u && (n.bitBytes b).data.toList == r, "BIT STRING")
      | .utcTime t => (Spec.Der.encUtc t == w && Spec.Der.utcOk t, "UTCTime")
      | .genTime t => (Spec.Der.encGen t == w && Spec.Der.genOk t, "GeneralizedTime")
    (acc && back && field.1, field.2)

/-- The typed-value suite: spec encoder/decoder vectors, exhaustive round trips on short
contents, and accessor agreement on every primitive node of the fixtures. -/
def typedSuite : IO Nat := do
  let mut f := 0
  -- INTEGER vectors (value, minimal two's complement)
  let ints : List (Int × List UInt8) :=
    [(0, [0]), (127, [0x7F]), (128, [0, 0x80]), (255, [0, 0xFF]), (256, [1, 0]), (-1, [0xFF]),
     (-128, [0x80]), (-129, [0xFF, 0x7F]), (-256, [0xFF, 0x00]), (-32768, [0x80, 0]),
     (-32769, [0xFF, 0x7F, 0xFF]), (2 ^ 64, [1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (-(2 ^ 63), [0x80, 0, 0, 0, 0, 0, 0, 0])]
  for (z, c) in ints do
    f := f + (← check s!"encInt {z}"
      (Spec.Der.encInt z == c && Spec.Der.decInt c == z && Spec.Der.contentOk 0x02 c))
  let mut bad := 0
  for i in [0:20001] do
    let z : Int := (i : Int) * 7 - 70000
    let c := Spec.Der.encInt z
    if !(Spec.Der.decInt c == z && Spec.Der.contentOk 0x02 c) then bad := bad + 1
  for k in [0:200] do
    for z in [(2 : Int) ^ k, 2 ^ k - 1, -(2 ^ k), -(2 ^ k) - 1] do
      let c := Spec.Der.encInt z
      if !(Spec.Der.decInt c == z && Spec.Der.contentOk 0x02 c) then bad := bad + 1
  f := f + (← check s!"decInt ∘ encInt = id on 20 801 integers ({bad} bad)" (bad == 0))
  -- exhaustive: every content of 1 and 2 bytes
  let short := allBytes 1 ++ allBytes 2
  let mut badI := 0
  let mut badO := 0
  let mut badB := 0
  let mut nI := 0
  let mut nO := 0
  let mut nB := 0
  for c in short do
    if Spec.Der.contentOk 0x02 c then
      nI := nI + 1
      let core := (nodeOf (tlv 0x02 c)).map (·.intVal (bs (tlv 0x02 c)))
      if !(Spec.Der.encInt (Spec.Der.decInt c) == c && core == some (Spec.Der.decInt c)) then
        badI := badI + 1
    if Spec.Der.contentOk 0x06 c then
      nO := nO + 1
      let core := (nodeOf (tlv 0x06 c)).map (·.oidArcs (bs (tlv 0x06 c)))
      if !(Spec.Der.encOid (Spec.Der.decOid c) == c && Spec.Der.oidArcsOk (Spec.Der.decOid c) &&
          core == some (Spec.Der.decOid c)) then
        badO := badO + 1
    if Spec.Der.contentOk 0x03 c then
      nB := nB + 1
      if !(Spec.Der.encBits (Spec.Der.decBits c) == c && Spec.Der.bitsOk (Spec.Der.decBits c))
        then badB := badB + 1
  f := f + (← check s!"INTEGER: all {nI} valid contents of 1-2 bytes round-trip ({badI} bad)"
    (badI == 0 && nI == 256 + 65536 - 2 * 128))
  f := f + (← check s!"OID: all {nO} valid contents of 1-2 bytes round-trip ({badO} bad)"
    (badO == 0 && nO == 128 + 127 * 128 + 128 * 128))
  f := f + (← check s!"BIT STRING: all {nB} valid contents of 1-2 bytes round-trip ({badB} bad)"
    (badB == 0 && nB > 0))
  -- OBJECT IDENTIFIER vectors
  let oids : List (List Nat × List UInt8) :=
    [([1, 2, 840, 113549, 1, 1, 11], [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B]),
     ([2, 999, 3], [0x88, 0x37, 0x03]), ([0, 0], [0]), ([1, 39], [0x4F]), ([2, 47], [0x7F]),
     ([2, 48], [0x81, 0x00]), ([1, 3, 6, 1, 4, 1, 311, 2, 1, 21],
      [0x2B, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x01, 0x15]),
     ([2, 5, 29, 15, 2 ^ 70], [0x55, 0x1D, 0x0F, 0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
      0x80, 0x80, 0x80, 0x00])]
  for (a, c) in oids do
    f := f + (← check s!"encOid {a}"
      (Spec.Der.encOid a == c && Spec.Der.decOid c == a && Spec.Der.contentOk 0x06 c))
  f := f + (← check "oidArcsOk rejects [3, 1], [0, 40], [1]"
    (!Spec.Der.oidArcsOk [3, 1] && !Spec.Der.oidArcsOk [0, 40] && !Spec.Der.oidArcsOk [1]))
  -- BOOLEAN
  f := f + (← check "BOOLEAN round trips"
    (Spec.Der.encBool true == [0xFF] && Spec.Der.encBool false == [0] &&
      Spec.Der.decBool [0xFF] && !Spec.Der.decBool [0]))
  -- times
  let t : Spec.Der.TimeFields := ⟨2025, 1, 2, 12, 34, 56⟩
  f := f + (← check "encUtc / decUtc"
    (Spec.Der.encUtc t == asc "250102123456Z" && Spec.Der.decUtc (asc "250102123456Z") == t))
  f := f + (← check "UTCTime years 1950 and 2049"
    ((Spec.Der.decUtc (asc "500101000000Z")).year == 1950 &&
      (Spec.Der.decUtc (asc "491231235959Z")).year == 2049))
  f := f + (← check "encGen / decGen"
    (Spec.Der.encGen t == asc "20250102123456Z" &&
      Spec.Der.decGen (asc "20250102123456Z") == t &&
      Spec.Der.encGen ⟨7, 1, 1, 0, 0, 0⟩ == asc "00070101000000Z"))
  f := f + (← check "GeneralizedTime with a fraction has no typed value"
    ((Spec.Der.Value.ofTlv (.prim 0x18 (asc "20250101120000.5Z"))).isNone &&
      (Spec.Der.Value.ofTlv (.prim 0x18 (asc "20250101120000Z"))) ==
        some (.genTime ⟨2025, 1, 1, 12, 0, 0⟩)))
  f := f + (← check "Value.ofTlv rejects bad content and other tags"
    ((Spec.Der.Value.ofTlv (.prim 0x02 [0, 1])).isNone &&
      (Spec.Der.Value.ofTlv (.prim 0x04 [1])).isNone &&
      (Spec.Der.Value.ofTlv (.cons 0x30 [])).isNone))
  -- the accessors on every primitive node of the fixtures
  for file in ["cert-rsa.der", "cert-ec.der", "cms-signed.der"] do
    let b ← IO.FS.readBinFile (dir / file)
    match parse lim b with
    | .error _ => f := f + (← check s!"{file} parses" false)
    | .ok root =>
      let ps := prims root
      let rs := ps.map (nodeTyped b)
      let badN := (rs.filter (!·.1)).length
      let kinds := ["INTEGER", "OBJECT IDENTIFIER", "BOOLEAN", "BIT STRING", "UTCTime"].map
        fun k => (rs.filter (·.2 == k)).length
      f := f + (← check s!"{file}: accessors = spec decoders on {ps.length} primitive nodes, typed {kinds} ({badN} bad)"
        (badN == 0 && (kinds.take 2).all (· > 0)))
  return f

/-- The suite. -/
def run : IO Nat := do
  let mut f := 0
  -- hand-made vectors
  for (name, l, exp) in vectors do
    f := f + (← check s!"{name}: accepted = {exp} (got {repr (errOf l)})" (ok l == exp))
  -- accepted vectors round-trip through the spec encoding
  for (name, l, exp) in vectors do
    if exp then
      let r := (nodeOf l).map (fun n => Spec.Der.encode (n.toTlv (bs l)))
      f := f + (← check s!"{name}: re-encodes to itself" (r == some l))
  for (name, l, e) in malformed do
    f := f + (← check s!"{name}: {repr e} (got {repr (errOf l)})" (errOf l == some e))
  -- accessors
  let iv (l : List UInt8) : Option Int := (nodeOf l).map (·.intVal (bs l))
  f := f + (← check "intVal 5" (iv (tlv 0x02 [5]) == some 5))
  f := f + (← check "intVal 128" (iv (tlv 0x02 [0, 0x80]) == some 128))
  f := f + (← check "intVal -128" (iv (tlv 0x02 [0x80]) == some (-128)))
  f := f + (← check "intVal -129" (iv (tlv 0x02 [0xFF, 0x7F]) == some (-129)))
  f := f + (← check "intVal -1" (iv (tlv 0x02 [0xFF]) == some (-1)))
  let oid := tlv 0x06 [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B]
  f := f + (← check "oidArcs 1.2.840.113549.1.1.11"
    ((nodeOf oid).map (·.oidArcs (bs oid)) == some [1, 2, 840, 113549, 1, 1, 11]))
  f := f + (← check "oidArcs 2.999.3" (let o := tlv 0x06 [0x88, 0x37, 0x03]
    (nodeOf o).map (·.oidArcs (bs o)) == some [2, 999, 3]))
  f := f + (← check "contentEq OID" ((nodeOf oid).map (·.contentEq (bs oid)
    (bs [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B])) == some true))
  f := f + (← check "contentEq OID other" ((nodeOf oid).map (·.contentEq (bs oid)
    (bs [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0C])) == some false))
  f := f + (← check "boolVal" ((nodeOf (tlv 0x01 [0xFF])).map (·.boolVal (bs [1, 1, 0xFF]))
    == some true))
  f := f + (← check "[0] isCtx 0" ((nodeOf [0xA0, 3, 2, 1, 2]).map (·.isCtx 0) == some true))
  f := f + (← check "[1] IMPLICIT isCtx 1" ((nodeOf [0x81, 0]).map (·.isCtx 1) == some true))
  -- strict prefix: parsePrefix reports where the value ends
  f := f + (← check "parsePrefix reports the end"
    (match parsePrefix lim (bs [0x05, 0x00, 0x00, 0x00]) with
     | .ok (_, q) => q == 2 | _ => false))
  f := f + (← check "parsePrefixIn on an inner window"
    (match parsePrefixIn lim (bs [0xFF, 0x02, 0x01, 0x07, 0xFF]) 1 4 with
     | .ok (n, q) => q == 4 && n.intVal (bs [0xFF, 0x02, 0x01, 0x07, 0xFF]) == 7 | _ => false))
  -- depth
  f := f + (← check "nesting 63 + leaf accepted" ((parse lim (nest 63)).toOption.isSome))
  f := f + (← check "nesting 64 + leaf: depth" (match parse lim (nest 64) with
    | .error (.depth _) => true | _ => false))
  f := f + (← check "depth bound 3 rejects depth 4" (match parse { maxDerDepth := 3 } (nest 3) with
    | .error (.depth _) => true | _ => false))
  f := f + (← check "depth bound 3 accepts depth 3"
    ((parse { maxDerDepth := 3 } (nest 2)).toOption.isSome))
  let t0 ← IO.monoMsNow
  let rb := parse lim (bomb 100000)
  let t1 ← IO.monoMsNow
  f := f + (← check s!"depth bomb of 100000 headers: depth error ({t1 - t0} ms)"
    (match rb with | .error (.depth _) => true | _ => false))
  -- a large flat value: 2,000,000 NULLs in one SEQUENCE (4,000,005 bytes, within 4 MiB)
  let n := 2000000
  let mut big := ByteArray.emptyWithCapacity (2 * n + 5)
  big := ((((big.push 0x30).push 0x83).push 0x3D).push 0x09).push 0x00
  for _ in [0:n] do
    big := (big.push 0x05).push 0x00
  let t2 ← IO.monoMsNow
  let kids := (parse lim big).toOption.map (·.kids.length)
  let t3 ← IO.monoMsNow
  f := f + (← check s!"2,000,000 NULLs in one SEQUENCE: {repr kids} children in {t3 - t2} ms (budget 10 s)"
    (kids == some n && t3 - t2 < 10000))
  f := f + (← check "the same over a 4,000,004-byte size bound: tooLarge"
    (match parse { maxDerBytes := 4000004 } big with | .error (.tooLarge 0) => true | _ => false))
  -- size bound, checked from the header
  f := f + (← check "size bound" (errOf (tlv 0x04 (List.replicate 20 0)) { maxDerBytes := 10 }
    == some (.tooLarge 0)))
  f := f + (← check "size bound, value past the end: lengthPastEnd first"
    (errOf (0x04 :: 20 :: List.replicate 5 0) { maxDerBytes := 10 } == some (.lengthPastEnd 0)))
  f := f + (← check "size bound exact" (errOf (tlv 0x04 (List.replicate 8 0)) { maxDerBytes := 10 }
    == none))
  -- re-tag of a hand-made [0] IMPLICIT SET OF
  let sa := [0xA0, 0x0B, 0x30, 0x09, 0x06, 0x03, 0x2A, 0x03, 0x04, 0x31, 0x02, 0x05, 0x00]
  match nodeOf sa with
  | some n =>
    let r := retagSet (bs sa) n
    f := f + (← check "retagSet replaces the identifier"
      (r.map (·.data.toList) == some (0x31 :: sa.tail)))
    f := f + (← check "retagSet output parses as SET"
      (match r with | some b => (nodeOf b.data.toList).map (·.id) == some 0x31 | none => false))
  | none => f := f + (← check "signed-attributes vector parses" false)
  f := f + (← check "retagSet of a primitive is none"
    (match nodeOf (tlv 0x04 [1]) with | some n => (retagSet (bs [4, 1, 1]) n).isNone | none => false))
  -- fixtures: (file, nodes, constructed, depth) from `openssl asn1parse`
  for (file, nodes, cons, depth) in [("cert-rsa.der", 65, 29, 5), ("cert-ec.der", 40, 19, 5),
      ("cms-signed.der", 136, 66, 10)] do
    let b ← IO.FS.readBinFile (dir / file)
    match parse lim b with
    | .error e => f := f + (← check s!"{file} parses ({repr e})" false)
    | .ok n =>
      let (a, c) := counts n
      f := f + (← check s!"{file}: {nodes} nodes, {cons} constructed (got {a}, {c})"
        (a == nodes && c == cons))
      f := f + (← check s!"{file}: depth {depth}" (Spec.Der.depth (n.toTlv b) == depth))
      f := f + (← check s!"{file}: every span re-encodes" (spansOk b n))
      f := f + (← check s!"{file}: well-formed" (Spec.Der.wf (n.toTlv b)))
  -- certificate fields
  let cert ← IO.FS.readBinFile (dir / "cert-rsa.der")
  match (parse lim cert).toOption with
  | some c =>
    let tbs := path c [0]
    f := f + (← check "cert: TBSCertificate is a SEQUENCE at 4..646"
      (tbs.map (fun t => (t.id, t.start, t.stop)) == some (0x30, 4, 646)))
    f := f + (← check "cert: version [0] EXPLICIT 2"
      ((path c [0, 0, 0]).map (·.intVal cert) == some 2 && (path c [0, 0]).map (·.isCtx 0) == some true))
    f := f + (← check "cert: signature algorithm sha256WithRSAEncryption"
      ((path c [1, 0]).map (·.oidArcs cert) == some [1, 2, 840, 113549, 1, 1, 11]))
    f := f + (← check "cert: signature BIT STRING of 256 bytes, 0 unused"
      ((path c [2]).map (fun s => (s.id, s.bitUnused cert, (s.bitBytes cert).size)) ==
        some (0x03, 0, 256)))
  | none => f := f + (← check "cert-rsa parses" false)
  -- CMS: messageDigest and the re-tagged signed attributes
  let cms ← IO.FS.readBinFile (dir / "cms-signed.der")
  let content ← IO.FS.readBinFile (dir / "content.bin")
  match (parse lim cms).toOption with
  | some root =>
    let si := path root [1, 0, 4, 0]
    let attrs := path root [1, 0, 4, 0, 3]
    f := f + (← check "cms: signedAttrs is [0] at 1102..1333"
      (attrs.map (fun a => (a.id, a.start, a.stop)) == some (0xA0, 1102, 1333)))
    -- attribute 2 (index 1) is messageDigest: SEQUENCE { OID, SET { OCTET STRING } }
    let md := path root [1, 0, 4, 0, 3, 2, 1, 0]
    let mdOid := path root [1, 0, 4, 0, 3, 2, 0]
    f := f + (← check "cms: messageDigest attribute"
      (mdOid.map (·.oidArcs cms) == some [1, 2, 840, 113549, 1, 9, 4]))
    f := f + (← check "cms: messageDigest = SHA-256(content.bin)"
      (md.map (fun m => (m.content cms).data.toList) ==
        some (Core.Crypt.Sha2.sha256 content).data.toList))
    match attrs.bind (retagSet cms) with
    | some re =>
      f := f + (← check "cms: re-tagged signed attributes hash to the signed digest"
        ((Core.Crypt.Sha2.sha256 re).data.toList ==
          (hex "24c59d8bad335708d5e90246ba70db018058038de8ae671e7bf78445bb954639").data.toList))
      f := f + (← check "cms: re-tagged attributes parse as a SET of 4 attributes"
        ((parse lim re).toOption.map (fun n => (n.id, n.kids.length)) == some (0x31, 4)))
    | none => f := f + (← check "cms: retagSet" false)
    f := f + (← check "cms: signature value is 256 bytes"
      ((si.bind (path · [5])).map (·.len) == some 256))
  | none => f := f + (← check "cms parses" false)
  -- spec agreement on truncations and mutations
  let mut dis := 0
  for k in [0:cms.size + 1] do
    let b := cms.extract 0 k
    if !agrees b then dis := dis + 1
  f := f + (← check s!"spec agrees on {cms.size + 1} truncations of cms-signed.der ({dis} disagree)"
    (dis == 0))
  let ec ← IO.FS.readBinFile (dir / "cert-ec.der")
  let mut dis2 := 0
  let mut acc := 0
  for i in [0:ec.size] do
    for v in [0x00, 0x01, 0x30, 0x7F, 0x80, 0x81, 0xFF] do
      let b := ec.set! i v
      if !agrees b then dis2 := dis2 + 1
      if (parse lim b).toOption.isSome then acc := acc + 1
  f := f + (← check s!"spec agrees on {7 * ec.size} mutations of cert-ec.der ({dis2} disagree, {acc} accepted)"
    (dis2 == 0))
  f := f + (← typedSuite)
  return f

end SafePdf.Tests.Der
