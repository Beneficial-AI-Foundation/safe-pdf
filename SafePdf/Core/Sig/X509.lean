import SafePdf.Core.Der
import SafePdf.Core.Crypt.Ecdsa

/-!
# X.509 certificates and chain building (task 14.5)

Plan.md §6 Phase 14 ("X.509: certificate parsing, chain building to a caller-supplied anchor
set, validity against a caller-supplied time, basicConstraints/keyUsage/EKU checks, bounded
chain length"); RFC 5280 §4 (profile), §6 (path validation, the parts listed below);
`docs/signatures.md` §Trust model (task 14.11: anchors and the time are data).

Pure and total. The anchors, the certificate bag and the time `now` are arguments; nothing is
read from the environment (S4).

## Parsing (`parseCert`, over `Core.Der`)

`Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue BIT STRING }`.
Kept: the raw TBSCertificate bytes (what the issuer signed), version (v1–v3), serial number,
the signature `AlgorithmIdentifier` (its bytes must equal the outer one, RFC 5280 §4.1.1.2),
issuer and subject `Name` (raw DER plus a printable rendering, `Name.render`), `Validity`
(UTCTime/GeneralizedTime → `Time`, seconds since the Unix epoch; the caller's `now` uses the
same type, `Time.ofUnix`), `SubjectPublicKeyInfo` (RSA modulus/exponent; EC point with the
curve for P-256/P-384; anything else is kept as `PublicKey.other` with its OID), and the
extensions with their criticality flag: basicConstraints, keyUsage and extendedKeyUsage are
interpreted; subjectAltName, subjectKeyIdentifier and authorityKeyIdentifier are recognised
(informational, never used for a decision); **any other extension marked critical makes the
certificate unusable** (`Reason.unknownCriticalExtension`, status `unsupported`), as
RFC 5280 §4.2 requires. Strictness: DER only (the 14.1 decoder), GeneralizedTime without
fractional seconds (§4.1.2.5.2), extensions only in v3, unique identifiers only in v2/v3,
each interpreted extension at most once (§4.2).

## Chain building (`buildChain`)

From the signer certificate through the certificates of the CMS bag to a certificate of the
caller's anchor set (anchors are certificates; RFC 5280's "trust anchor information" is taken
from them):

* **Issuer selection**: a candidate issuer of `c` is a certificate whose subject `Name` is
  **byte-equal** to `c`'s issuer `Name` and that is not already on the path. *Choice vs
  RFC 5280 §7.1* (which compares names after case folding and whitespace normalisation of
  some string types): byte equality never matches two names a full comparison would keep
  apart, so it can only miss a chain (reported `incomplete`), never invent one; issuing CAs
  copy their subject bytes into the issuer field in practice.
* **Greedy, with priority, bounded**: anchors are tried first, then the bag certificates that
  would pass the issuer checks at `now` (valid, CA, keyCertSign, no unknown critical
  extension), then the rest; the first candidate whose key verifies `c`'s signature is taken.
  There is no backtracking past a verified link (a different verified issuer has the same
  name *and* key, so it only differs in validity or constraints, which the priority handles).
  At most `Limits.maxCertChain` certificates (signer and anchor included) are on a path, and
  each step verifies at most one signature per candidate, so a chain costs at most
  `maxCertChain · (|anchors| + |bag|)` signature checks.
* **Cost bounds** (task 14.17): a bag of more than `Limits.maxCertBag` certificates is not
  searched at all (`unsupported`, `Reason.tooManyCertificates`), so a chain costs at most
  `maxCertChain · (|anchors| + maxCertBag)` signature checks; each RSA check is cheap
  because `Rsa.checkKey` caps the public exponent at 64 bits (`Rsa.maxExponentBits`), and
  the TBSCertificate's digest is computed once per candidate list, not once per candidate
  (`linkDigest`). Numbers are built from DER only after a length check (`intIn`, `oidOf`):
  RSA moduli up to `Rsa.maxModulusBits`, exponents up to `Rsa.maxExponentBits` (longer ones
  make the key `PublicKey.other`, unsupported), serial numbers up to `maxSerialBytes`,
  OIDs up to `maxOidBytes`, small fields (version, pathLen, salt length, trailer field) up to
  their natural size — `Core.Der.Node.natVal` is quadratic in the length, and a 4 MiB
  INTEGER would take minutes.
* **Each link's signature** is verified with the issuer's key (`verifyLink`): RSA PKCS#1 v1.5
  and RSASSA-PSS through `Core.Crypt.Rsa` (task 14.3), hashes through `Rsa.HashAlg.fn?`
  (SHA-1 from task 14.2 included), ECDSA over P-256/P-384 through `Core.Crypt.Ecdsa`
  (task 14.4: strict DER `ECDSA-Sig-Value`, digest-level verification). An algorithm, hash
  or key this module cannot check makes the link `unsupported`, never a pass.
* **Checks on the path** (signer first, index 0): every certificate (anchor included) valid at
  `now` (`notBefore ≤ now ≤ notAfter`); every issuer a CA — basicConstraints `cA` TRUE (an
  anchor without basicConstraints is accepted only as a v1/v2 certificate, the old roots) —
  with keyUsage, when present, including `keyCertSign`, and its `pathLenConstraint`, when
  present, at least the number of non-self-issued intermediates below it (§6.1.4 (l)–(n); an
  anchor's constraints are applied too); the signer's keyUsage, when present, including
  `digitalSignature` or `nonRepudiation`; the signer's extendedKeyUsage per `ekuAccepted`.
* **EKU policy for document signing** (`ekuAccepted`): accepted when the signer has no EKU
  extension, or it lists anyExtendedKeyUsage (2.5.29.37.0), emailProtection
  (1.3.6.1.5.5.7.3.4), documentSigning (RFC 9336, 1.3.6.1.5.5.7.3.36), Adobe Authentic
  Documents Trust (1.2.840.113583.1.1.5) or Microsoft document signing
  (1.3.6.1.4.1.311.10.3.12); any other set (e.g. only serverAuth/clientAuth/codeSigning) is
  refused. EKUs of intermediates are not checked (RFC 5280 has no EKU chaining).

## Result (`ChainResult`)

A `ChainStatus` (`trusted | untrusted | expired | incomplete | unsupported`) with one
`Reason` (certificate indexes are path positions, 0 = signer) and the path, as plain data for
the verdict (task 14.8). A bag of more than `Limits.maxCertBag` certificates is reported before
anything else (`unsupported`, `tooManyCertificates`; the path is the signer alone). When several
problems hold, the reported one is the first of:
unknown critical extension (`unsupported`); bad link signature (`untrusted`), unsupported
algorithm or key and chain too long (`unsupported`); a CA/pathLen/keyUsage/EKU violation
(`untrusted`); no issuer found (`incomplete`) or a self-signed certificate that is not an
anchor (`untrusted`); outside the validity period, before `notBefore` included (`expired`).

## Theorems

* `buildChain_trusted` — **soundness of `trusted`**: the path starts at the signer, every
  link's signature is verified by the issuer's key (`Linked`), the last certificate is an
  anchor, every certificate is valid at `now` with no unknown critical extension, and the
  issuer and signer checks found nothing (`issuersProblem`, `signerProblem`).
* `buildChain_length` — a path holds at most `max 1 Limits.maxCertChain` certificates.

Parsing is tested (`Tests/X509.lean`), not proven against a typed X.509 spec; the
signature primitives are those of tasks 14.3/14.4.

## Out of scope (stated in every result through `uncheckedAspects`)

Name constraints and certificate policies are **not processed** (RFC 5280 §6.1.3 (b)–(d),
§6.1.4 (g)); a certificate that marks either extension critical is unusable (unknown critical
extension), so the omission never lets a constrained CA vouch silently. Revocation is not
checked (no network, Tier 2).
-/

namespace SafePdf.Core.Sig.X509

open SafePdf.Core.Der
open SafePdf.Core.Crypt

/-! ## Time -/

/-- A point in time, in whole seconds since 1970-01-01T00:00:00Z (negative before; certificate
times run from year 0 to 9999). The caller's `now` has the same type. -/
structure Time where
  /-- Seconds since the Unix epoch. -/
  unix : Int
  deriving Repr, DecidableEq, Inhabited

instance : LE Time := ⟨fun a b => a.unix ≤ b.unix⟩
instance (a b : Time) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.unix ≤ b.unix))
instance : LT Time := ⟨fun a b => a.unix < b.unix⟩
instance (a b : Time) : Decidable (a < b) := inferInstanceAs (Decidable (a.unix < b.unix))

/-- Days from 1970-01-01 to the proleptic Gregorian date `y-m-d` (H. Hinnant's
`days_from_civil`; `/` on `Int` rounds down for positive divisors). -/
def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The date `(y, m, d)` of a day number from 1970-01-01 (`civil_from_days`). -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400), m, d)

/-- Whether `y` is a Gregorian leap year. -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- The number of days of month `m` (1–12) in year `y`. -/
def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- The time of a calendar date and time of day (UTC), when the fields are in range (second
60 is accepted for a leap second). -/
def Time.ofFields? (y mo d h mi s : Nat) : Option Time :=
  if 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysIn y mo ∧ h < 24 ∧ mi < 60 ∧ s ≤ 60 then
    some ⟨daysFromCivil y mo d * 86400 + (h * 3600 + mi * 60 + s : Nat)⟩
  else none

/-- The time `secs` seconds after the Unix epoch (what a shell reads from its clock). -/
def Time.ofUnix (secs : Int) : Time := ⟨secs⟩

/-- Two-digit zero-padded decimal. -/
def pad2 (n : Int) : String := if n < 10 then s!"0{n}" else toString n

/-- `YYYY-MM-DD HH:MM:SSZ` (for the UI and diagnostics). -/
def Time.render (t : Time) : String :=
  let days := t.unix / 86400
  let sec := t.unix - days * 86400
  let (y, m, d) := civilFromDays days
  let ys := toString y
  let ys := String.ofList (List.replicate (4 - ys.length) '0') ++ ys
  s!"{ys}-{pad2 m}-{pad2 d} {pad2 (sec / 3600)}:{pad2 (sec / 60 % 60)}:{pad2 (sec % 60)}Z"

/-! ## Certificates -/

/-- Why a certificate does not parse. -/
inductive CertError where
  /-- The DER decoder rejected the bytes. -/
  | der (e : DerError)
  /-- A field does not have the shape RFC 5280 requires (the field is named). -/
  | malformed (what : String)
  /-- The version is not v1, v2 or v3, or a field is not allowed in this version. -/
  | badVersion
  /-- The `signature` field of the TBSCertificate differs from `signatureAlgorithm`. -/
  | algMismatch
  /-- A UTCTime/GeneralizedTime is out of range or has fractional seconds. -/
  | badTime
  /-- An interpreted extension (basicConstraints, keyUsage, EKU) appears twice. -/
  | duplicateExtension (oid : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Hash functions (shared with RSA). -/
abbrev HashAlg := Rsa.HashAlg

/-- The curves of EC keys (P-256, P-384; task 14.4's `Ecdsa.CurveId`). -/
abbrev Curve := Ecdsa.CurveId

/-- A subject public key. -/
inductive PublicKey where
  /-- RSA (rsaEncryption): modulus and public exponent. -/
  | rsa (n e : Nat)
  /-- EC (id-ecPublicKey) on a named curve: the affine point, decoded from its SEC 1
  encoding (uncompressed or compressed) and checked to be on the curve. -/
  | ec (curve : Curve) (q : Ecdsa.Point)
  /-- Any other algorithm, curve or point encoding (its algorithm OID), or an RSA key whose
  modulus or exponent is longer than this implementation's bounds (rsaEncryption's OID,
  task 14.17); cannot verify. -/
  | other (oid : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Certificate signature algorithms. -/
inductive SigAlg where
  /-- RSASSA-PKCS1-v1_5 with a hash (`sha*WithRSAEncryption`). -/
  | rsaPkcs1 (h : HashAlg)
  /-- RSASSA-PSS with the message hash, the MGF1 hash and the salt length (RFC 4055). -/
  | rsaPss (h mgf : HashAlg) (saltLen : Nat)
  /-- ECDSA with a hash (`ecdsa-with-SHA*`). -/
  | ecdsa (h : HashAlg)
  /-- Anything else (its OID). -/
  | other (oid : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One attribute of a distinguished name: its type and its value, rendered. -/
structure Attr where
  /-- The attribute type. -/
  oid : List Nat
  /-- The value as printable text (`renderValue`). -/
  value : String
  deriving Repr, DecidableEq, Inhabited

/-- A distinguished name: the raw DER (compared byte for byte for chaining) and its
relative distinguished names in encoded order, for display. -/
structure Name where
  /-- The whole `Name` encoding. -/
  raw : ByteArray
  /-- The RDNs, most significant (e.g. country) first; each a set of attributes. -/
  rdns : List (List Attr)
  deriving Inhabited

/-- `basicConstraints` (2.5.29.19). -/
structure BasicConstraints where
  /-- The `cA` flag. -/
  ca : Bool
  /-- The `pathLenConstraint`, when present. -/
  pathLen : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- One extension as listed: type and criticality. -/
structure ExtInfo where
  /-- The extension type. -/
  oid : List Nat
  /-- The criticality flag. -/
  critical : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The extensions, interpreted where this module knows them. -/
structure Extensions where
  /-- basicConstraints, when present. -/
  basic : Option BasicConstraints := none
  /-- keyUsage as a bit mask (bit `i` = named bit `i` of RFC 5280 §4.2.1.3: 0
  digitalSignature, 1 nonRepudiation, 5 keyCertSign, …), when present. -/
  keyUsage : Option Nat := none
  /-- extendedKeyUsage purposes, when present. -/
  eku : Option (List (List Nat)) := none
  /-- The types of critical extensions this module does not process. -/
  unknownCritical : List (List Nat) := []
  /-- Every extension, in order. -/
  all : List ExtInfo := []
  deriving Repr, Inhabited

/-- A parsed certificate. -/
structure Cert where
  /-- The whole certificate encoding. -/
  der : ByteArray
  /-- The raw TBSCertificate bytes (header included): what the issuer's signature covers. -/
  tbs : ByteArray
  /-- The version number as encoded: 0 = v1, 1 = v2, 2 = v3. -/
  version : Nat
  /-- The serial number. -/
  serial : Int
  /-- The signature algorithm. -/
  sigAlg : SigAlg
  /-- The issuer. -/
  issuer : Name
  /-- The subject. -/
  subject : Name
  /-- Start of the validity period. -/
  notBefore : Time
  /-- End of the validity period. -/
  notAfter : Time
  /-- The subject public key. -/
  key : PublicKey
  /-- The extensions. -/
  exts : Extensions
  /-- The signature value (the BIT STRING's bytes). -/
  sigValue : ByteArray
  deriving Inhabited

/-! ### Field parsers -/

/-- Byte equality of two byte strings. -/
def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-- `.ok` when `b`, else the error. -/
def need (b : Bool) (e : CertError) : Except CertError Unit := if b then .ok () else .error e

/-- The children of a node with identifier `id`, or `malformed what`. -/
def kidsOf (id : UInt8) (n : Node) (what : String) : Except CertError (List Node) :=
  if n.id == id then .ok n.kids else .error (.malformed what)

/-- The longest OBJECT IDENTIFIER whose arcs are built, in content bytes (task 14.17): 586,
the bound OpenSSL applies when translating OIDs since its fix for CVE-2023-2650 (the same
quadratic cost). Real OIDs have fewer than 32 bytes. A longer OID makes the certificate
`malformed`. -/
def maxOidBytes : Nat := 586

/-- The longest serial number read, in content bytes (task 14.17). RFC 5280 §4.1.2.2 bounds
serials at 20 octets and asks users to tolerate non-conforming ones; 64 leaves a wide margin
(a 20-octet serial with its high bit set takes a 21st, sign, byte in DER, which some CAs
emit). A longer serial makes the certificate `malformed "serialNumber"`. -/
def maxSerialBytes : Nat := 64

/-- An OID node's arcs, or `malformed what`; also `malformed` when longer than
`maxOidBytes`. -/
def oidOf (bytes : ByteArray) (n : Node) (what : String) : Except CertError (List Nat) :=
  if n.id == 0x06 && n.len ≤ maxOidBytes then .ok (n.oidArcs bytes) else .error (.malformed what)

/-- An INTEGER's value when its content has at most `maxLen` bytes (the length is checked
before the number is built, task 14.17); `none` when it is longer or not an INTEGER. -/
def intIn (bytes : ByteArray) (n : Node) (maxLen : Nat) : Option Int :=
  if n.id == 0x02 && n.len ≤ maxLen then some (n.intVal bytes) else none

/-- `rsaEncryption`. -/
def oidRsa : List Nat := [1, 2, 840, 113549, 1, 1, 1]
/-- `RSASSA-PSS`. -/
def oidPss : List Nat := [1, 2, 840, 113549, 1, 1, 10]
/-- `id-mgf1`. -/
def oidMgf1 : List Nat := [1, 2, 840, 113549, 1, 1, 8]
/-- `id-ecPublicKey`. -/
def oidEcKey : List Nat := [1, 2, 840, 10045, 2, 1]

/-- A hash function by its OID (RFC 4055, NIST). -/
def hashOfOid : List Nat → Option HashAlg
  | [1, 3, 14, 3, 2, 26] => some .sha1
  | [2, 16, 840, 1, 101, 3, 4, 2, 1] => some .sha256
  | [2, 16, 840, 1, 101, 3, 4, 2, 2] => some .sha384
  | [2, 16, 840, 1, 101, 3, 4, 2, 3] => some .sha512
  | [2, 16, 840, 1, 101, 3, 4, 2, 4] => some .sha224
  | _ => none

/-- Whether an AlgorithmIdentifier's parameters are absent or NULL. -/
def paramsNullOrAbsent : List Node → Bool
  | [_] => true
  | [_, p] => p.id == 0x05
  | _ => false

/-- A hash `AlgorithmIdentifier` (parameters NULL or absent). -/
def parseHashAlg (bytes : ByteArray) (n : Node) : Except CertError HashAlg := do
  let ks ← kidsOf 0x30 n "hash AlgorithmIdentifier"
  let some o := ks.head? | throw (.malformed "hash AlgorithmIdentifier")
  let oid ← oidOf bytes o "hash OID"
  need (paramsNullOrAbsent ks) (.malformed "hash parameters")
  match hashOfOid oid with
  | some h => return h
  | none => throw (.malformed "hash OID")

/-- The content of an EXPLICIT context tag `[k]` wrapping exactly one value. -/
def explicit1 (n : Node) (what : String) : Except CertError Node :=
  match n.kids with
  | [x] => .ok x
  | _ => .error (.malformed what)

/-- RSASSA-PSS-params (RFC 4055 §3.1): `[0]` hash (default SHA-1), `[1]` MGF1 with its hash
(default SHA-1), `[2]` salt length (default 20), `[3]` trailer field (must be 1). An unknown
hash or mask generation function is an unsupported algorithm (`none`). -/
def parsePssParams (bytes : ByteArray) (ks : List Node) : Except CertError SigAlg := do
  let ps ← match ks with
    | [_, p] => kidsOf 0x30 p "RSASSA-PSS-params"
    | _ => throw (.malformed "RSASSA-PSS-params")
  let mut h : HashAlg := .sha1
  let mut mgf : HashAlg := .sha1
  let mut salt : Nat := 20
  for p in ps do
    let x ← explicit1 p "RSASSA-PSS-params field"
    if p.id == 0xA0 then
      h ← parseHashAlg bytes x
    else if p.id == 0xA1 then
      let mks ← kidsOf 0x30 x "maskGenAlgorithm"
      match mks with
      | [o, hp] =>
        let oid ← oidOf bytes o "MGF OID"
        need (oid == oidMgf1) (.malformed "MGF OID")
        mgf ← parseHashAlg bytes hp
      | _ => throw (.malformed "maskGenAlgorithm")
    else if p.id == 0xA2 then
      -- at most four bytes: any longer salt exceeds every modulus this module accepts
      let some v := intIn bytes x 4 | throw (.malformed "saltLength")
      need (0 ≤ v) (.malformed "saltLength")
      salt := v.toNat
    else if p.id == 0xA3 then
      need (intIn bytes x 1 == some 1) (.malformed "trailerField")
    else throw (.malformed "RSASSA-PSS-params field")
  return .rsaPss h mgf salt

/-- A signature `AlgorithmIdentifier`. Unknown OIDs are `SigAlg.other` (an unsupported
algorithm, decided at verification), not a parse error. -/
def parseSigAlg (bytes : ByteArray) (n : Node) : Except CertError SigAlg := do
  let ks ← kidsOf 0x30 n "AlgorithmIdentifier"
  let some o := ks.head? | throw (.malformed "AlgorithmIdentifier")
  let oid ← oidOf bytes o "algorithm OID"
  let rsa (h : HashAlg) : Except CertError SigAlg := do
    need (paramsNullOrAbsent ks) (.malformed "RSA signature parameters")
    return .rsaPkcs1 h
  let ec (h : HashAlg) : Except CertError SigAlg := do
    need (ks.length == 1) (.malformed "ECDSA signature parameters")
    return .ecdsa h
  match oid with
  | [1, 2, 840, 113549, 1, 1, 5] => rsa .sha1
  | [1, 2, 840, 113549, 1, 1, 11] => rsa .sha256
  | [1, 2, 840, 113549, 1, 1, 12] => rsa .sha384
  | [1, 2, 840, 113549, 1, 1, 13] => rsa .sha512
  | [1, 2, 840, 113549, 1, 1, 14] => rsa .sha224
  | [1, 2, 840, 113549, 1, 1, 10] => parsePssParams bytes ks
  | [1, 2, 840, 10045, 4, 1] => ec .sha1
  | [1, 2, 840, 10045, 4, 3, 1] => ec .sha224
  | [1, 2, 840, 10045, 4, 3, 2] => ec .sha256
  | [1, 2, 840, 10045, 4, 3, 3] => ec .sha384
  | [1, 2, 840, 10045, 4, 3, 4] => ec .sha512
  | _ => return .other oid

/-- Big-endian number of `len` bytes of `b` from `off`. -/
def beAt (b : ByteArray) (off len : Nat) : Nat :=
  foldB (fun a x => a * 256 + x.toNat) 0 b off (off + len)

/-- `SubjectPublicKeyInfo`: RSA (`RSAPublicKey` inside the BIT STRING, positive modulus and
exponent), EC on P-256/P-384 with an uncompressed point (`04 ‖ X ‖ Y`), else
`PublicKey.other`. -/
def parseSpki (lim : Limits) (bytes : ByteArray) (n : Node) : Except CertError PublicKey := do
  let ks ← kidsOf 0x30 n "SubjectPublicKeyInfo"
  let (alg, bits) ← match ks with
    | [a, b] => pure (a, b)
    | _ => throw (.malformed "SubjectPublicKeyInfo")
  let aks ← kidsOf 0x30 alg "public key AlgorithmIdentifier"
  let some o := aks.head? | throw (.malformed "public key AlgorithmIdentifier")
  let oid ← oidOf bytes o "public key OID"
  need (bits.id == 0x03 && bits.bitUnused bytes == 0) (.malformed "subjectPublicKey")
  if oid == oidRsa then
    need (paramsNullOrAbsent aks) (.malformed "RSA key parameters")
    let inner ← match parseIn lim bytes (bits.cstart + 1) bits.stop with
      | .ok x => pure x
      | .error e => throw (.der e)
    match inner.id == 0x30, inner.kids with
    | true, [nn, ee] =>
      need (nn.id == 0x02 && ee.id == 0x02) (.malformed "RSAPublicKey")
      -- beyond the RSA bounds (sign byte included): unsupported, without building the number
      match intIn bytes nn (Rsa.maxModulusBits / 8 + 1),
          intIn bytes ee (Rsa.maxExponentBits / 8 + 1) with
      | some nv, some ev =>
        need (0 < nv && 0 < ev) (.malformed "RSAPublicKey")
        return .rsa nv.toNat ev.toNat
      | _, _ => return .other oid
    | _, _ => throw (.malformed "RSAPublicKey")
  else if oid == oidEcKey then
    let curveOid ← match aks with
      | [_, c] => oidOf bytes c "EC curve"
      | _ => throw (.malformed "EC key parameters")
    let curve? : Option Curve :=
      if curveOid == [1, 2, 840, 10045, 3, 1, 7] then some .p256
      else if curveOid == [1, 3, 132, 0, 34] then some .p384 else none
    match curve? with
    | none => return .other curveOid
    | some c =>
      match Ecdsa.decodePoint c.curve (bits.bitBytes bytes) with
      | .ok q => return .ec c q
      | .error _ => throw (.malformed "EC public key point")
  else return .other oid

/-- Two decimal digits at `i`. -/
def dig2 (bytes : ByteArray) (i : Nat) : Nat :=
  ((getB bytes i).toNat - 48) * 10 + ((getB bytes (i + 1)).toNat - 48)

/-- UTCTime (`YYMMDDHHMMSSZ`, years 1950–2049, RFC 5280 §4.1.2.5.1) or GeneralizedTime
(`YYYYMMDDHHMMSSZ`, no fractional seconds, §4.1.2.5.2). The DER layer has already checked
the digits and the `Z`. -/
def parseTime (bytes : ByteArray) (n : Node) : Except CertError Time := do
  let c := n.cstart
  let fields? : Option (Nat × Nat) :=
    if n.id == 0x17 && n.len == 13 then
      let yy := dig2 bytes c
      some ((if yy < 50 then 2000 + yy else 1900 + yy), c + 2)
    else if n.id == 0x18 && n.len == 15 then
      some (dig2 bytes c * 100 + dig2 bytes (c + 2), c + 4)
    else none
  let some (y, p) := fields? | throw .badTime
  match Time.ofFields? y (dig2 bytes p) (dig2 bytes (p + 2)) (dig2 bytes (p + 4))
      (dig2 bytes (p + 6)) (dig2 bytes (p + 8)) with
  | some t => return t
  | none => throw .badTime

/-! ### Name rendering -/

/-- Characters escaped in a rendered name: the RFC 4514 separators (so a value cannot fake
another attribute) and the backslash. -/
def isSpecial (ch : Char) : Bool := ch == ',' || ch == '+' || ch == '\\' || ch == '=' ||
  ch == ';' || ch == '<' || ch == '>' || ch == '"'

/-- Characters shown as `\u{…}`: controls, and the bidirectional overrides and isolates that
could reorder what the user reads. -/
def isHidden (ch : Char) : Bool :=
  let n := ch.toNat
  n < 0x20 || (0x7F ≤ n && n < 0xA0) || n == 0x200E || n == 0x200F ||
    (0x202A ≤ n && n ≤ 0x202E) || (0x2066 ≤ n && n ≤ 0x2069) || n == 0xFFFD

/-- Lowercase hexadecimal of a number. -/
def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Escapes one character for display. -/
def escChar (s : String) (ch : Char) : String :=
  if isHidden ch then s ++ "\\u{" ++ hexNat ch.toNat ++ "}"
  else if isSpecial ch then (s.push '\\').push ch
  else s.push ch

/-- A code point as a character, U+FFFD when it is not a Unicode scalar value. -/
def charOf (n : Nat) : Char := if n.isValidChar then Char.ofNat n else '\uFFFD'

/-- Decodes `[i, j)` as UTF-16BE (BMPString; surrogate pairs combined, lone surrogates
U+FFFD). Fuel: one step per code unit. -/
def utf16 (bytes : ByteArray) (i j : Nat) : List Char :=
  go ((j - i) / 2) i []
where
  /-- The decoding loop. -/
  go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc.reverse
    | f + 1, p, acc =>
      let u := beAt bytes p 2
      if 0xD800 ≤ u ∧ u < 0xDC00 ∧ p + 4 ≤ j then
        let v := beAt bytes (p + 2) 2
        if 0xDC00 ≤ v ∧ v < 0xE000 then
          go f (p + 4) (charOf (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00)) :: acc)
        else go f (p + 2) ('\uFFFD' :: acc)
      else go f (p + 2) (charOf u :: acc)

/-- Renders an attribute value: the string types as text (UTF8String; BMPString UTF-16BE;
UniversalString UTF-32BE; T61String as Latin-1; the ASCII types byte for byte), escaped for
display (`escChar`); any other type as `#` and its DER in hexadecimal (RFC 4514 §2.4). -/
def renderValue (bytes : ByteArray) (n : Node) : String :=
  let cs := n.cstart
  let e := n.stop
  let chars : Option (List Char) :=
    if n.id == 0x0C then (String.fromUTF8? (bytes.extract cs e)).map String.toList
    else if n.id == 0x1E then some (utf16 bytes cs e)
    else if n.id == 0x1C then
      some ((List.range (n.len / 4)).map fun k => charOf (beAt bytes (cs + 4 * k) 4))
    else if n.id == 0x13 || n.id == 0x16 || n.id == 0x1A || n.id == 0x12 || n.id == 0x14 then
      some ((List.range n.len).map fun k => Char.ofNat (getB bytes (cs + k)).toNat)
    else none
  match chars with
  | some cs => cs.foldl escChar ""
  | none =>
    foldB (fun s b => s ++ (if b < 16 then "0" else "") ++ hexNat b.toNat) "#" bytes n.start e

/-- The short name of a common attribute type (RFC 4514 §3 and the usual extras), else the
dotted OID. -/
def attrName (oid : List Nat) : String :=
  match oid with
  | [2, 5, 4, 3] => "CN"
  | [2, 5, 4, 4] => "SN"
  | [2, 5, 4, 5] => "serialNumber"
  | [2, 5, 4, 6] => "C"
  | [2, 5, 4, 7] => "L"
  | [2, 5, 4, 8] => "ST"
  | [2, 5, 4, 9] => "STREET"
  | [2, 5, 4, 10] => "O"
  | [2, 5, 4, 11] => "OU"
  | [2, 5, 4, 12] => "title"
  | [2, 5, 4, 42] => "GN"
  | [2, 5, 4, 97] => "organizationIdentifier"
  | [1, 2, 840, 113549, 1, 9, 1] => "emailAddress"
  | [0, 9, 2342, 19200300, 100, 1, 25] => "DC"
  | [0, 9, 2342, 19200300, 100, 1, 1] => "UID"
  | _ => ".".intercalate (oid.map toString)

/-- `Name ::= SEQUENCE OF SET OF AttributeTypeAndValue` (RFC 5280 §4.1.2.4). -/
def parseName (bytes : ByteArray) (n : Node) : Except CertError Name := do
  let rdnNodes ← kidsOf 0x30 n "Name"
  let rdns ← rdnNodes.mapM fun r => do
    let atvs ← kidsOf 0x31 r "RelativeDistinguishedName"
    need (!atvs.isEmpty) (.malformed "RelativeDistinguishedName")
    atvs.mapM fun a => do
      match ← kidsOf 0x30 a "AttributeTypeAndValue" with
      | [t, v] => return ⟨← oidOf bytes t "attribute type", renderValue bytes v⟩
      | _ => throw (.malformed "AttributeTypeAndValue")
  return ⟨n.raw bytes, rdns⟩

/-- **The printable rendering** of a name for the UI: RFC 4514 order (least significant RDN,
e.g. the CN, first), `TYPE=value` joined by `, `, multi-valued RDNs by `+`; separators inside
values are escaped and control/bidi characters shown as `\u{…}` (`escChar`), so a value
cannot pose as another attribute. -/
def Name.render (nm : Name) : String :=
  ", ".intercalate (nm.rdns.reverse.map fun r =>
    "+".intercalate (r.map fun a => attrName a.oid ++ "=" ++ a.value))

/-- The first common name (CN) of a name, rendered, if any (the signer's display name). -/
def Name.commonName? (nm : Name) : Option String :=
  (nm.rdns.flatten.find? (·.oid == [2, 5, 4, 3])).map (·.value)

/-! ### Extensions -/

/-- The extension types this module processes or recognises: basicConstraints, keyUsage,
extendedKeyUsage (interpreted); subjectAltName, subjectKeyIdentifier, authorityKeyIdentifier
(recognised, informational). Anything else marked critical makes the certificate unusable. -/
def knownExt (oid : List Nat) : Bool :=
  oid == [2, 5, 29, 19] || oid == [2, 5, 29, 15] || oid == [2, 5, 29, 37] ||
    oid == [2, 5, 29, 17] || oid == [2, 5, 29, 14] || oid == [2, 5, 29, 35]

/-- Parses the DER inside an extension's OCTET STRING, in place. -/
def inner (lim : Limits) (bytes : ByteArray) (os : Node) : Except CertError Node :=
  match parseIn lim bytes os.cstart os.stop with
  | .ok x => .ok x
  | .error e => .error (.der e)

/-- `BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE, pathLenConstraint INTEGER
(0..MAX) OPTIONAL }`. -/
def parseBasic (bytes : ByteArray) (n : Node) : Except CertError BasicConstraints := do
  let ks ← kidsOf 0x30 n "basicConstraints"
  let (ca, rest) := match ks with
    | k :: r => if k.id == 0x01 then (k.boolVal bytes, r) else (false, ks)
    | [] => (false, [])
  match rest with
  | [] => return ⟨ca, none⟩
  | [p] =>
    -- at most eight bytes (a value below 2⁶³, far beyond any `maxCertChain`)
    match intIn bytes p 8 with
    | some v =>
      need (0 ≤ v) (.malformed "pathLenConstraint")
      return ⟨ca, some v.toNat⟩
    | none => throw (.malformed "pathLenConstraint")
  | _ => throw (.malformed "basicConstraints")

/-- `KeyUsage ::= BIT STRING` as a mask: named bit `i` (the `i`-th bit from the start) is bit
`i` of the result. Only the first two bytes are read (bits 0–8 are named). -/
def parseKeyUsage (bytes : ByteArray) (n : Node) : Except CertError Nat := do
  need (n.id == 0x03 && 2 ≤ n.len) (.malformed "keyUsage")
  let rev (b : UInt8) : Nat :=
    (List.range 8).foldl (fun a k => if (b >>> k.toUInt8) &&& 1 == 1 then a ||| (1 <<< (7 - k))
      else a) 0
  let b0 := getB bytes (n.cstart + 1)
  let b1 := if 3 ≤ n.len then getB bytes (n.cstart + 2) else 0
  return rev b0 ||| (rev b1 <<< 8)

/-- `ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId`. -/
def parseEku (bytes : ByteArray) (n : Node) : Except CertError (List (List Nat)) := do
  let ks ← kidsOf 0x30 n "extendedKeyUsage"
  need (!ks.isEmpty) (.malformed "extendedKeyUsage")
  ks.mapM fun k => oidOf bytes k "KeyPurposeId"

/-- `Extensions ::= SEQUENCE SIZE (1..MAX) OF Extension`, `Extension ::= SEQUENCE { extnID,
critical BOOLEAN DEFAULT FALSE, extnValue OCTET STRING }`. -/
def parseExts (lim : Limits) (bytes : ByteArray) (n : Node) : Except CertError Extensions := do
  let ks ← kidsOf 0x30 n "Extensions"
  need (!ks.isEmpty) (.malformed "Extensions")
  let mut ex : Extensions := {}
  let mut all : Array ExtInfo := #[]
  let mut unk : Array (List Nat) := #[]
  for k in ks do
    let parts ← kidsOf 0x30 k "Extension"
    let (o, crit, v) ← match parts with
      | [o, v] => pure (o, false, v)
      | [o, c, v] =>
        if c.id == 0x01 then pure (o, c.boolVal bytes, v) else throw (.malformed "critical")
      | _ => throw (.malformed "Extension")
    let oid ← oidOf bytes o "extnID"
    need (v.id == 0x04) (.malformed "extnValue")
    all := all.push ⟨oid, crit⟩
    if oid == [2, 5, 29, 19] then
      need ex.basic.isNone (.duplicateExtension oid)
      ex := { ex with basic := some (← parseBasic bytes (← inner lim bytes v)) }
    else if oid == [2, 5, 29, 15] then
      need ex.keyUsage.isNone (.duplicateExtension oid)
      ex := { ex with keyUsage := some (← parseKeyUsage bytes (← inner lim bytes v)) }
    else if oid == [2, 5, 29, 37] then
      need ex.eku.isNone (.duplicateExtension oid)
      ex := { ex with eku := some (← parseEku bytes (← inner lim bytes v)) }
    else if crit && !knownExt oid then
      unk := unk.push oid
  return { ex with all := all.toList, unknownCritical := unk.toList }

/-! ### The certificate -/

/-- **Parses a certificate** that fills `bytes` exactly (RFC 5280 §4.1). -/
def parseCert (lim : Limits) (bytes : ByteArray) : Except CertError Cert := do
  let top ← match parse lim bytes with
    | .ok x => pure x
    | .error e => throw (.der e)
  let (tbsN, algN, sigN) ← match top.id == 0x30, top.kids with
    | true, [t, a, s] => pure (t, a, s)
    | _, _ => throw (.malformed "Certificate")
  let tks ← kidsOf 0x30 tbsN "TBSCertificate"
  -- version [0] EXPLICIT, DEFAULT v1
  let (version, tks) ← match tks with
    | v :: r =>
      if v.id == 0xA0 then do
        let x ← explicit1 v "version"
        need (x.id == 0x02) (.malformed "version")
        -- a minimal INTEGER longer than one byte is outside 0..2
        let n := (intIn bytes x 1).getD 3
        need (0 ≤ n && n ≤ 2) .badVersion
        pure (n.toNat, r)
      else pure (0, tks)
    | [] => throw (.malformed "TBSCertificate")
  let (serialN, sigAlgN, issN, valN, subjN, spkiN, rest) ← match tks with
    | s :: a :: i :: v :: sj :: k :: r => pure (s, a, i, v, sj, k, r)
    | _ => throw (.malformed "TBSCertificate")
  let some serial := intIn bytes serialN maxSerialBytes | throw (.malformed "serialNumber")
  need (bytesEq (sigAlgN.raw bytes) (algN.raw bytes)) .algMismatch
  let sigAlg ← parseSigAlg bytes algN
  let issuer ← parseName bytes issN
  let subject ← parseName bytes subjN
  let (nb, na) ← match ← kidsOf 0x30 valN "Validity" with
    | [a, b] => pure (← parseTime bytes a, ← parseTime bytes b)
    | _ => throw (.malformed "Validity")
  let key ← parseSpki lim bytes spkiN
  -- issuerUniqueID [1], subjectUniqueID [2] (v2, v3), extensions [3] (v3), in order
  let rest1 := match rest with
    | u :: r => if u.id == 0x81 then r else rest
    | [] => []
  let rest' := match rest1 with
    | u :: r => if u.id == 0x82 then r else rest1
    | [] => []
  need (rest'.length == rest.length || 1 ≤ version) .badVersion
  let exts ← match rest' with
    | [] => pure {}
    | [e] =>
      if e.id == 0xA3 then do
        need (version == 2) .badVersion
        parseExts lim bytes (← explicit1 e "extensions")
      else throw (.malformed "TBSCertificate")
    | _ => throw (.malformed "TBSCertificate")
  need (sigN.id == 0x03 && sigN.bitUnused bytes == 0) (.malformed "signatureValue")
  return { der := bytes, tbs := tbsN.raw bytes, version, serial,
           sigAlg, issuer, subject, notBefore := nb, notAfter := na, key, exts,
           sigValue := sigN.bitBytes bytes }

/-- Parses a certificate that is a node of a larger encoding (e.g. the CMS certificate bag);
its bytes are copied out first. -/
def parseCertNode (lim : Limits) (bytes : ByteArray) (n : Node) : Except CertError Cert :=
  parseCert lim (n.raw bytes)

/-! ## Signature verification of a link -/

/-- The outcome of checking one signature. -/
inductive LinkResult where
  /-- The signature is valid. -/
  | ok
  /-- The signature does not verify (or key and algorithm do not match). -/
  | invalid
  /-- The algorithm, hash, key type or key size is not supported. -/
  | unsupported
  deriving Repr, DecidableEq, Inhabited

/-- Maps an RSA failure: limits of this implementation are `unsupported`, the rest
`invalid`. -/
def ofRsa : Except Rsa.Failure Unit → LinkResult
  | .ok () => .ok
  | .error .keyTooLarge | .error .exponentTooLarge | .error .unsupportedHash => .unsupported
  | .error _ => .invalid

/-- The digest of `msg` under the hash of a signature algorithm (`none` when the algorithm is
unknown or its hash has no implementation). -/
def linkDigest (alg : SigAlg) (msg : ByteArray) : Option ByteArray :=
  match alg with
  | .rsaPkcs1 h | .rsaPss h _ _ | .ecdsa h => h.fn?.map (·.hash msg)
  | .other _ => none

/-- **Verifies a signature** given the message digest `d = linkDigest alg msg` (computed once
per certificate and shared by all candidate issuers, task 14.17). -/
def verifyLinkDigest (key : PublicKey) (alg : SigAlg) (d : Option ByteArray) (sig : ByteArray) :
    LinkResult :=
  match alg, key with
  | .rsaPkcs1 h, .rsa n e =>
    match d with
    | none => .unsupported
    | some dg => ofRsa (Rsa.verifyPkcs1v15Digest ⟨n, e⟩ h dg sig)
  | .rsaPss h m salt, .rsa n e =>
    match h.fn?, m.fn?, d with
    | some f, some g, some dg => ofRsa (Rsa.verifyPssWith ⟨n, e⟩ f g salt dg sig)
    | _, _, _ => .unsupported
  | .ecdsa _, .ec c q =>
    match d with
    | some dg =>
      match Ecdsa.decodeDer sig with
      | some (r, s) => if (Ecdsa.verifyDigest c q dg r s).isOk then .ok else .invalid
      | none => .invalid
    | none => .unsupported
  | .other _, _ => .unsupported
  | _, .other _ => .unsupported
  | _, _ => .invalid

/-- **Verifies a signature** over `msg` (a TBSCertificate) made with algorithm `alg` by the
holder of `key`. -/
def verifyLink (key : PublicKey) (alg : SigAlg) (msg sig : ByteArray) : LinkResult :=
  verifyLinkDigest key alg (linkDigest alg msg) sig

/-- Verifies `c`'s signature with the key of `issuer`. -/
def verifiedBy (c issuer : Cert) : LinkResult :=
  verifyLink issuer.key c.sigAlg c.tbs c.sigValue

/-! ## Chain building -/

/-- The chain status the verdict (task 14.8) reports. -/
inductive ChainStatus where
  /-- A path to an anchor exists and every check passed. -/
  | trusted
  /-- A check failed (bad signature, CA/keyUsage/EKU/pathLen violation) or the chain ends at
  a self-signed certificate that is not an anchor. -/
  | untrusted
  /-- Some certificate on the path is outside its validity period at `now` (expired or not
  yet valid; the reason says which). -/
  | expired
  /-- No issuer was found for some certificate (a missing intermediate or unknown CA). -/
  | incomplete
  /-- The path could not be judged: unknown critical extension, unsupported algorithm or key,
  unparseable certificate, a chain longer than `Limits.maxCertChain`, or a bag of more than
  `Limits.maxCertBag` certificates. -/
  | unsupported
  deriving Repr, DecidableEq, Inhabited

/-- Why a chain has its status. `i` is a position on the path (0 = signer). -/
inductive Reason where
  /-- Every check passed. -/
  | ok
  /-- The signer certificate does not parse. -/
  | badCertificate (e : CertError)
  /-- Certificate `i` has a critical extension this module does not process. -/
  | unknownCriticalExtension (i : Nat) (oid : List Nat)
  /-- Certificate `i`'s signature uses an algorithm, hash or key that cannot be checked. -/
  | unsupportedAlgorithm (i : Nat)
  /-- The path would exceed `Limits.maxCertChain` certificates (the limit). -/
  | chainTooLong (limit : Nat)
  /-- The certificate bag holds `count` certificates, more than `Limits.maxCertBag` (`limit`):
  it is not searched (task 14.17). -/
  | tooManyCertificates (count limit : Nat)
  /-- Certificate `i` names an issuer that is present, but no such issuer's key verifies its
  signature. -/
  | badSignature (i : Nat)
  /-- Certificate `i` issues another but is not a CA (basicConstraints). -/
  | notCA (i : Nat)
  /-- Certificate `i`'s pathLenConstraint `pathLen` is below the number of intermediates
  under it. -/
  | pathLenExceeded (i pathLen : Nat)
  /-- Certificate `i` issues another but its keyUsage lacks keyCertSign. -/
  | noKeyCertSign (i : Nat)
  /-- The signer's keyUsage has neither digitalSignature nor nonRepudiation. -/
  | signerKeyUsage
  /-- The signer's extendedKeyUsage allows no document-signing purpose (`ekuAccepted`). -/
  | signerEku
  /-- No certificate in the bag or the anchors is named as certificate `i`'s issuer. -/
  | issuerNotFound (i : Nat)
  /-- Certificate `i` is self-signed and not an anchor. -/
  | selfSignedNotAnchor (i : Nat)
  /-- Certificate `i` expired before `now`. -/
  | expiredAt (i : Nat)
  /-- Certificate `i` is not valid until after `now`. -/
  | notYetValid (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What chain building never checks (stated in the verdict, task 14.8). -/
def uncheckedAspects : List String :=
  ["name constraints", "certificate policies", "revocation"]

/-- The result of chain building. -/
structure ChainResult where
  /-- The status. -/
  status : ChainStatus
  /-- The reason (the first problem in the order of the module doc). -/
  reason : Reason
  /-- The path, signer first; it ends with the anchor when one was reached. -/
  path : List Cert
  deriving Inhabited

/-- Whether a certificate's issuer and subject names are byte-equal (self-issued). -/
def Cert.selfIssued (c : Cert) : Bool := bytesEq c.issuer.raw c.subject.raw

/-- Whether `now` is inside the validity period (both ends included, RFC 5280 §4.1.2.5). -/
def Cert.validAt (c : Cert) (now : Time) : Bool := decide (c.notBefore ≤ now ∧ now ≤ c.notAfter)

/-- keyUsage bit `k` is set, or there is no keyUsage extension. -/
def Cert.kuAllows (c : Cert) (k : Nat) : Bool :=
  match c.exts.keyUsage with
  | none => true
  | some m => (m >>> k) % 2 == 1

/-- Whether a certificate may act as an issuer: basicConstraints `cA` TRUE, or — for an
anchor only — no basicConstraints in a v1/v2 certificate. -/
def Cert.caOk (c : Cert) (isAnchor : Bool) : Bool :=
  match c.exts.basic with
  | some b => b.ca
  | none => isAnchor && c.version < 2

/-- The extended key usages accepted for a document signer (see the module doc). -/
def docSigningEkus : List (List Nat) :=
  [[2, 5, 29, 37, 0], [1, 3, 6, 1, 5, 5, 7, 3, 4], [1, 3, 6, 1, 5, 5, 7, 3, 36],
   [1, 2, 840, 113583, 1, 1, 5], [1, 3, 6, 1, 4, 1, 311, 10, 3, 12]]

/-- **The EKU policy for document signing**: no EKU extension, or one listing a purpose of
`docSigningEkus`. -/
def ekuAccepted (c : Cert) : Bool :=
  match c.exts.eku with
  | none => true
  | some ps => ps.any fun p => docSigningEkus.contains p

/-- Whether `c` is (byte for byte) one of `cs`. -/
def memCert (cs : List Cert) (c : Cert) : Bool := cs.any fun a => bytesEq a.der c.der

/-- Whether a bag certificate would pass the issuer checks at `now` (the search priority). -/
def goodIssuer (now : Time) (c : Cert) : Bool :=
  c.validAt now && c.caOk false && c.kuAllows 5 && c.exts.unknownCritical.isEmpty

/-- The outcome of looking for the issuer of one certificate. -/
inductive Search where
  /-- An anchor verified the certificate. -/
  | anchor (a : Cert)
  /-- A bag certificate verified the certificate. -/
  | bag (b : Cert)
  /-- No candidate verified it: `matched` some candidate had the right name, `unsup` some
  candidate's check was unsupported. -/
  | none (matched unsup : Bool)

/-- `firstVerifying` with `c`'s digest `d` computed once (task 14.17). -/
def firstVerifyingD (c : Cert) (d : Option ByteArray) :
    List Cert → Bool → Option Cert × Bool
  | [], unsup => (none, unsup)
  | k :: ks, unsup =>
    match verifyLinkDigest k.key c.sigAlg d c.sigValue with
    | .ok => (some k, unsup)
    | .unsupported => firstVerifyingD c d ks true
    | .invalid => firstVerifyingD c d ks unsup

/-- Tries candidates in order; the first that verifies `c` wins. The TBSCertificate is
hashed once for the whole list. -/
def firstVerifying (c : Cert) (ks : List Cert) (unsup : Bool) : Option Cert × Bool :=
  firstVerifyingD c (linkDigest c.sigAlg c.tbs) ks unsup

/-- **Finds the issuer** of `c`: anchors first, then good bag certificates, then the other bag
certificates; candidates have a subject byte-equal to `c`'s issuer and are not on `path`. -/
def findIssuer (anchors bag path : List Cert) (now : Time)
    (c : Cert) : Search :=
  let named (cs : List Cert) := cs.filter fun k =>
    bytesEq k.subject.raw c.issuer.raw && !memCert path k
  let as := named anchors
  let bs := named bag
  match firstVerifying c as false with
  | (some a, _) => .anchor a
  | (none, u1) =>
    match firstVerifying c (bs.filter (goodIssuer now) ++ bs.filter (!goodIssuer now ·))
        u1 with
    | (some b, _) => .bag b
    | (none, u2) => .none (!(as.isEmpty && bs.isEmpty)) u2

/-- How the walk up the chain ended. -/
inductive End where
  /-- The last certificate of the path is an anchor. -/
  | anchored
  /-- The limit was reached while an issuer was still available. -/
  | tooLong
  /-- The last certificate's issuer is named by candidates none of which verifies it
  (`unsup`: some check was unsupported). -/
  | badSig (unsup : Bool)
  /-- The last certificate is self-signed (its own key verifies it) and not an anchor. -/
  | selfSigned
  /-- No candidate is named as the last certificate's issuer. -/
  | noIssuer
  deriving Repr, DecidableEq, Inhabited

/-- **The walk**: `path` is the reversed path (current certificate first); one issuer per
fuel unit. -/
def walk (anchors bag : List Cert) (now : Time) :
    Nat → List Cert → List Cert × End
  | _, [] => ([], .noIssuer)
  | fuel, c :: rest =>
    let path := c :: rest
    if memCert anchors c then (path, .anchored)
    else
      match findIssuer anchors bag path now c, fuel with
      | .anchor _, 0 | .bag _, 0 => (path, .tooLong)
      | .anchor a, _ + 1 => (a :: path, .anchored)
      | .bag b, f + 1 => walk anchors bag now f (b :: path)
      | .none matched unsup, _ =>
        if c.selfIssued then
          match verifiedBy c c with
          | .ok => (path, .selfSigned)
          | .unsupported => (path, .badSig true)
          | .invalid => (path, .badSig false)
        else if matched then (path, .badSig unsup) else (path, .noIssuer)

/-- The first index `i < xs.length` where `p i x` holds. -/
def findIdx (xs : List Cert) (p : Nat → Cert → Bool) : Option Nat :=
  ((List.range xs.length).zip xs).find? (fun (i, x) => p i x) |>.map (·.1)

/-- The number of certificates of `xs` that are not self-issued. -/
def nonSelfIssued (xs : List Cert) : Nat := (xs.filter (!·.selfIssued)).length

/-- The CA/pathLen/keyUsage violation of the issuer at position `j ≥ 1` of `p` (signer
first), `anchor` when it is the anchor. -/
def issuerProblem (p : List Cert) (j : Nat) (c : Cert) (anchor : Bool) : Option Reason :=
  if !c.caOk anchor then some (.notCA j)
  else if !c.kuAllows 5 then some (.noKeyCertSign j)
  else
    match c.exts.basic.bind (·.pathLen) with
    | some m =>
      if m < nonSelfIssued ((p.take j).drop 1) then some (.pathLenExceeded j m) else none
    | none => none

/-- The first CA/pathLen/keyUsage violation among the issuers (positions `≥ 1`) of a path
(signer first); `anchored` when the last certificate is the anchor. -/
def issuersProblem (p : List Cert) (anchored : Bool) : Option Reason :=
  ((List.range p.length).zip p).findSome? fun (j, c) =>
    if j = 0 then none else issuerProblem p j c (anchored && j + 1 = p.length)

/-- The signer's keyUsage/EKU violation, if any (the signer is the head of the path). -/
def signerProblem (p : List Cert) : Option Reason :=
  match p.head? with
  | some s =>
    if !(s.kuAllows 0 || s.kuAllows 1) then some .signerKeyUsage
    else if !ekuAccepted s then some .signerEku else none
  | none => none

/-- The first certificate outside its validity period at `now`, as a reason. -/
def validityProblem (now : Time) (p : List Cert) : Option Reason :=
  ((List.range p.length).zip p).findSome? fun (i, c) =>
    if now < c.notBefore then some (Reason.notYetValid i)
    else if c.notAfter < now then some (.expiredAt i) else none

/-- The first unknown critical extension on a path, with its position. -/
def criticalProblem (p : List Cert) : Nat × List Nat :=
  (((List.range p.length).zip p).findSome? fun (i, c) =>
    c.exts.unknownCritical.head?.map (i, ·)).getD (0, [])

/-- **Judges a path** (signer first) and how the walk ended, in the priority order of the
module doc. -/
def judge (lim : Limits) (now : Time) (p : List Cert) (e : End) : ChainStatus × Reason :=
  let n := p.length
  if !p.all (·.exts.unknownCritical.isEmpty) then
    (.unsupported, .unknownCriticalExtension (criticalProblem p).1 (criticalProblem p).2)
  else
  match e with
  | .badSig false => (.untrusted, .badSignature (n - 1))
  | .badSig true => (.unsupported, .unsupportedAlgorithm (n - 1))
  | .tooLong => (.unsupported, .chainTooLong lim.maxCertChain)
  | .noIssuer | .selfSigned | .anchored =>
  match issuersProblem p (e == .anchored), signerProblem p with
  | some r, _ => (.untrusted, r)
  | none, some r => (.untrusted, r)
  | none, none =>
  match e with
  | .noIssuer => (.incomplete, .issuerNotFound (n - 1))
  | .selfSigned => (.untrusted, .selfSignedNotAnchor (n - 1))
  | _ =>
    if p.all (·.validAt now) then (.trusted, .ok)
    else (.expired, (validityProblem now p).getD .ok)

/-- The result for a bag of `count` certificates, over `Limits.maxCertBag`: `unsupported`,
the path is the signer alone. -/
def tooManyResult (lim : Limits) (count : Nat) (signer : Cert) : ChainResult :=
  ⟨.unsupported, .tooManyCertificates count lim.maxCertBag, [signer]⟩

/-- **Builds and judges the chain** of `signer` through `bag` to `anchors` at time `now`. The
path holds at most `max 1 lim.maxCertChain` certificates. A bag of more than
`lim.maxCertBag` certificates is refused before any signature check (`tooManyResult`). -/
def buildChain (lim : Limits) (anchors bag : List Cert) (now : Time)
    (signer : Cert) : ChainResult :=
  if lim.maxCertBag < bag.length then tooManyResult lim bag.length signer
  else
  let (rev, e) := walk anchors bag now (lim.maxCertChain - 1) [signer]
  let p := rev.reverse
  let (st, r) := judge lim now p e
  ⟨st, r, p⟩

/-- Parses the certificates of a bag, dropping those that do not parse (they cannot be on a
path). -/
def parseAll (lim : Limits) (ders : List ByteArray) : List Cert :=
  ders.filterMap fun d => (parseCert lim d).toOption

/-- **Chain building from encodings**: the signer certificate, the bag and the anchors as
DER; a signer that does not parse is `unsupported` with `badCertificate`; a bag of more than
`lim.maxCertBag` encodings is refused before any of them is parsed. -/
def verifyChainDer (lim : Limits) (anchors bag : List ByteArray) (now : Time)
    (signer : ByteArray) : ChainResult :=
  match parseCert lim signer with
  | .error e => ⟨.unsupported, .badCertificate e, []⟩
  | .ok s =>
    if lim.maxCertBag < bag.length then tooManyResult lim bag.length s
    else buildChain lim (parseAll lim anchors) (parseAll lim bag) now s

/-! ## Theorems -/

/-- With `c`'s own digest, the digest-level check is `verifiedBy`. -/
theorem verifyLinkDigest_eq (c k : Cert) :
    verifyLinkDigest k.key c.sigAlg (linkDigest c.sigAlg c.tbs) c.sigValue = verifiedBy c k :=
  rfl

/-- The candidate `firstVerifyingD` returns (with `c`'s digest) is one of the candidates and
verifies `c`. -/
theorem firstVerifyingD_some {c k : Cert} : ∀ {ks : List Cert} {u u' : Bool},
    firstVerifyingD c (linkDigest c.sigAlg c.tbs) ks u = (some k, u') →
      k ∈ ks ∧ verifiedBy c k = .ok
  | [], _, _, h => by simp [firstVerifyingD] at h
  | k' :: ks, u, u', h => by
    unfold firstVerifyingD at h
    rw [verifyLinkDigest_eq] at h
    split at h
    · next heq =>
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨List.mem_cons_self .., heq⟩
    · have := firstVerifyingD_some h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · have := firstVerifyingD_some h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- The candidate `firstVerifying` returns is one of the candidates and verifies `c`. -/
theorem firstVerifying_some {c k : Cert} {ks : List Cert} {u u' : Bool}
    (h : firstVerifying c ks u = (some k, u')) : k ∈ ks ∧ verifiedBy c k = .ok :=
  firstVerifyingD_some h

/-- An issuer found among the anchors is an anchor whose key verifies `c`. -/
theorem findIssuer_anchor {anchors bag path : List Cert} {now : Time} {c a : Cert}
    (h : findIssuer anchors bag path now c = .anchor a) :
    a ∈ anchors ∧ verifiedBy c a = .ok := by
  unfold findIssuer at h
  simp only at h
  split at h
  · next a' u heq =>
    cases h
    have := firstVerifying_some heq
    exact ⟨(List.mem_filter.mp this.1).1, this.2⟩
  · split at h <;> cases h

/-- An issuer found in the bag is a bag certificate whose key verifies `c`. -/
theorem findIssuer_bag {anchors bag path : List Cert} {now : Time} {c b : Cert}
    (h : findIssuer anchors bag path now c = .bag b) :
    b ∈ bag ∧ verifiedBy c b = .ok := by
  unfold findIssuer at h
  simp only at h
  split at h
  · cases h
  · split at h
    · next b' u heq =>
      cases h
      have := firstVerifying_some heq
      refine ⟨?_, this.2⟩
      rcases List.mem_append.mp this.1 with h1 | h1 <;>
        exact (List.mem_filter.mp (List.mem_filter.mp h1).1).1
    · cases h

/-- A reversed path (issuer first) in which every certificate's signature is verified by the
key of the certificate before it. -/
def Linked : List Cert → Prop
  | x :: y :: r => verifiedBy y x = .ok ∧ Linked (y :: r)
  | _ => True

/-- A member of a list of certificates is found by `memCert`. -/
theorem memCert_of_mem {cs : List Cert} {c : Cert} (h : c ∈ cs) : memCert cs c = true := by
  unfold memCert
  exact List.any_eq_true.mpr ⟨c, h, by simp [bytesEq]⟩

/-- **The walk invariant**: the walk only prepends issuers to the path (the signer stays
last), adds at most one per fuel unit, keeps every link verified, and ends `anchored` only
with an anchor in front. -/
theorem walk_spec (anchors bag : List Cert) (now : Time) :
    ∀ (fuel : Nat) (path : List Cert), path ≠ [] → Linked path →
      let r := walk anchors bag now fuel path
      (∃ ext, r.1 = ext ++ path) ∧ r.1.length ≤ path.length + fuel ∧ Linked r.1 ∧
      (r.2 = .anchored → ∃ a rest, r.1 = a :: rest ∧ memCert anchors a = true)
  | _, [], hne, _ => absurd rfl hne
  | fuel, c :: rest, _, hl => by
    have base : ∀ e : End, e ≠ .anchored →
        ((∃ ext, c :: rest = ext ++ c :: rest) ∧ (c :: rest).length ≤ (c :: rest).length + fuel ∧
          Linked (c :: rest) ∧
          (e = .anchored → ∃ a rest', c :: rest = a :: rest' ∧ memCert anchors a = true)) :=
      fun e he => ⟨⟨[], rfl⟩, by omega, hl, fun h => absurd h he⟩
    unfold walk
    dsimp only
    split
    · next hm => exact ⟨⟨[], rfl⟩, by simp, hl, fun _ => ⟨c, rest, rfl, hm⟩⟩
    · split
      · exact base .tooLong (by decide)
      · exact base .tooLong (by decide)
      · next a f hf =>
        have := findIssuer_anchor hf
        exact ⟨⟨[a], rfl⟩, by simp, ⟨this.2, hl⟩, fun _ => ⟨a, _, rfl, memCert_of_mem this.1⟩⟩
      · next b f hf =>
        have hb := findIssuer_bag hf
        have ih := walk_spec anchors bag now f (b :: c :: rest) (by simp) ⟨hb.2, hl⟩
        dsimp only at ih
        obtain ⟨⟨ext, he⟩, hlen, hl', ha⟩ := ih
        refine ⟨⟨ext ++ [b], by simp [he]⟩, by simp at hlen ⊢; omega, hl', ha⟩
      · repeat' split
        all_goals exact base _ (by simp)

/-- `judge` says `trusted` only for an anchored path whose certificates are all valid at
`now`, carry no unknown critical extension, and pass the issuer and signer checks. -/
theorem judge_trusted {lim : Limits} {now : Time} {p : List Cert} {e : End} {r : Reason}
    (h : judge lim now p e = (.trusted, r)) :
    e = .anchored ∧ (∀ c ∈ p, c.validAt now = true) ∧
      (∀ c ∈ p, c.exts.unknownCritical = []) ∧ issuersProblem p true = none ∧
      signerProblem p = none := by
  unfold judge at h
  split at h
  · cases h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.isEmpty_iff] at hc
    cases e with
    | badSig u => cases u <;> simp at h
    | tooLong => simp at h
    | noIssuer => simp at h; split at h <;> simp_all
    | selfSigned => simp at h; split at h <;> simp_all
    | anchored =>
      simp only at h
      split at h
      · cases h
      · cases h
      · next hi hs =>
        simp only [beq_self_eq_true] at hi
        split at h
        · next hv =>
          exact ⟨rfl, List.all_eq_true.mp hv, hc, hi, hs⟩
        · cases h

/-- **Bounded chains**: a path holds at most `max 1 lim.maxCertChain` certificates. -/
theorem buildChain_length (lim : Limits) (anchors bag : List Cert) (now : Time)
    (signer : Cert) :
    (buildChain lim anchors bag now signer).path.length ≤ max 1 lim.maxCertChain := by
  unfold buildChain
  split
  · simp only [tooManyResult, List.length_singleton]; omega
  obtain ⟨-, hlen, -, -⟩ :=
    walk_spec anchors bag now (lim.maxCertChain - 1) [signer] (by simp) trivial
  generalize walk anchors bag now (lim.maxCertChain - 1) [signer] = w at *
  obtain ⟨rev, e⟩ := w
  dsimp only at hlen ⊢
  simp only [List.length_reverse, List.length_singleton] at hlen ⊢
  omega

/-- **Soundness of `trusted`**: the path starts at the signer, each certificate's signature
is verified by the next one's key (`Linked` on the reversed path), the last certificate is
one of the anchors (byte for byte), every certificate is valid at `now` and has no unknown
critical extension, and the issuer (CA, pathLen, keyCertSign) and signer (keyUsage, EKU)
checks found nothing. -/
theorem buildChain_trusted {lim : Limits} {anchors bag : List Cert} {now : Time}
    {signer : Cert} (h : (buildChain lim anchors bag now signer).status = .trusted) :
    let p := (buildChain lim anchors bag now signer).path
    p.head? = some signer ∧ Linked p.reverse ∧
      (∃ a, p.getLast? = some a ∧ memCert anchors a = true) ∧
      (∀ c ∈ p, c.validAt now = true ∧ c.exts.unknownCritical = []) ∧
      issuersProblem p true = none ∧ signerProblem p = none := by
  unfold buildChain at h ⊢
  by_cases hb : lim.maxCertBag < bag.length
  · simp [hb, tooManyResult] at h
  simp only [hb, ↓reduceIte] at h ⊢
  obtain ⟨⟨ext, he⟩, -, hl, ha⟩ :=
    walk_spec anchors bag now (lim.maxCertChain - 1) [signer] (by simp) trivial
  generalize walk anchors bag now (lim.maxCertChain - 1) [signer] = w at *
  obtain ⟨rev, e⟩ := w
  dsimp only at h he hl ha ⊢
  generalize hj : judge lim now rev.reverse e = j at *
  obtain ⟨st, r⟩ := j
  dsimp only at h ⊢
  subst h
  obtain ⟨rfl, hv, hc, hi, hs⟩ := judge_trusted hj
  obtain ⟨a, rest, rfl, hm⟩ := ha rfl
  refine ⟨?_, by simpa using hl, ⟨a, by simp, hm⟩, fun c hc' => ⟨hv c hc', hc c hc'⟩, hi, hs⟩
  rw [he]; simp

/-! ## Checks -/

#guard daysFromCivil 1970 1 1 == 0
#guard daysFromCivil 2000 3 1 == 11017
#guard daysFromCivil 1969 12 31 == -1
#guard civilFromDays 11017 == (2000, 3, 1)
#guard civilFromDays (-1) == (1969, 12, 31)
#guard (Time.ofFields? 2026 12 5 12 0 0).map (·.unix) == some 1796472000
#guard (Time.ofFields? 2025 2 29 0 0 0).isNone
#guard (Time.ofFields? 2024 2 29 0 0 0).isSome
#guard (Time.ofUnix 1796472000).render == "2026-12-05 12:00:00Z"
#guard (Time.ofUnix (-1)).render == "1969-12-31 23:59:59Z"
#guard "a,b".foldl escChar "" == "a\\,b"
#guard "x\u202Ey".foldl escChar "" == "x\\u{202e}y"

end SafePdf.Core.Sig.X509
