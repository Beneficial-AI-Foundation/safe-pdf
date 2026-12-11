import SafePdf.Core.Der
import SafePdf.Core.Crypt
import SafePdf.Core.Crypt.Ecdsa

/-!
# CMS `SignedData` for PDF signatures (Plan.md §6 Phase 14, task 14.6)

RFC 5652 (CMS) as ISO 32000-2 §12.8.3.3 and ETSI EN 319 142-1 (PAdES) use it, over the DER
layer of task 14.1 (`Core.Der`) and the verification primitives of tasks 14.2–14.4. Pure: the
caller passes the decoded `/Contents` bytes and the ByteRange bytes (task 14.7's `covered`);
the result is plain data for the verdict (task 14.8). Certificate *trust* is not judged here
(that is X.509, task 14.5, joined by 14.8): this module finds the signer certificate in the
certificate bag, reads just enough of it (issuer, serial number, subjectKeyIdentifier,
SubjectPublicKeyInfo) to check the signature, and hands back its raw bytes and the bag.

## What is parsed

* **`/Contents`** (`parseContents`): one complete DER value followed only by zero bytes (the
  hex string is zero-padded); any other trailing byte is `CmsError.trailing`
  (`parseContents_ok_iff`; the strict-prefix theorem `Der.parseIn_trailing` says the plain
  strict parse would refuse the padding, `parseContents_padded`).
* **ContentInfo** `{ id-signedData, [0] SignedData }`; **SignedData** `{ version (1, 3, 4 or
  5), digestAlgorithms SET (not cross-checked: a one-pass hint), encapContentInfo
  { eContentType = id-data, [0] eContent OPTIONAL }, [0] certificates OPTIONAL, [1] crls
  OPTIONAL (ignored; recorded in `CmsResult.crls`), signerInfos SET }`.
* **Exactly one SignerInfo** (decision): PAdES (EN 319 142-1 §6.3) and ISO 32000-2 allow one
  signer per signature; two or more are refused as `CmsError.multipleSigners` (never "valid
  because one of them is"), none as `noSigner`.
* **sid** (SignerInfo version 1 with `issuerAndSerialNumber`, 3 with `subjectKeyIdentifier`,
  RFC 5652 §5.3): `issuerAndSerialNumber` matches a bag certificate whose raw issuer `Name` DER and
  serial-number content bytes are equal (DER INTEGERs are minimal, so equal numbers have
  equal bytes); `subjectKeyIdentifier` (`[0]`) matches the certificate's SKI extension
  (2.5.29.14), parsed here. No match is `signerNotFound`; several different matching
  certificates are `ambiguousSigner` (byte-identical duplicates are fine).
* **Signed attributes** (RFC 5652 §5.3, §11): every attribute is `SEQUENCE { OID, SET }`;
  contentType, messageDigest, signingTime and the ESS signing-certificate(-v2) attributes
  appear at most once with exactly one value; contentType must equal eContentType and
  messageDigest must be an OCTET STRING (both required when signed attributes are present).
  The signing time is kept as the signer's **claim** (`SigningTime`, text as received).
  Other attributes are ignored (they are covered by the signature all the same).
* **ESS** signing-certificate (RFC 2634 §5.4, SHA-1) and signing-certificate-v2 (RFC 5035,
  hash default SHA-256): the first ESSCertID's hash must equal the hash of the signer
  certificate's raw bytes, and its issuerSerial, if present, must name the signer certificate
  (a single `directoryName` equal to the issuer, the same serial). This is what stops a
  certificate substitution: a bag certificate with the same key, issuer and serial but other
  content (validity, extensions) still verifies the signature and is caught here only.

## What is checked

* **Digest** (`DigestCheck`): with signed attributes, messageDigest = H(content), H the
  SignerInfo's digestAlgorithm; without them the digest is only inside the signature
  (`inSignature`). The content is the ByteRange bytes, except for `adbe.pkcs7.sha1`, where it
  is the encapsulated content, which must itself equal SHA-1 of the ByteRange bytes.
* **Signature** (`SigCheck`) over H(`retagSet` of the signed attributes) — 14.1's proved
  re-tag, `signedInput_spec` says exactly what is hashed — or over H(content) when signed
  attributes are absent. Algorithms through the registries: `rsaEncryption` and
  `sha{1,224,256,384,512}WithRSAEncryption` (PKCS#1 v1.5, 14.3), `id-RSASSA-PSS` with its
  parameters (hash, MGF1 hash, salt length, trailer field 1), `ecdsa-with-SHA*` (14.4) on
  P-256/P-384 keys. The signature algorithm's hash must equal the digestAlgorithm. Anything
  else — an unknown OID, a hash without an implementation, explicit curve parameters, a key
  larger than RSA's bound — is `SigCheck.unsupported` with the reason, **never a pass**
  (`checkSignature_unresolved`, `checkSignature_ok`, `verifyWith_ok`).
* **SubFilters** (`SubFilter`, ISO 32000-2 Table 260): `adbe.pkcs7.detached` (no eContent;
  signed attributes optional; ESS checked where present); `ETSI.CAdES.detached` (no eContent;
  **strict**: signed attributes and an ESS signing-certificate(-v2) attribute are required,
  as CAdES-B requires — refused as `CmsError.profile` otherwise); `adbe.pkcs7.sha1` (eContent
  required: SHA-1 of the ByteRange bytes); `adbe.x509.rsa_sha1` (not CMS: `/Contents` is a
  DER OCTET STRING holding a bare PKCS#1 v1.5 signature over the ByteRange bytes, the signer
  certificate is the first `/Cert` string; separate entry point `verifyX509RsaSha1`, which
  tries SHA-1 then SHA-256/384/512 by strict re-encoding, never by parsing the padding).

## Not checked here (by decision)

BER (indefinite lengths, constructed strings) is refused by the DER layer. The
digestAlgorithms set is not cross-checked. Restrictions in an `id-RSASSA-PSS` *key*'s
parameters are not enforced (such a key is accepted for PSS signatures only). Signing time
is not compared with anything (14.8 shows it as unverified). Counter-signatures and
timestamp tokens in unsigned attributes are ignored. The certificate is not validated
(14.5).

Bounds: the `/Contents` value is at most `Limits.maxDerBytes` with depth `maxDerDepth` (the
DER layer); INTEGERs read as numbers are bounded in length first (`maxIntBytes`, the RSA
modulus bound; salt length two bytes), so no huge number is ever built (`Der.Node.natVal`
is quadratic in the length); OIDs are compared in place and rendered only up to
`maxOidTextBytes`; every list walked is part of the bounded DER tree; the hashes are linear
in the ByteRange size. The entry points come in two forms: `verify` over the ByteRange
bytes, and `verifyDigests` over their digests (`ContentDigests`, task 14.18), so the verdict
can hash the two ranges in place; `verify` is `verifyDigests` with `coveredDigests`
(`verify_eq`). One signature is checked, and `Rsa.checkKey` caps the public exponent
at 64 bits (task 14.17), so a hostile key costs milliseconds. The bag is located but no
signature in it is checked here, so its size costs only its (bounded) bytes; chain building
over it is capped by `Limits.maxCertBag` (`X509.buildChain`, task 14.17).
-/

namespace SafePdf.Core.Sig.Cms

open SafePdf SafePdf.Core
open SafePdf.Core.Der (Node DerError parsePrefixIn parseIn retagSet getB foldB win)
open SafePdf.Core.Crypt (DigestAlg digestByOid sha1Alg sha256Alg sha384Alg sha512Alg)
open SafePdf.Core.Crypt.Rsa (HashAlg HashFn PublicKey)
open SafePdf.Core.Crypt.Ecdsa (CurveId)

/-! ## Byte helpers and object identifiers -/

/-- Bytes from a list. -/
def bs (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- Byte-for-byte equality. -/
def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-- The DER content bytes of a PKCS#1 OID `1.2.840.113549.1.1.k`. -/
def pkcs1Oid (k : UInt8) : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, k]

/-- `id-data`, 1.2.840.113549.1.7.1. -/
def oidData : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x01]
/-- `id-signedData`, 1.2.840.113549.1.7.2. -/
def oidSignedData : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x02]
/-- `id-contentType`, 1.2.840.113549.1.9.3. -/
def oidContentType : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x03]
/-- `id-messageDigest`, 1.2.840.113549.1.9.4. -/
def oidMessageDigest : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x04]
/-- `id-signingTime`, 1.2.840.113549.1.9.5. -/
def oidSigningTime : ByteArray := bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x05]
/-- `id-aa-signingCertificate`, 1.2.840.113549.1.9.16.2.12 (RFC 2634). -/
def oidSigningCert : ByteArray :=
  bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x10, 0x02, 0x0c]
/-- `id-aa-signingCertificateV2`, 1.2.840.113549.1.9.16.2.47 (RFC 5035). -/
def oidSigningCertV2 : ByteArray :=
  bs [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x10, 0x02, 0x2f]
/-- `id-ce-subjectKeyIdentifier`, 2.5.29.14. -/
def oidSki : ByteArray := bs [0x55, 0x1d, 0x0e]
/-- `rsaEncryption`, 1.2.840.113549.1.1.1. -/
def oidRsaEncryption : ByteArray := pkcs1Oid 0x01
/-- `id-RSASSA-PSS`, 1.2.840.113549.1.1.10. -/
def oidRsaPss : ByteArray := pkcs1Oid 0x0a
/-- `id-mgf1`, 1.2.840.113549.1.1.8. -/
def oidMgf1 : ByteArray := pkcs1Oid 0x08

/-- The `sha*WithRSAEncryption` OID of each hash (RFC 8017 Appendix A.2.4). -/
def rsaSigOid : HashAlg → ByteArray
  | .sha1 => pkcs1Oid 0x05
  | .sha224 => pkcs1Oid 0x0e
  | .sha256 => pkcs1Oid 0x0b
  | .sha384 => pkcs1Oid 0x0c
  | .sha512 => pkcs1Oid 0x0d

/-- The hash of a `sha*WithRSAEncryption` OID. -/
def rsaSigOfOid? (oid : ByteArray) : Option HashAlg :=
  [HashAlg.sha1, .sha224, .sha256, .sha384, .sha512].find? fun h => bytesEq (rsaSigOid h) oid

/-- The registered digest algorithm (`Crypt.digestRegistry`) of each hash, if any. -/
def digestOfHash : HashAlg → Option DigestAlg
  | .sha1 => some sha1Alg
  | .sha256 => some sha256Alg
  | .sha384 => some sha384Alg
  | .sha512 => some sha512Alg
  | .sha224 => none

/-- The hash (`Crypt.Rsa.HashAlg`) of a registered digest algorithm, matched by OID. -/
def hashOfDigest (d : DigestAlg) : Option HashAlg :=
  [HashAlg.sha1, .sha256, .sha384, .sha512].find? fun h =>
    (digestOfHash h).any fun d' => bytesEq d'.oid d.oid

/-! ## Results -/

/-- The SubFilters of PDF signatures this module verifies (ISO 32000-2 Table 260). -/
inductive SubFilter where
  /-- `adbe.pkcs7.detached`. -/
  | pkcs7Detached
  /-- `ETSI.CAdES.detached` (PAdES). -/
  | cadesDetached
  /-- `adbe.pkcs7.sha1` (legacy). -/
  | pkcs7Sha1
  /-- `adbe.x509.rsa_sha1` (legacy, not CMS). -/
  | x509RsaSha1
  deriving Repr, DecidableEq, Inhabited

/-- The PDF name of a SubFilter. -/
def SubFilter.name : SubFilter → String
  | .pkcs7Detached => "adbe.pkcs7.detached"
  | .cadesDetached => "ETSI.CAdES.detached"
  | .pkcs7Sha1 => "adbe.pkcs7.sha1"
  | .x509RsaSha1 => "adbe.x509.rsa_sha1"

/-- The SubFilter of a PDF name (`none`: not one this module verifies). -/
def SubFilter.ofName? (s : String) : Option SubFilter :=
  [SubFilter.pkcs7Detached, .cadesDetached, .pkcs7Sha1, .x509RsaSha1].find? (·.name == s)

/-- Why a signature's CMS structure was refused before anything could be checked. -/
inductive CmsError where
  /-- `/Contents` does not start with a DER value (the DER layer's reason and offset). -/
  | der (e : DerError)
  /-- A non-zero byte after the DER value, which ends at this offset. -/
  | trailing (off : Nat)
  /-- Not a ContentInfo holding SignedData. -/
  | notSignedData
  /-- The structure breaks RFC 5652 (or, for `adbe.x509.rsa_sha1`, ISO 32000). -/
  | malformed (what : String)
  /-- More than one SignerInfo (count); one signer per PDF signature is supported. -/
  | multipleSigners (n : Nat)
  /-- No SignerInfo. -/
  | noSigner
  /-- No certificate in the bag (or `/Cert`) matches the signer identifier. -/
  | signerNotFound
  /-- Different certificates in the bag match the signer identifier. -/
  | ambiguousSigner
  /-- The SubFilter's profile is not met (eContent present in a detached signature, CAdES
  without signed attributes or ESS signing-certificate, …). -/
  | profile (what : String)
  deriving Repr, Inhabited

/-- The outcome of the digest check. -/
inductive DigestCheck where
  /-- messageDigest equals the digest of the signed content. -/
  | ok
  /-- The digest of the signed content differs (the bytes were changed after signing). -/
  | mismatch
  /-- No signed attributes: the digest is checked only inside the signature (see
  `CmsResult.signature`). -/
  | inSignature
  /-- The digest algorithm is not supported (reason). -/
  | unsupported (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of the signature check. -/
inductive SigCheck where
  /-- The signature verifies under the signer certificate's key. -/
  | ok
  /-- The signature does not verify (reason). -/
  | invalid (why : String)
  /-- The signature cannot be checked: unknown or unsupported algorithm, key or parameters
  (reason). Never a pass. -/
  | unsupported (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of the ESS signing-certificate check. -/
inductive EssCheck where
  /-- No ESS signing-certificate attribute (allowed except for CAdES). -/
  | absent
  /-- Every ESS attribute present names the signer certificate. -/
  | ok
  /-- An ESS attribute does not name the signer certificate, or is malformed (reason). -/
  | mismatch (why : String)
  /-- An ESS attribute uses an unsupported hash (reason). -/
  | unsupported (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- The signing time attribute as the signer claims it (unverified): the time string as
received (DER-checked shape), and whether it is a GeneralizedTime (else UTCTime). -/
structure SigningTime where
  /-- GeneralizedTime (`YYYYMMDDHHMMSSZ`) rather than UTCTime (`YYMMDDHHMMSSZ`). -/
  generalized : Bool
  /-- The characters of the time string. -/
  text : String
  deriving Repr, DecidableEq, Inhabited

/-- **The result for one signature**: plain data for the verdict (task 14.8). -/
structure CmsResult where
  /-- The SubFilter it was checked as. -/
  subFilter : SubFilter
  /-- The SignedData version (0 for `adbe.x509.rsa_sha1`). -/
  version : Nat
  /-- The digest algorithm's name (`none` when unknown). -/
  digestAlg : Option String
  /-- SHA-1 is involved (collision-broken; report as weak). -/
  digestWeak : Bool
  /-- The digest check. -/
  digest : DigestCheck
  /-- The signature check. -/
  signature : SigCheck
  /-- The ESS signing-certificate check. -/
  ess : EssCheck
  /-- Whether signed attributes were present. -/
  signedAttrs : Bool
  /-- The signer's claimed signing time, if the attribute is present. -/
  signingTime : Option SigningTime
  /-- The signer certificate's raw DER bytes (for X.509, task 14.5). -/
  signerCert : ByteArray
  /-- The raw DER of the SubjectPublicKeyInfo the signature was checked with, as located here;
  the verdict (14.8) can compare it with X.509's parse of `signerCert`. -/
  signerKey : ByteArray
  /-- The certificate bag: raw DER of every certificate (in order; for `adbe.x509.rsa_sha1`,
  the `/Cert` strings). -/
  certs : List ByteArray
  /-- Whether the SignedData carried CRLs (ignored). -/
  crls : Bool

/-- **The cryptographic part passed**: digest ok (or carried in the signature), signature
ok, ESS absent or ok. Trust and coverage are the verdict's (14.8). -/
def CmsResult.valid (r : CmsResult) : Bool :=
  (match r.digest with | .ok | .inSignature => true | _ => false) &&
  (match r.signature with | .ok => true | _ => false) &&
  (match r.ess with | .absent | .ok => true | _ => false)

/-! ## `/Contents`: one DER value, then zero padding -/

/-- Whether every byte from `q` to the end is zero. -/
def zeroTail (b : ByteArray) (q : Nat) : Bool := foldB (fun a x => a && x == 0) true b q b.size

/-- **Decodes `/Contents`**: one DER value from offset 0, followed only by zero bytes. -/
def parseContents (lim : Limits) (b : ByteArray) : Except CmsError Node :=
  match parsePrefixIn lim b 0 b.size with
  | .error e => .error (.der e)
  | .ok (n, q) => if zeroTail b q then .ok n else .error (.trailing q)

/-! ## Structure helpers -/

/-- The longest OID whose arcs are rendered in a diagnostic, in content bytes (task 14.17;
as `X509.maxOidBytes`, the bound OpenSSL applies when translating OIDs since its fix for
CVE-2023-2650): building the arcs costs time quadratic in the length of an arc. -/
def maxOidTextBytes : Nat := 586

/-- The characters of an OID's arcs, dotted (diagnostics); an OID longer than
`maxOidTextBytes` is described by its length only. -/
def arcsText (b : ByteArray) (n : Node) : String :=
  if n.len ≤ maxOidTextBytes then ".".intercalate ((n.oidArcs b).map toString)
  else s!"(an OID of {n.len} bytes)"

/-- Whether a node is an OBJECT IDENTIFIER with the given content. -/
def oidIs (b : ByteArray) (n : Node) (oid : ByteArray) : Bool := n.id == 0x06 && n.contentEq b oid

/-- An AlgorithmIdentifier: its OID node and parameters, if any. -/
def algId (n : Node) : Option (Node × Option Node) :=
  if n.id != 0x30 then none
  else match n.kids with
    | [o] => if o.id == 0x06 then some (o, none) else none
    | [o, p] => if o.id == 0x06 then some (o, some p) else none
    | _ => none

/-- Absent or NULL parameters. -/
def noParams : Option Node → Bool
  | none => true
  | some p => p.id == 0x05

/-- An INTEGER that is non-negative with at most `maxLen` content bytes, as a number (the
length is checked before the number is built). -/
def posInt (b : ByteArray) (n : Node) (maxLen : Nat) : Option Nat :=
  if n.id == 0x02 && 0 < n.len && n.len ≤ maxLen && getB b n.cstart < 0x80 then
    some (n.natVal b)
  else none

/-- The longest INTEGER read as an RSA modulus or exponent, in content bytes. -/
def maxIntBytes : Nat := Crypt.Rsa.maxModulusBits / 8 + 1

/-- The first child with the identifier `t` at the head of a list, and the rest. -/
def takeTag (t : UInt8) : List Node → Option Node × List Node
  | n :: r => if n.id == t then (some n, r) else (none, n :: r)
  | [] => (none, [])

/-- The digest algorithm of an AlgorithmIdentifier: `none` if malformed, else the registry
lookup (`.error` with the reason when unknown). -/
def digestAlgOf (b : ByteArray) (n : Node) : Option (Except String DigestAlg) :=
  match algId n with
  | none => none
  | some (o, p) =>
    if !noParams p then none
    else some <| match digestByOid (o.content b) with
      | some d => .ok d
      | none => .error s!"unsupported digest algorithm {arcsText b o}"

/-! ## Signature algorithms and public keys -/

/-- A resolved signature algorithm. -/
inductive SigAlg where
  /-- RSASSA-PKCS1-v1_5 with the hash. -/
  | rsaPkcs1 (h : HashAlg)
  /-- RSASSA-PSS: message hash, MGF1 hash, salt length (trailer field 1). -/
  | rsaPss (h mgf : HashAlg) (salt : Nat)
  /-- ECDSA with the hash. -/
  | ecdsa (h : HashAlg)
  deriving Repr, DecidableEq, Inhabited

/-- The hash named by a hash AlgorithmIdentifier (absent or NULL parameters). -/
def hashAlgOf (b : ByteArray) (n : Node) : Except String HashAlg :=
  match digestAlgOf b n with
  | none => .error "malformed hash AlgorithmIdentifier"
  | some (.error w) => .error w
  | some (.ok d) => match hashOfDigest d with
    | some h => .ok h
    | none => .error s!"unsupported hash {d.name}"

/-- One field of RSASSA-PSS-params (RFC 4055 §3.1): `[0]` hash, `[1]` MGF1 with its hash,
`[2]` salt length (at most two bytes), `[3]` trailer field (must be 1), in increasing tag
order; the state is (hash, MGF1 hash, salt length, next allowed tag). -/
def pssField (b : ByteArray) (st : HashAlg × HashAlg × Nat × Nat) (k : Node) :
    Except String (HashAlg × HashAlg × Nat × Nat) := do
  let (h, m, s, next) := st
  let i := k.id.toNat
  if i < 0xA0 + next || 0xA3 < i then throw "RSASSA-PSS-params: unexpected field"
  let [c] := k.kids | throw "RSASSA-PSS-params: malformed field"
  match i - 0xA0 with
  | 0 => return (← hashAlgOf b c, m, s, 1)
  | 1 =>
    let some (o, some p) := algId c | throw "RSASSA-PSS-params: malformed maskGenAlgorithm"
    if !oidIs b o oidMgf1 then throw s!"unsupported mask generation function {arcsText b o}"
    return (h, ← hashAlgOf b p, s, 2)
  | 2 =>
    let some v := posInt b c 2 | throw "RSASSA-PSS-params: bad saltLength"
    return (h, m, v, 3)
  | _ =>
    if posInt b c 1 != some 1 then throw "RSASSA-PSS-params: trailerField is not 1"
    return (h, m, s, 4)

/-- RSASSA-PSS-params (RFC 4055 §3.1), defaults SHA-1, MGF1-SHA-1, salt 20; the parameters
must be present (an empty SEQUENCE means all defaults). -/
def pssParams (b : ByteArray) : Option Node → Except String (HashAlg × HashAlg × Nat)
  | none => .error "RSASSA-PSS without parameters"
  | some p =>
    if p.id != 0x30 then .error "RSASSA-PSS-params is not a SEQUENCE"
    else match p.kids.foldlM (pssField b) (.sha1, .sha1, 20, 0) with
      | .ok (h, m, s, _) => .ok (h, m, s)
      | .error w => .error w

/-- **Resolves a SignerInfo's signatureAlgorithm** through the registries, given the hash of
its digestAlgorithm (`dh`), which the algorithm's own hash must equal. `.error` (the reason)
for anything not registered or inconsistent. -/
def resolveSigAlg (b : ByteArray) (n : Node) (dh : HashAlg) : Except String SigAlg := do
  let some (o, p) := algId n | throw "malformed signatureAlgorithm"
  let oid := o.content b
  if bytesEq oid oidRsaEncryption then
    if noParams p then return .rsaPkcs1 dh else throw "rsaEncryption with parameters"
  else if let some h := rsaSigOfOid? oid then
    if !noParams p then throw "sha*WithRSAEncryption with parameters"
    if h != dh then throw "signature hash differs from the digestAlgorithm"
    return .rsaPkcs1 h
  else if bytesEq oid oidRsaPss then
    let (h, m, s) ← pssParams b p
    if h != dh then throw "RSASSA-PSS hash differs from the digestAlgorithm"
    return .rsaPss h m s
  else if let some h := Crypt.Ecdsa.sigAlgOfOid? oid then
    if p.isSome then throw "ecdsa-with-SHA* with parameters"
    if h != dh then throw "signature hash differs from the digestAlgorithm"
    return .ecdsa h
  else throw s!"unknown signature algorithm {arcsText b o}"

/-- A signer's public key: RSA (`pssOnly` for an `id-RSASSA-PSS` key) or an EC point on a
supported curve (SEC 1 bytes, decoded at verification). -/
inductive PubKey where
  /-- An RSA key. -/
  | rsa (k : PublicKey) (pssOnly : Bool)
  /-- An EC key on a supported curve. -/
  | ec (c : CurveId) (point : ByteArray)

/-- **The public key of a SubjectPublicKeyInfo** (RFC 5280 §4.1.2.7; RFC 3279 §2.3.1 for RSA,
RFC 5480 for EC with a named curve). `.error` (the reason) for anything else. -/
def parseSpki (lim : Limits) (b : ByteArray) (spki : Node) : Except String PubKey := do
  let [alg, bits] := spki.kids | throw "malformed SubjectPublicKeyInfo"
  if spki.id != 0x30 || bits.id != 0x03 || bits.bitUnused b != 0 then
    throw "malformed SubjectPublicKeyInfo"
  let some (o, p) := algId alg | throw "malformed public key algorithm"
  let oid := o.content b
  if bytesEq oid oidRsaEncryption || bytesEq oid oidRsaPss then
    if bytesEq oid oidRsaEncryption && !noParams p then throw "rsaEncryption key with parameters"
    let kb := bits.bitBytes b
    let .ok k := Der.parse lim kb | throw "RSA public key is not DER"
    let [nn, ee] := k.kids | throw "malformed RSAPublicKey"
    if k.id != 0x30 then throw "malformed RSAPublicKey"
    let some n := posInt kb nn maxIntBytes | throw "RSA modulus missing, negative or too large"
    let some e := posInt kb ee maxIntBytes | throw "RSA exponent missing, negative or too large"
    return .rsa ⟨n, e⟩ (bytesEq oid oidRsaPss)
  else if bytesEq oid Crypt.Ecdsa.oidEcPublicKey then
    let some c := p | throw "EC key without curve parameters"
    if c.id != 0x06 then throw "EC key with explicit curve parameters"
    let some cid := CurveId.ofOid? (c.content b) | throw s!"unsupported curve {arcsText b c}"
    return .ec cid (bits.bitBytes b)
  else throw s!"unsupported public key algorithm {arcsText b o}"

/-- An RSA failure as a signature outcome. -/
def ofRsa : Except Crypt.Rsa.Failure Unit → SigCheck
  | .ok () => .ok
  | .error .invalid => .invalid "RSA signature does not match"
  | .error .keyTooLarge => .unsupported "RSA key larger than 16384 bits"
  | .error .exponentTooLarge => .unsupported "RSA public exponent longer than 64 bits"
  | .error .unsupportedHash => .unsupported "hash function not implemented"
  | .error .badKey => .invalid "not a valid RSA public key"
  | .error .badSignatureLength => .invalid "RSA signature length differs from the modulus length"
  | .error .signatureOutOfRange => .invalid "RSA signature not below the modulus"
  | .error .badDigestLength => .invalid "digest length differs from the hash length"
  | .error .modulusTooShort => .invalid "RSA modulus too short for the encoding"

/-- An ECDSA failure as a signature outcome. -/
def ofEcdsa : Except Crypt.Ecdsa.Failure Unit → SigCheck
  | .ok () => .ok
  | .error .invalid => .invalid "ECDSA signature does not match"
  | .error .badPoint => .invalid "EC public key is not a valid point encoding"
  | .error .notOnCurve => .invalid "EC public key is not on the curve"
  | .error .pointAtInfinity => .invalid "EC public key is the point at infinity"
  | .error .badSignatureEncoding => .invalid "ECDSA-Sig-Value is not strict DER"
  | .error .signatureOutOfRange => .invalid "ECDSA r or s out of range"
  | .error .unsupportedHash => .unsupported "hash function not implemented"

/-- **Verifies a signature** given the digest of the signed message, by algorithm and key. -/
def verifyWith (key : PubKey) (alg : SigAlg) (digest sig : ByteArray) : SigCheck :=
  match alg, key with
  | .rsaPkcs1 h, .rsa k false => ofRsa (Crypt.Rsa.verifyPkcs1v15Digest k h digest sig)
  | .rsaPss h m s, .rsa k _ =>
    match h.fn?, m.fn? with
    | some hf, some mf => ofRsa (Crypt.Rsa.verifyPssWith k hf mf s digest sig)
    | _, _ => .unsupported "RSASSA-PSS hash not implemented"
  | .ecdsa _, .ec cid pt =>
    match Crypt.Ecdsa.decodePoint cid.curve pt with
    | .error f => ofEcdsa (.error f)
    | .ok q =>
      match Crypt.Ecdsa.decodeDer sig with
      | none => .invalid "ECDSA-Sig-Value is not strict DER"
      | some (r, s) => ofEcdsa (Crypt.Ecdsa.verifyDigest cid q digest r s)
  | _, _ => .invalid "signature algorithm does not match the signer's key type"

/-- **The signature outcome**: unsupported when the algorithm or the key is not resolved,
else `verifyWith`. -/
def checkSignature (key : Except String PubKey) (alg : Except String SigAlg)
    (digest sig : ByteArray) : SigCheck :=
  match alg with
  | .error why => .unsupported why
  | .ok a =>
    match key with
    | .error why => .unsupported why
    | .ok k => verifyWith k a digest sig

/-! ## Certificates (just enough) -/

/-- A certificate located in some bytes: the whole node and the TBSCertificate fields this
module reads (issuer, serial number, SubjectPublicKeyInfo, subjectKeyIdentifier). -/
structure CertRef where
  /-- The bytes the nodes point into. -/
  src : ByteArray
  /-- The Certificate. -/
  node : Node
  /-- The issuer Name. -/
  issuer : Node
  /-- The serial number INTEGER. -/
  serial : Node
  /-- The SubjectPublicKeyInfo. -/
  spki : Node
  /-- The subjectKeyIdentifier's OCTET STRING, if the extension is present. -/
  ski : Option Node

/-- The certificate's raw DER bytes. -/
def CertRef.raw (c : CertRef) : ByteArray := c.node.raw c.src

/-- The keyIdentifier of a subjectKeyIdentifier extension among the `[3]` extensions. -/
def skiOf (lim : Limits) (src : ByteArray) (rest : List Node) : Option Node := do
  let x ← rest.find? (·.id == 0xA3)
  let [exts] := x.kids | none
  let e ← exts.kids.find? fun e => match e.kids with
    | o :: _ => oidIs src o oidSki
    | [] => false
  let v ← e.kids.getLast?
  if v.id != 0x04 then none
  match parseIn lim src v.cstart v.stop with
  | .ok k => if k.id == 0x04 then some k else none
  | .error _ => none

/-- **Locates a certificate's fields** (RFC 5280 §4.1): `SEQUENCE { tbs, sigAlg, sig }`, the
TBSCertificate `{ [0] version OPTIONAL, serial, signature, issuer, validity, subject, spki,
… [3] extensions }`. `none` when the shape does not fit. -/
def certRef (lim : Limits) (src : ByteArray) (n : Node) : Option CertRef :=
  if n.id != 0x30 then none
  else match n.kids with
    | [tbs, _, _] =>
      if tbs.id != 0x30 then none
      else
        let ks := match tbs.kids with
          | v :: r => if v.id == 0xA0 then r else v :: r
          | [] => []
        match ks with
        | serial :: _ :: issuer :: _ :: _ :: spki :: rest =>
          if serial.id == 0x02 && issuer.id == 0x30 && spki.id == 0x30 then
            some ⟨src, n, issuer, serial, spki, skiOf lim src rest⟩
          else none
        | _ => none
    | _ => none

/-- A SignerInfo's signer identifier (RFC 5652 §5.3). -/
inductive Sid where
  /-- `issuerAndSerialNumber`: the issuer Name and the serial INTEGER. -/
  | issuerSerial (issuer serial : Node)
  /-- `subjectKeyIdentifier`: the `[0]` primitive node. -/
  | ski (id : Node)

/-- Whether a certificate matches the signer identifier read from `b`. -/
def sidMatches (b : ByteArray) (sid : Sid) (c : CertRef) : Bool :=
  match sid with
  | .issuerSerial i s =>
    bytesEq (i.raw b) (c.issuer.raw c.src) && bytesEq (s.content b) (c.serial.content c.src)
  | .ski k =>
    match c.ski with
    | some n => bytesEq (k.content b) (n.content c.src)
    | none => false

/-- **The signer certificate**: the bag certificates matching the identifier must exist and
be byte-identical. -/
def pickSigner (b : ByteArray) (sid : Sid) (cs : List CertRef) : Except CmsError CertRef :=
  match cs.filter (sidMatches b sid) with
  | [] => .error .signerNotFound
  | c :: rest => if rest.all fun d => bytesEq d.raw c.raw then .ok c else .error .ambiguousSigner

/-! ## ESS signing-certificate -/

/-- Whether an IssuerSerial (`SEQUENCE { GeneralNames, serial }`) names the certificate: one
`directoryName` equal to its issuer, and its serial number. -/
def issuerSerialOk (b : ByteArray) (is : Node) (c : CertRef) : Bool :=
  match is.kids with
  | [gns, ser] =>
    is.id == 0x30 && gns.id == 0x30 && ser.id == 0x02 &&
      bytesEq (ser.content b) (c.serial.content c.src) &&
      (match gns.kids with
        | [dn] => dn.id == 0xA4 && (match dn.kids with
          | [nm] => bytesEq (nm.raw b) (c.issuer.raw c.src)
          | _ => false)
        | _ => false)
  | _ => false

/-- **Checks one ESS attribute value** (`SigningCertificate`, or `SigningCertificateV2` when
`v2`) against the signer certificate: the first ESSCertID's hash and issuerSerial. -/
def essOne (b : ByteArray) (v2 : Bool) (val : Node) (signer : CertRef) : EssCheck :=
  match val.kids with
  | certs :: _ =>
    match certs.kids with
    | first :: _ =>
      if val.id != 0x30 || certs.id != 0x30 || first.id != 0x30 then
        .mismatch "malformed SigningCertificate"
      else
        let (alg, rest) : Except String DigestAlg × List Node :=
          if v2 then
            match first.kids with
            | a :: r =>
              if a.id == 0x30 then
                (match digestAlgOf b a with
                  | some r => r
                  | none => .error "malformed ESSCertIDv2 hashAlgorithm", r)
              else (.ok sha256Alg, a :: r)
            | [] => (.ok sha256Alg, [])
          else (.ok sha1Alg, first.kids)
        match alg with
        | .error w => .unsupported w
        | .ok d =>
          match rest with
          | h :: tail =>
            if h.id != 0x04 then .mismatch "malformed ESSCertID"
            else if !bytesEq (h.content b) (d.hash signer.raw) then
              .mismatch "certificate hash does not match the signer certificate"
            else match tail with
              | [] => .ok
              | [is] =>
                if issuerSerialOk b is signer then .ok
                else .mismatch "issuerSerial does not name the signer certificate"
              | _ => .mismatch "malformed ESSCertID"
          | [] => .mismatch "malformed ESSCertID"
    | [] => .mismatch "SigningCertificate lists no certificate"
  | [] => .mismatch "malformed SigningCertificate"

/-- Two ESS outcomes together: a mismatch wins, then unsupported, then ok. -/
def essBoth : EssCheck → EssCheck → EssCheck
  | .absent, e => e
  | e, .absent => e
  | .mismatch w, _ => .mismatch w
  | _, .mismatch w => .mismatch w
  | .unsupported w, _ => .unsupported w
  | _, .unsupported w => .unsupported w
  | .ok, .ok => .ok

/-! ## Signed attributes -/

/-- The signed attributes this module interprets (the single value of each). -/
structure Attrs where
  /-- contentType. -/
  contentType : Option Node := none
  /-- messageDigest. -/
  messageDigest : Option Node := none
  /-- signingTime. -/
  signingTime : Option Node := none
  /-- ESS signing-certificate. -/
  ess1 : Option Node := none
  /-- ESS signing-certificate-v2. -/
  ess2 : Option Node := none

/-- Records one attribute value, refusing a second occurrence. -/
def once (prev : Option Node) (v : Node) (what : String) : Except String (Option Node) :=
  if prev.isSome then .error s!"duplicate {what} attribute" else .ok (some v)

/-- Reads one Attribute (`SEQUENCE { OID, SET OF value }`, at least one value; exactly one
for the interpreted types). -/
def addAttr (b : ByteArray) (acc : Attrs) (a : Node) : Except String Attrs := do
  let [t, vs] := a.kids | throw "malformed Attribute"
  if a.id != 0x30 || t.id != 0x06 || vs.id != 0x31 || vs.kids.isEmpty then
    throw "malformed Attribute"
  let one : Except String Node := match vs.kids with
    | [v] => .ok v
    | _ => .error s!"attribute {arcsText b t} must have exactly one value"
  if oidIs b t oidContentType then
    return { acc with contentType := ← once acc.contentType (← one) "contentType" }
  else if oidIs b t oidMessageDigest then
    return { acc with messageDigest := ← once acc.messageDigest (← one) "messageDigest" }
  else if oidIs b t oidSigningTime then
    return { acc with signingTime := ← once acc.signingTime (← one) "signingTime" }
  else if oidIs b t oidSigningCert then
    return { acc with ess1 := ← once acc.ess1 (← one) "signingCertificate" }
  else if oidIs b t oidSigningCertV2 then
    return { acc with ess2 := ← once acc.ess2 (← one) "signingCertificateV2" }
  else return acc

/-- The signing time claim of a signingTime value (UTCTime or GeneralizedTime). -/
def signingTimeOf (b : ByteArray) (v : Node) : Option SigningTime :=
  if v.id == 0x17 || v.id == 0x18 then
    some ⟨v.id == 0x18, String.ofList ((v.content b).data.toList.map fun c => Char.ofNat c.toNat)⟩
  else none

/-! ## The path to the signed attributes

These three functions are the ones `verifyCms` uses to reach the SignerInfos and the signed
attributes; `signedInput_spec` is stated over them. -/

/-- The SignedData of a ContentInfo `{ id-signedData, [0] EXPLICIT SignedData }`. -/
def signedDataOf (b : ByteArray) (root : Node) : Option Node :=
  match root.kids with
  | [ct, w] =>
    if root.id == 0x30 && oidIs b ct oidSignedData && w.id == 0xA0 then
      match w.kids with
      | [sd] => if sd.id == 0x30 then some sd else none
      | _ => none
    else none
  | _ => none

/-- The SignerInfos: the children of the SignedData's last child, a SET. -/
def signerInfosOf (sd : Node) : List Node :=
  match sd.kids.getLast? with
  | some s => if s.id == 0x31 then s.kids else []
  | none => []

/-- The signed attributes of a SignerInfo: its fourth child, when it is `[0]` constructed
(`version, sid, digestAlgorithm, [0] signedAttrs, …`). -/
def signedAttrsOf (si : Node) : Option Node :=
  match si.kids with
  | _ :: _ :: _ :: a :: _ => if a.id == 0xA0 then some a else none
  | _ => none

/-! ## Verification -/

/-- `Except String` into `CmsError.malformed`. -/
def malformed {α : Type} : Except String α → Except CmsError α
  | .ok a => .ok a
  | .error w => .error (.malformed w)

/-- **The digests of the signed content** (task 14.18): `dig h` is the digest under hash `h`
of the ByteRange bytes. The verifiers below take this function instead of the bytes, so a
caller can hash the two ranges in place (`Verify.rangeDigests`); `coveredDigests` computes it
from a copy. Each verification asks for at most the digests it needs (one for CMS, two for
`adbe.pkcs7.sha1`, up to four for `adbe.x509.rsa_sha1`). -/
abbrev ContentDigests := HashAlg → ByteArray

/-- The digests of the bytes `covered` (the registry's functions; SHA-224, which has no
registry entry, never asked for, is empty). -/
def coveredDigests (covered : ByteArray) : ContentDigests := fun h =>
  match digestOfHash h with
  | some d => d.hash covered
  | none => ByteArray.empty

/-- **Verifies a CMS signature from the content's digests** (`adbe.pkcs7.detached`,
`ETSI.CAdES.detached`, `adbe.pkcs7.sha1`): `contents` is the decoded `/Contents` string, `dig`
the digests of the ByteRange bytes (`ContentDigests`). Structural refusals are `CmsError`s;
otherwise the result records the digest, signature and ESS outcomes with the signer
certificate and the bag. -/
def verifyCmsDigests (lim : Limits) (sf : SubFilter) (contents : ByteArray)
    (dig : ContentDigests) : Except CmsError CmsResult := do
  let b := contents
  if sf == .x509RsaSha1 then
    throw (.profile "adbe.x509.rsa_sha1 is not CMS (use verifyX509RsaSha1)")
  let root ← parseContents lim b
  let some sd := signedDataOf b root | throw .notSignedData
  -- SignedData
  let ver :: dalgs :: encap :: rest := sd.kids | throw (.malformed "SignedData: too few fields")
  let some version := posInt b ver 1 | throw (.malformed "SignedData: bad version")
  if !(version == 1 || version == 3 || version == 4 || version == 5) then
    throw (.malformed "SignedData: bad version")
  if dalgs.id != 0x31 then throw (.malformed "SignedData: digestAlgorithms is not a SET")
  let (eType, eContent) ← match encap.kids with
    | [t] => pure (t, none)
    | [t, w] =>
      match w.kids with
      | [o] =>
        if w.id == 0xA0 && o.id == 0x04 then pure (t, some o)
        else throw (.malformed "EncapsulatedContentInfo: bad eContent")
      | _ => throw (.malformed "EncapsulatedContentInfo: bad eContent")
    | _ => throw (.malformed "EncapsulatedContentInfo: malformed")
  if encap.id != 0x30 || eType.id != 0x06 then throw (.malformed "EncapsulatedContentInfo")
  if !oidIs b eType oidData then throw (.profile "eContentType is not id-data")
  let (certsN, rest) := takeTag 0xA0 rest
  let (crlsN, rest) := takeTag 0xA1 rest
  let [sis] := rest | throw (.malformed "SignedData: unexpected fields")
  if sis.id != 0x31 then throw (.malformed "SignedData: signerInfos is not a SET")
  let si ← match signerInfosOf sd with
    | [si] => pure si
    | [] => throw .noSigner
    | l => throw (.multipleSigners l.length)
  let bagAll : List Node := match certsN with | some c => c.kids | none => []
  let bag := bagAll.filter fun (c : Node) => c.id == 0x30
  let refs := bag.filterMap (certRef lim b)
  -- SignerInfo
  let sver :: sidN :: dalg :: srest := si.kids | throw (.malformed "SignerInfo: too few fields")
  let attrsN := signedAttrsOf si
  let srest := if attrsN.isSome then srest.drop 1 else srest
  let salg :: sigN :: srest := srest | throw (.malformed "SignerInfo: too few fields")
  if si.id != 0x30 || sigN.id != 0x04 then throw (.malformed "SignerInfo: malformed")
  match srest with
  | [] => pure ()
  | [u] => if u.id != 0xA1 then throw (.malformed "SignerInfo: unexpected field")
  | _ => throw (.malformed "SignerInfo: unexpected fields")
  let sid ← if sidN.id == 0x80 then pure (Sid.ski sidN)
    else match sidN.kids with
      | [i, s] =>
        if sidN.id == 0x30 && i.id == 0x30 && s.id == 0x02 then pure (Sid.issuerSerial i s)
        else throw (.malformed "SignerInfo: bad sid")
      | _ => throw (.malformed "SignerInfo: bad sid")
  -- RFC 5652 §5.3: version 1 with issuerAndSerialNumber, 3 with subjectKeyIdentifier.
  if posInt b sver 1 != some (if sidN.id == 0x80 then 3 else 1) then
    throw (.malformed "SignerInfo: version does not match the sid form")
  let signer ← pickSigner b sid refs
  let some dres := digestAlgOf b dalg | throw (.malformed "SignerInfo: bad digestAlgorithm")
  -- Signed attributes
  let attrs ← match attrsN with
    | none => pure {}
    | some a => malformed (a.kids.foldlM (addAttr b) {})
  if let some a := attrsN then
    let some ct := attrs.contentType | throw (.malformed "signed attributes without contentType")
    if !(ct.id == 0x06 && bytesEq (ct.content b) (eType.content b)) then
      throw (.malformed "contentType attribute differs from eContentType")
    let some md := attrs.messageDigest
      | throw (.malformed "signed attributes without messageDigest")
    if md.id != 0x04 then throw (.malformed "messageDigest is not an OCTET STRING")
    if a.kids.isEmpty then throw (.malformed "empty signed attributes")
  let signingTime ← match attrs.signingTime with
    | none => pure none
    | some v => match signingTimeOf b v with
      | some t => pure (some t)
      | none => throw (.malformed "signingTime is not a time")
  -- SubFilter profile
  match sf, eContent with
  | .pkcs7Sha1, none => throw (.profile "adbe.pkcs7.sha1 without encapsulated content")
  | .pkcs7Sha1, some _ => pure ()
  | _, some _ => throw (.profile "detached signature with encapsulated content")
  | _, none => pure ()
  if sf == .cadesDetached then
    if attrsN.isNone then throw (.profile "ETSI.CAdES.detached without signed attributes")
    if attrs.ess1.isNone && attrs.ess2.isNone then
      throw (.profile "ETSI.CAdES.detached without ESS signing-certificate(-v2)")
  let ess := essBoth (match attrs.ess1 with | some v => essOne b false v signer | none => .absent)
    (match attrs.ess2 with | some v => essOne b true v signer | none => .absent)
  -- The content and its digests: the ByteRange bytes (digests `dig`), except for
  -- `adbe.pkcs7.sha1`, whose content is the encapsulated one, which must be the SHA-1 of the
  -- ByteRange bytes.
  let encap : Option ByteArray := match eContent with
    | some e => if sf == .pkcs7Sha1 then some (e.content b) else none
    | none => none
  let contentOk := sf != .pkcs7Sha1 || (match encap with
    | some c => bytesEq c (dig .sha1)
    | none => false)
  let base : CmsResult := {
    subFilter := sf, version, digestAlg := none, digestWeak := sf == .pkcs7Sha1,
    digest := .unsupported "", signature := .unsupported "", ess,
    signedAttrs := attrsN.isSome, signingTime, signerCert := signer.raw,
    signerKey := signer.spki.raw signer.src,
    certs := bag.map fun (c : Node) => c.raw b, crls := crlsN.isSome }
  match dres with
  | .error w => return { base with digest := .unsupported w, signature := .unsupported w }
  | .ok d =>
    let some dh := hashOfDigest d
      | let w := s!"unsupported digest algorithm {d.name}"
        return { base with digest := .unsupported w, signature := .unsupported w }
    let contentDigest := match encap with
      | some c => d.hash c
      | none => dig dh
    let (digest, msgDigest) ← match attrsN, attrs.messageDigest with
      | some a, some md =>
        let some input := retagSet b a | throw (.malformed "signed attributes not constructed")
        pure (if contentOk && bytesEq (md.content b) contentDigest then DigestCheck.ok
          else .mismatch, d.hash input)
      | _, _ => pure (if contentOk then DigestCheck.inSignature else .mismatch, contentDigest)
    let signature := checkSignature (parseSpki lim signer.src signer.spki)
      (resolveSigAlg b salg dh) msgDigest (sigN.content b)
    return { base with digestAlg := some d.name,
                       digestWeak := base.digestWeak || d.strength == .legacyWeak,
                       digest, signature }

/-- `adbe.x509.rsa_sha1`: tries the registered digests in order (SHA-1 first) by strict
PKCS#1 v1.5 re-encoding; the first that matches wins; a key or length failure ends the
search with that failure. `dig` gives the digests of the signed bytes. -/
def x509Try (k : PublicKey) (dig : ContentDigests) (sig : ByteArray) :
    List DigestAlg → Option DigestAlg × SigCheck
  | [] => (none, .invalid "the PKCS#1 signature matches no supported digest of the signed bytes")
  | d :: ds =>
    match hashOfDigest d with
    | none => x509Try k dig sig ds
    | some h =>
      match Crypt.Rsa.verifyPkcs1v15Digest k h (dig h) sig with
      | .ok () => (some d, .ok)
      | .error .invalid => x509Try k dig sig ds
      | .error f => (some d, ofRsa (.error f))

/-- **Verifies an `adbe.x509.rsa_sha1` signature from the content's digests** (ISO 32000-1
§12.8.3.2): `contents` is the decoded `/Contents` (a DER OCTET STRING holding the PKCS#1 v1.5
signature, zero padding allowed), `certs` the `/Cert` strings (the first is the signer's),
`dig` the digests of the ByteRange bytes. -/
def verifyX509RsaSha1Digests (lim : Limits) (contents : ByteArray) (certs : List ByteArray)
    (dig : ContentDigests) : Except CmsError CmsResult := do
  let root ← parseContents lim contents
  if root.id != 0x04 then throw (.malformed "adbe.x509.rsa_sha1: /Contents is not an OCTET STRING")
  let sig := root.content contents
  let cb :: _ := certs | throw .signerNotFound
  let .ok cn := Der.parse lim cb | throw (.malformed "/Cert is not a DER value")
  let some c := certRef lim cb cn | throw (.malformed "/Cert is not a certificate")
  let (d, signature) : Option DigestAlg × SigCheck := match parseSpki lim cb c.spki with
    | .error w => (none, .unsupported w)
    | .ok (.rsa k false) => x509Try k dig sig Crypt.digestRegistry
    | .ok _ => (none, .unsupported "adbe.x509.rsa_sha1 with a key that is not rsaEncryption")
  return {
    subFilter := .x509RsaSha1, version := 0, digestAlg := d.map DigestAlg.name,
    digestWeak := d.all fun x => x.strength == .legacyWeak, digest := .inSignature, signature,
    ess := .absent, signedAttrs := false, signingTime := none, signerCert := c.raw,
    signerKey := c.spki.raw cb, certs,
    crls := false }

/-- **Verifies a CMS signature** (`adbe.pkcs7.detached`, `ETSI.CAdES.detached`,
`adbe.pkcs7.sha1`): `contents` is the decoded `/Contents` string, `covered` the ByteRange
bytes (`verifyCmsDigests` with their digests). -/
def verifyCms (lim : Limits) (sf : SubFilter) (contents covered : ByteArray) :
    Except CmsError CmsResult :=
  verifyCmsDigests lim sf contents (coveredDigests covered)

/-- **Verifies an `adbe.x509.rsa_sha1` signature** (ISO 32000-1 §12.8.3.2): `covered` is the
ByteRange bytes (`verifyX509RsaSha1Digests` with their digests). -/
def verifyX509RsaSha1 (lim : Limits) (contents : ByteArray) (certs : List ByteArray)
    (covered : ByteArray) : Except CmsError CmsResult :=
  verifyX509RsaSha1Digests lim contents certs (coveredDigests covered)

/-- **Verifies one PDF signature from the content's digests** (task 14.18) by SubFilter:
`verifyX509RsaSha1Digests` for `adbe.x509.rsa_sha1` (with the `/Cert` strings),
`verifyCmsDigests` for the others (`certs` unused). `dig` gives the digests of the ByteRange
bytes; a caller can compute them without copying the bytes (`Verify.rangeDigests`). -/
def verifyDigests (lim : Limits) (sf : SubFilter) (contents : ByteArray)
    (certs : List ByteArray) (dig : ContentDigests) : Except CmsError CmsResult :=
  match sf with
  | .x509RsaSha1 => verifyX509RsaSha1Digests lim contents certs dig
  | _ => verifyCmsDigests lim sf contents dig

/-- **Verifies one PDF signature** by SubFilter: `verifyX509RsaSha1` for `adbe.x509.rsa_sha1`
(with the `/Cert` strings), `verifyCms` for the others (`certs` unused); `covered` is the
ByteRange bytes. This is `verifyDigests` with their digests (`verify_eq`). -/
def verify (lim : Limits) (sf : SubFilter) (contents : ByteArray) (certs : List ByteArray)
    (covered : ByteArray) : Except CmsError CmsResult :=
  verifyDigests lim sf contents certs (coveredDigests covered)

/-- `verify` is `verifyDigests` over the digests of the covered bytes. -/
theorem verify_eq (lim : Limits) (sf : SubFilter) (contents : ByteArray)
    (certs : List ByteArray) (covered : ByteArray) :
    verify lim sf contents certs covered =
      verifyDigests lim sf contents certs (coveredDigests covered) := rfl

/-- `verify` by SubFilter, as before task 14.18: `verifyX509RsaSha1` for
`adbe.x509.rsa_sha1`, `verifyCms` for the others. -/
theorem verify_bySubFilter (lim : Limits) (sf : SubFilter) (contents : ByteArray)
    (certs : List ByteArray) (covered : ByteArray) :
    verify lim sf contents certs covered = match sf with
      | .x509RsaSha1 => verifyX509RsaSha1 lim contents certs covered
      | _ => verifyCms lim sf contents covered := by
  cases sf <;> rfl

/-! ## Theorems -/

/-- `zeroTail` is "every byte of the window after `q` is zero". -/
theorem zeroTail_iff (b : ByteArray) (q : Nat) :
    zeroTail b q = true ↔ ∀ x ∈ win b q b.size, x = 0 := by
  rw [zeroTail, Der.foldB_win _ _ _ _ _ (Nat.le_refl _), Der.all_foldl]
  simp [List.all_eq_true]

/-- **`/Contents` acceptance**: `parseContents` returns a node iff one DER value parses from
offset 0 (`Der.parsePrefixIn`, equivalent to the spec decoder by `Der.parsePrefixIn_spec`) and
every byte after it is zero. -/
theorem parseContents_ok_iff (lim : Limits) (b : ByteArray) (n : Node) :
    parseContents lim b = .ok n ↔
      ∃ q, parsePrefixIn lim b 0 b.size = .ok (n, q) ∧ ∀ x ∈ win b q b.size, x = 0 := by
  unfold parseContents
  constructor
  · intro h
    split at h
    · cases h
    · rename_i n' q hp
      by_cases hz : zeroTail b q = true
      · simp only [hz, ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact ⟨q, hp, (zeroTail_iff b q).1 hz⟩
      · simp only [hz] at h; cases h
  · rintro ⟨q, hp, hz⟩
    rw [hp]
    simp [(zeroTail_iff b q).2 hz]

/-- **Padding is accepted only after a complete value, and only zeros**: when a DER value
ends at `q` before the end of `/Contents` and a non-zero byte follows, `parseContents`
refuses with `trailing q`; the strict parse (`Der.parseIn`, by `Der.parseIn_trailing`) refuses
any bytes there, zero padding included. -/
theorem parseContents_padded {lim : Limits} {b : ByteArray} {n : Node} {q : Nat}
    (h : parsePrefixIn lim b 0 b.size = .ok (n, q)) (hq : q < b.size) :
    parseIn lim b 0 b.size = .error (.trailing q) ∧
      ((∃ x ∈ win b q b.size, x ≠ 0) → parseContents lim b = .error (.trailing q)) := by
  refine ⟨Der.parseIn_trailing h (by simpa using hq), fun ⟨x, hx, hne⟩ => ?_⟩
  have hz : zeroTail b q = false := by
    cases hzt : zeroTail b q
    · rfl
    · exact absurd ((zeroTail_iff b q).1 hzt x hx) hne
  simp [parseContents, h, hz]

/-- Without padding, `parseContents` agrees with the strict whole-input parse. -/
theorem parseContents_of_parse {lim : Limits} {b : ByteArray} {n : Node}
    (h : Der.parse lim b = .ok n) : parseContents lim b = .ok n := by
  unfold Der.parse parseIn at h
  split at h
  · cases h
  · rename_i n' q hp
    rw [Nat.min_self] at h
    by_cases hq : q < b.size
    · simp [hq] at h
    · simp only [hq, ↓reduceIte, Except.ok.injEq] at h
      subst h
      rw [parseContents_ok_iff]
      refine ⟨q, hp, ?_⟩
      rw [Der.win_nil b (by omega)]
      simp

/-- A child of a `Spanned` node is `Spanned`. -/
theorem spanned_kid {b : ByteArray} {n c : Node} (h : Node.Spanned b n) (hc : c ∈ n.kids) :
    Node.Spanned b c := by
  cases n with
  | prim => simp [Node.kids] at hc
  | cons id s cs len kids =>
    exact (Der.spannedList_iff b kids).1 h.2 c hc

/-- The window after its first byte is the tail of the window. -/
theorem win_succ_tail (b : ByteArray) (s j : Nat) : win b (s + 1) j = (win b s j).tail := by
  unfold win
  rw [← List.drop_one, List.drop_take, List.drop_drop]
  congr 1 <;> omega

/-- **The re-tag on any node of a parsed tree**: for a `Spanned` constructed node,
`retagSet` gives exactly the canonical encoding of the node's value re-tagged as a universal
SET (the inner-node form of `Der.retagSet_spec`). -/
theorem retagSet_spanned {b : ByteArray} {n : Node} {out : ByteArray} (h : Node.Spanned b n)
    (hr : retagSet b n = some out) :
    out.data.toList = Spec.Der.encode (Spec.Der.retag (n.toTlv b)) := by
  cases n with
  | prim => simp [retagSet] at hr
  | cons id s cs len kids =>
    simp only [retagSet, Option.some.injEq] at hr
    subst hr
    have hw : win b s (cs + len) = Spec.Der.encode (.cons id (Node.toTlvList b kids)) := h.1
    rw [ByteArray.data_append, Array.toList_append, Der.extract_toList]
    show 0x31 :: win b (s + 1) (cs + len) =
      Spec.Der.encode (Spec.Der.retag (.cons id (Node.toTlvList b kids)))
    rw [Spec.Der.encode_retag, win_succ_tail, hw]

/-- The SignedData is a grandchild of the root. -/
theorem signedDataOf_mem {b : ByteArray} {root sd : Node} (h : signedDataOf b root = some sd) :
    ∃ w ∈ root.kids, sd ∈ w.kids := by
  unfold signedDataOf at h
  split at h
  · rename_i ct w hk
    split at h
    · split at h
      · rename_i sd' hw
        split at h
        · cases h; exact ⟨w, by simp [hk], by simp [hw]⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- A SignerInfo is a grandchild of the SignedData. -/
theorem signerInfosOf_mem {sd si : Node} (h : si ∈ signerInfosOf sd) :
    ∃ s ∈ sd.kids, si ∈ s.kids := by
  unfold signerInfosOf at h
  split at h
  · rename_i s hs
    split at h
    · exact ⟨s, List.mem_of_getLast? hs, h⟩
    · simp at h
  · simp at h

/-- The signed attributes are a child of the SignerInfo. -/
theorem signedAttrsOf_mem {si a : Node} (h : signedAttrsOf si = some a) : a ∈ si.kids := by
  unfold signedAttrsOf at h
  split at h
  · rename_i x y z a' rest hk
    split at h
    · cases h; simp [hk]
    · cases h
  · cases h

/-- **What the signature covers** (RFC 5652 §5.4): for the signed attributes `verifyCms`
reaches (`signedDataOf`, `signerInfosOf`, `signedAttrsOf`) in a `/Contents` that
`parseContents` accepted, the bytes hashed for the signature (`retagSet`) are exactly the
canonical DER encoding of those attributes, as parsed, re-tagged as a universal SET OF. -/
theorem signedInput_spec {lim : Limits} {b : ByteArray} {root sd si a : Node} {out : ByteArray}
    (h : parseContents lim b = .ok root) (hsd : signedDataOf b root = some sd)
    (hsi : si ∈ signerInfosOf sd) (ha : signedAttrsOf si = some a)
    (hr : retagSet b a = some out) :
    out.data.toList = Spec.Der.encode (Spec.Der.retag (a.toTlv b)) := by
  obtain ⟨q, hp, _⟩ := (parseContents_ok_iff lim b root).1 h
  have hroot := Der.parsePrefixIn_spanned (Nat.le_refl _) hp
  obtain ⟨w, hw, hsdw⟩ := signedDataOf_mem hsd
  obtain ⟨s, hs, hsis⟩ := signerInfosOf_mem hsi
  have hsd' := spanned_kid (spanned_kid hroot hw) hsdw
  have hsi' := spanned_kid (spanned_kid hsd' hs) hsis
  exact retagSet_spanned (spanned_kid hsi' (signedAttrsOf_mem ha)) hr

/-- **An unresolved algorithm is never a pass**: it is reported as unsupported, with the
resolver's reason. -/
theorem checkSignature_unresolved (key : Except String PubKey) (why : String)
    (digest sig : ByteArray) :
    checkSignature key (.error why) digest sig = .unsupported why := rfl

/-- **A pass needs a resolved algorithm and key** and their verification passing. -/
theorem checkSignature_ok {key : Except String PubKey} {alg : Except String SigAlg}
    {digest sig : ByteArray} (h : checkSignature key alg digest sig = .ok) :
    ∃ a k, alg = .ok a ∧ key = .ok k ∧ verifyWith k a digest sig = .ok := by
  unfold checkSignature at h
  split at h
  · cases h
  · rename_i a
    split at h
    · cases h
    · rename_i k
      exact ⟨a, k, rfl, rfl, h⟩

/-- `ofRsa` passes only on the primitive's success. -/
theorem ofRsa_ok {r : Except Crypt.Rsa.Failure Unit} (h : ofRsa r = .ok) : r = .ok () := by
  unfold ofRsa at h; split at h <;> first | rfl | cases h

/-- `ofEcdsa` passes only on the primitive's success. -/
theorem ofEcdsa_ok {r : Except Crypt.Ecdsa.Failure Unit} (h : ofEcdsa r = .ok) : r = .ok () := by
  unfold ofEcdsa at h; split at h <;> first | rfl | cases h

/-- **A pass is a primitive's pass**: `verifyWith` returns `ok` only when the algorithm and
the key type agree and the RSA (PKCS#1 v1.5 or PSS, 14.3) or ECDSA (14.4) verification of the
digest succeeds. -/
theorem verifyWith_ok {key : PubKey} {alg : SigAlg} {digest sig : ByteArray}
    (h : verifyWith key alg digest sig = .ok) :
    (∃ k hh, key = .rsa k false ∧ alg = .rsaPkcs1 hh ∧
        Crypt.Rsa.verifyPkcs1v15Digest k hh digest sig = .ok ()) ∨
    (∃ k po hh m s hf mf, key = .rsa k po ∧ alg = .rsaPss hh m s ∧ hh.fn? = some hf ∧
        m.fn? = some mf ∧ Crypt.Rsa.verifyPssWith k hf mf s digest sig = .ok ()) ∨
    (∃ cid pt q hh r s, key = .ec cid pt ∧ alg = .ecdsa hh ∧
        Crypt.Ecdsa.decodePoint cid.curve pt = .ok q ∧ Crypt.Ecdsa.decodeDer sig = some (r, s) ∧
        Crypt.Ecdsa.verifyDigest cid q digest r s = .ok ()) := by
  unfold verifyWith at h
  split at h
  · exact .inl ⟨_, _, rfl, rfl, ofRsa_ok h⟩
  · split at h
    · rename_i hf mf h1 h2
      exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, h1, h2, ofRsa_ok h⟩)
    · cases h
  · split at h
    · cases (ofEcdsa_ok h)
    · split at h
      · cases h
      · rename_i q hq _ r s hd
        exact .inr (.inr ⟨_, _, q, _, r, s, rfl, rfl, hq, hd, ofEcdsa_ok h⟩)
  · cases h

/-- A valid result has a passing signature. -/
theorem valid_signature {r : CmsResult} (h : r.valid = true) : r.signature = .ok := by
  unfold CmsResult.valid at h
  revert h
  cases r.signature <;> simp

end SafePdf.Core.Sig.Cms
