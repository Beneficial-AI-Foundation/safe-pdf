import SafePdf.Core.Sig.Coverage
import SafePdf.Core.Sig.Cms
import SafePdf.Core.Sig.X509
import SafePdf.Spec.SigCoverage

/-!
# The signature verdict (task 14.8)

Plan.md §6 Phase 14 ("Pure verdict in `Api`: per signature — ByteRange ok, digest ok,
signature ok, chain trusted/untrusted/expired/incomplete, coverage with the
changes-after-signing list, revocation `notChecked`"); `docs/signatures.md` §Trust model
(task 14.11: anchors and the time are data; the honest statuses).

`verifySignatures limits bytes anchors now` joins the three earlier layers, purely (no `IO`;
the trust anchors are DER certificates and `now` is a `Time` passed by the caller, S4):

* **Structure** (task 14.7, `Sig.Coverage`): the file must open on the strict path (else the
  whole call is an `Error`); its signature fields are harvested (bounded by
  `Limits.maxSigNodes`/`maxSigFieldDepth`) and each is checked exactly as
  `Coverage.verifyCoverage` checks it (`verifySignatures_reports`): the `/ByteRange` is
  well formed (`RangeStatus`, the `Flaw` if not), and its covered prefix is revisions 0..i of
  the file's n, with the objects added, changed or freed after signing (`CoverageStatus`).
  When the ByteRange is well formed but the prefix is not a complete revision, the
  cryptography is still checked (and reported), but the verdict is invalid.
* **Cryptography** (task 14.6, `Sig.Cms`): the `/Contents` value is read from the file at the
  ByteRange gap (exactly the hexadecimal string token there, `contentsAt`), the `/SubFilter`
  selects the profile (`adbe.pkcs7.detached`, `ETSI.CAdES.detached`, `adbe.pkcs7.sha1`,
  `adbe.x509.rsa_sha1` with its `/Cert`; any other is *unsupported*), and `Cms.verify` checks
  the digest of the covered bytes against the signed messageDigest (or inside the signature
  when there are no signed attributes) and the signature value with the signer certificate's
  key. **Streaming** (task 14.18): the covered bytes are never copied; `Cms.verifyDigests`
  takes their digests, which `rangeDigests` computes by feeding the two ByteRange ranges
  of the file in place to the incremental SHA-1/SHA-2 (`Sha1.update`, `Sha2.update256`, …),
  so the memory per signature is a few pending bytes beyond the input. `rangeDigests` is the
  digest of `Coverage.covered` (`rangeDigests_eq`), so the check is exactly `Cms.verify` over
  the covered bytes (`verifyDigests_range`). Each verification hashes the ranges once (twice
  for `adbe.pkcs7.sha1`; up to four times for `adbe.x509.rsa_sha1`, one per digest tried).
* **Key match**: the SubjectPublicKeyInfo `Cms` verified with (`CmsResult.signerKey`) is
  parsed by X.509's key parser and must equal the key X.509 parsed from the signer
  certificate (`KeyMatch.same`); a different key makes the signature invalid.
* **Trust** (task 14.5, `Sig.X509`): `buildChain` from the signer certificate through the
  CMS certificate bag to the anchors at `now` (bounded by `Limits.maxCertChain`); its status
  and reason are reported as they are.
* **Never claimed**: revocation (`Revocation.notChecked`, always); the signing time is the
  signer's claim (`signingTime` from the signed attributes, `dictTime` the dictionary's `/M`),
  never verified.

## Weak algorithms: warnings, never failures (policy)

SHA-1 in the signature's digest (`adbe.pkcs7.sha1`, a SHA-1 digestAlgorithm, the
`adbe.x509.rsa_sha1` SHA-1 match), SHA-1 in the signature of any certificate on the path
below its last one (the last is the anchor, or a certificate whose issuer was not found —
its own signature is not relied on), and RSA keys under 2048 bits anywhere on the path
(`Warning`). They never change the summary: a signature that verifies with SHA-1 is reported
"valid" **with** the warning, as other readers do, so the viewers can show it; a reader that
wants to refuse them can test `warnings`. (Keys and algorithms that cannot be checked at all
are `unsupported`, never warnings.)

## The summary (`SigVerdict.summary`, the vocabulary of `docs/signatures.md`)

The first that applies: **invalid** (`ByteRange` flaw; the signed bytes are not a complete
revision; a malformed signature container or profile violation; digest mismatch; signature
does not verify; ESS signing-certificate mismatch; different key) — **unsupported** (unknown
SubFilter, algorithm, key or encoding; several signers) — **signer not trusted** (any chain
status but `trusted`, with the chain's reason) — then, for a trusted valid signature
(`validSummary`): **valid, trailer /Root changed after signing** (task 14.19: a `/Root`,
`/Encrypt` or `/Info` change, `Coverage.trailerChanges`, with the count of changed objects) —
**valid, covers the whole document** (the signature covers all n revisions, nothing changed
after signing, and only whitespace follows the covered prefix) — **valid, but N bytes after the
signed revision are not displayed** (task 14.20: all n revisions covered and nothing changed,
but N bytes that no displayed revision accounts for follow the covered prefix,
`Coverage.trailingBytes`) — **valid, N objects changed after signing** (N may be 0: "later
revisions change no objects"). Theorems: `summary_valid` (valid ⇒ ByteRange ok, coverage ok,
container ok, digest ok, signature ok, ESS ok, same key, chain trusted), `summary_whole`
(whole ⇒ covered = n sections, i = n − 1, no changes), `summary_whole_exact` (also no trailer
change and no trailing bytes), `summary_changed`, `summary_changed_trailer` ("N objects
changed" never hides a trailer change), `summary_trailer`, `summary_unshown`;
`verifySignatures_valid` ties a valid verdict of a file to `Coverage.verifyCoverage`'s report
and to a trusted `X509.buildChain` result, where `Spec.SigCoverage.verifyCoverage_sound` and
`X509.buildChain_trusted` apply; `verifySignatures_whole` unfolds "covers the whole document"
to the file: the covered prefix opens as the same chain, root, trailer entries, reachable
objects and fetches as the displayed document, and the file ends at the prefix up to
whitespace.

**Files without a verdict.** `verifySignatures` returns an `Error` when the file does not
open on the strict path (e.g. data after the final `%%EOF`, `sig-isa-no-xref.pdf`,
`sig-br-trailing-junk.pdf`): no signature of such a file is checked, and the viewers show it
as "not verified" (`docs/signatures.md`; task 14.10).

Bounds: everything is bounded by `Limits` — the field walk (`maxSigNodes`,
`maxSigFieldDepth`), DER sizes and depth (`maxDerBytes`, `maxDerDepth`, in `Cms`/`X509`),
the chain (`maxCertChain`), the `/Cert` array (`maxCertChain` entries), the page lookup
(`pageScanBudget`: at most `16 · maxSigNodes` annotations resolved). The number of anchors is
the caller's.
-/

namespace SafePdf.Core.Sig.Verify

open SafePdf SafePdf.Core
open SafePdf.Core.Open (OpenDoc)
open SafePdf.Core.Sig.Coverage (Flaw ChangeKind SigField SigReport checkField harvest
  checkRange locateContents nameByteRange nameV verifyCoverage TrailerChange TrailerKey)
open SafePdf.Core.Sig.X509 (Time ChainStatus ChainResult Cert)
open SafePdf.Core.Sig.Cms (CmsResult CmsError SubFilter DigestCheck SigCheck EssCheck
  SigningTime)

/-! ## Verdict parts -/

/-- The `/ByteRange` check. -/
inductive RangeStatus where
  /-- Well formed: `[0 a b c]`, the gap `[a, b)` exactly the `/Contents` token. -/
  | ok (a b c : Nat)
  /-- Not well formed (or the signature dictionary cannot be located): why. -/
  | bad (flaw : Flaw)

/-- Whether the ByteRange is well formed. -/
def RangeStatus.isOk : RangeStatus → Bool
  | .ok .. => true
  | .bad _ => false

/-- What the signature covers (task 14.7). -/
inductive CoverageStatus where
  /-- The covered prefix is revisions `0..covered-1` of the file's `sections`; `changes` are
  the objects added, changed or freed after signing (`Coverage.sigCoverage`). -/
  | ok (covered sections : Nat) (changes : List (Nat × ChangeKind))
  /-- The ByteRange is well formed but its prefix is not a complete revision of the file. -/
  | bad (flaw : Flaw)
  /-- Not checked: the ByteRange is not well formed. -/
  | notChecked

/-- Whether the coverage was established. -/
def CoverageStatus.isOk : CoverageStatus → Bool
  | .ok .. => true
  | _ => false

/-- The signature container (`/SubFilter`, `/Contents`, CMS structure). -/
inductive CmsStatus where
  /-- Parsed; the digest and signature checks ran. -/
  | ok
  /-- Malformed, or the SubFilter's profile is not met (why). -/
  | invalid (why : String)
  /-- Cannot be checked: unknown SubFilter, several signers, an encoding beyond the DER
  limits (why). -/
  | unsupported (why : String)
  /-- Not checked: the ByteRange is not well formed. -/
  | notChecked
  deriving Repr, DecidableEq, Inhabited

/-- The digest check (the signed messageDigest against the digest of the covered bytes). -/
inductive DigestStatus where
  /-- The messageDigest attribute equals the digest of the covered bytes. -/
  | ok
  /-- No signed attributes: the digest of the covered bytes is what the signature signs, so
  it is checked by the signature check. -/
  | inSignature
  /-- The digest differs: the covered bytes were changed after signing. -/
  | mismatch
  /-- The digest algorithm is not supported (why). -/
  | unsupported (why : String)
  /-- Not checked (no container). -/
  | notChecked
  deriving Repr, DecidableEq, Inhabited

/-- Whether the digest is established (`ok`, or carried by the signature). -/
def DigestStatus.isOk : DigestStatus → Bool
  | .ok | .inSignature => true
  | _ => false

/-- The signature check. -/
inductive SignatureStatus where
  /-- The signature value verifies with the signer certificate's key. -/
  | ok
  /-- It does not (why). -/
  | invalid (why : String)
  /-- It cannot be checked: algorithm, hash, key or parameters not supported (why). -/
  | unsupported (why : String)
  /-- Not checked (no container). -/
  | notChecked
  deriving Repr, DecidableEq, Inhabited

/-- Whether the key the signature was checked with is the signer certificate's key. -/
inductive KeyMatch where
  /-- The same key (as parsed by X.509). -/
  | same
  /-- A different key: the signature is invalid. -/
  | different
  /-- Not decided (why): the certificate or the key does not parse, or an algorithm X.509
  does not model. -/
  | unknown (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- Revocation status: never checked (no OCSP/CRL; `docs/signatures.md`). -/
inductive Revocation where
  /-- Not checked. -/
  | notChecked
  deriving Repr, DecidableEq, Inhabited

/-- A weak-algorithm note (never a failure; see the module doc). -/
inductive Warning where
  /-- The signature's digest is SHA-1. -/
  | sha1Digest
  /-- Certificate `i` of the path (0 = signer) is signed with SHA-1. -/
  | sha1Certificate (i : Nat)
  /-- Certificate `i` of the path has an RSA key of `bits` bits, under 2048. -/
  | weakRsaKey (i bits : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The English text of a warning. -/
def Warning.text : Warning → String
  | .sha1Digest => "weak: the signature uses SHA-1"
  | .sha1Certificate i => s!"weak: certificate {i} of the chain is signed with SHA-1"
  | .weakRsaKey i b => s!"weak: certificate {i} of the chain has a {b}-bit RSA key"

/-- **The verdict for one signature field.** -/
structure SigVerdict where
  /-- The field's partial name `/T` (raw PDF text string bytes), if any. -/
  fieldName : Option ByteArray
  /-- The page (0-based) of the field's widget, if a page lists it in `/Annots`. -/
  page : Option Nat
  /-- The `/SubFilter` name, if present. -/
  subFilter : Option String
  /-- The ByteRange check. -/
  byteRange : RangeStatus
  /-- Coverage: revisions 0..i of n and the changes after signing. -/
  coverage : CoverageStatus
  /-- The container check. -/
  cms : CmsStatus
  /-- The digest check. -/
  digest : DigestStatus
  /-- The signature check. -/
  signature : SignatureStatus
  /-- The ESS signing-certificate check (`absent` when not present or not checked). -/
  ess : EssCheck
  /-- Whether the key used is the signer certificate's. -/
  keyMatch : KeyMatch
  /-- Chain building's result (status, reason, path), when there is a signer certificate. -/
  chain : Option ChainResult
  /-- Revocation: always `notChecked`. -/
  revocation : Revocation
  /-- The signing time the signer claims in the signed attributes (unverified). -/
  signingTime : Option SigningTime
  /-- The signature dictionary's `/M` string (the signer's claim, unverified). -/
  dictTime : Option ByteArray
  /-- The signer certificate's subject, rendered. -/
  signer : Option String
  /-- Weak-algorithm notes. -/
  warnings : List Warning
  /-- The trailer entries (`/Root`, `/Encrypt`, `/Info`) changed after signing
  (`Coverage.trailerChanges`; empty when the coverage is not established; task 14.19). -/
  trailerChanges : List TrailerChange
  /-- Bytes after the covered prefix, `0` when only whitespace follows it
  (`Coverage.trailingBytes`; `0` when the coverage is not established; task 14.20). -/
  trailing : Nat

/-! ## The summary -/

/-- The overall status of a signature (`docs/signatures.md`). -/
inductive Summary where
  /-- "valid, covers the whole document". -/
  | validWhole
  /-- "valid, N objects changed after signing" (the signature covers revisions 0..i of n,
  i < n − 1, or later revisions changed `n` objects; no trailer change). -/
  | validChanged (n : Nat)
  /-- "valid, trailer /Root changed after signing" (task 14.19): later revisions changed the
  trailer entries `keys` (which document is displayed or how it is read), and `objects`
  objects. -/
  | validTrailer (keys : List TrailerKey) (objects : Nat)
  /-- "valid, but N bytes after the signed revision are not displayed" (task 14.20): the
  signature covers every displayed revision and nothing changed, but `bytes` bytes that are not
  all whitespace follow the covered prefix (an update this reader does not display, e.g. one
  whose final `startxref` points back at the signed revision; object-scanning readers may show
  it). -/
  | validUnshown (bytes : Nat)
  /-- "invalid: reason". -/
  | invalid (reason : String)
  /-- "signer not trusted": the cryptography holds, the chain status is not `trusted`
  (`none`: no chain was built). -/
  | notTrusted (status : Option ChainStatus) (reason : String)
  /-- "unsupported: reason". -/
  | unsupported (reason : String)
  deriving Repr, Inhabited

/-- Whether a summary is one of the two valid ones. -/
def Summary.isValid : Summary → Bool
  | .validWhole | .validChanged _ | .validTrailer _ _ | .validUnshown _ => true
  | _ => false

/-- The trailer keys of a summary, `/Root, /Info`. -/
def keysText (ks : List TrailerKey) : String := ", ".intercalate (ks.map TrailerKey.text)

/-- The summary as one English line. -/
def Summary.text : Summary → String
  | .validWhole => "valid, covers the whole document"
  | .validChanged 0 => "valid, later revisions change no objects"
  | .validChanged 1 => "valid, 1 object changed after signing"
  | .validChanged n => s!"valid, {n} objects changed after signing"
  | .validTrailer ks 0 => s!"valid, trailer {keysText ks} changed after signing"
  | .validTrailer ks 1 => s!"valid, trailer {keysText ks} and 1 object changed after signing"
  | .validTrailer ks n => s!"valid, trailer {keysText ks} and {n} objects changed after signing"
  | .validUnshown 1 => "valid, but 1 byte after the signed revision is not displayed"
  | .validUnshown n => s!"valid, but {n} bytes after the signed revision are not displayed"
  | .invalid w => s!"invalid: {w}"
  | .notTrusted _ w => s!"signer not trusted: {w}"
  | .unsupported w => s!"unsupported: {w}"

/-- The English text of a chain reason. -/
def reasonText : X509.Reason → String
  | .ok => "ok"
  | .badCertificate e => s!"the signer certificate does not parse ({reprStr e})"
  | .unknownCriticalExtension i oid =>
    s!"certificate {i} has an unsupported critical extension {".".intercalate (oid.map toString)}"
  | .unsupportedAlgorithm i => s!"certificate {i}'s signature algorithm or key is not supported"
  | .chainTooLong n => s!"the chain is longer than {n} certificates"
  | .tooManyCertificates count limit =>
    s!"the signature carries {count} certificates, more than the limit of {limit}"
  | .badSignature i => s!"certificate {i}'s signature does not verify"
  | .notCA i => s!"certificate {i} issues certificates but is not a CA"
  | .pathLenExceeded i p => s!"certificate {i}'s path length constraint {p} is exceeded"
  | .noKeyCertSign i => s!"certificate {i} may not sign certificates (keyUsage)"
  | .signerKeyUsage => "the signer certificate's keyUsage does not allow signing"
  | .signerEku => "the signer certificate's extendedKeyUsage does not allow document signing"
  | .issuerNotFound i => s!"no issuer found for certificate {i} (not issued by a trust anchor)"
  | .selfSignedNotAnchor i => s!"certificate {i} is self-signed and not a trust anchor"
  | .expiredAt i => s!"certificate {i} has expired"
  | .notYetValid i => s!"certificate {i} is not yet valid"

/-- The first definitive failure, if any (the "invalid" reasons, in order). -/
def SigVerdict.invalidReason? (v : SigVerdict) : Option String :=
  match v.byteRange, v.coverage, v.cms, v.digest, v.signature, v.ess, v.keyMatch with
  | .bad f, _, _, _, _, _, _ => some s!"ByteRange: {f.tag}"
  | _, .bad f, _, _, _, _, _ => some s!"the signed bytes are not a complete revision ({f.tag})"
  | _, _, .invalid w, _, _, _, _ => some w
  | _, _, _, .mismatch, _, _, _ =>
    some "digest mismatch: the signed bytes were changed after signing"
  | _, _, _, _, .invalid w, _, _ => some s!"signature: {w}"
  | _, _, _, _, _, .mismatch w, _ => some s!"ESS signing-certificate: {w}"
  | _, _, _, _, _, _, .different =>
    some "the signer certificate's key is not the key the signature was checked with"
  | _, _, _, _, _, _, _ => none

/-- The first reason the cryptography could not be checked, if any. -/
def SigVerdict.unsupportedReason? (v : SigVerdict) : Option String :=
  match v.cms, v.digest, v.signature, v.ess, v.keyMatch with
  | .unsupported w, _, _, _, _ => some w
  | _, .unsupported w, _, _, _ => some s!"digest: {w}"
  | _, _, .unsupported w, _, _ => some s!"signature: {w}"
  | _, _, _, .unsupported w, _ => some s!"ESS signing-certificate: {w}"
  | _, _, _, _, .unknown w => some s!"signer key: {w}"
  | _, _, _, _, _ => none

/-- Whether the ESS check passed or was absent. -/
def essOk : EssCheck → Bool
  | .absent | .ok => true
  | _ => false

/-- **Every check below trust passed**: ByteRange and coverage established, container ok,
digest ok, signature ok, ESS ok or absent, same key. -/
def SigVerdict.checksOk (v : SigVerdict) : Bool :=
  v.byteRange.isOk && v.coverage.isOk && v.cms == .ok && v.digest.isOk &&
    v.signature == .ok && essOk v.ess && v.keyMatch == .same

/-- **The valid summary of an established coverage** (tasks 14.8, 14.19, 14.20): a trailer
change first (`validTrailer`), then "covers the whole document" only when every section is
covered, nothing changed and nothing but whitespace follows the covered prefix
(`validUnshown` when something does), else `validChanged`. -/
def validSummary (k n : Nat) (ch : List (Nat × ChangeKind)) (tr : List TrailerChange)
    (tl : Nat) : Summary :=
  match tr with
  | [] =>
    if k = n ∧ ch = [] then
      if tl = 0 then .validWhole else .validUnshown tl
    else .validChanged ch.length
  | t :: ts => .validTrailer ((t :: ts).map (·.key)) ch.length

/-- **The overall status** (see the module doc for the order). -/
def SigVerdict.summary (v : SigVerdict) : Summary :=
  match v.invalidReason? with
  | some w => .invalid w
  | none =>
    match v.unsupportedReason? with
    | some w => .unsupported w
    | none =>
      if v.checksOk then
        match v.chain with
        | none => .notTrusted none "no signer certificate"
        | some c =>
          if c.status = .trusted then
            match v.coverage with
            | .ok k n ch => validSummary k n ch v.trailerChanges v.trailing
            | _ => .unsupported "coverage not established"
          else .notTrusted (some c.status) (reasonText c.reason)
      else .unsupported "the signature could not be checked completely"

/-- The notes every verdict carries: revocation not checked, the claimed signing time is
unverified, what chain building never checks, the warnings. -/
def SigVerdict.notes (v : SigVerdict) : List String :=
  ["revocation not checked"] ++
  (if v.signingTime.isSome || v.dictTime.isSome then
    ["the signing time is the signer's claim (not verified)"] else []) ++
  ["not checked: " ++ ", ".intercalate X509.uncheckedAspects] ++
  v.warnings.map Warning.text

/-- The headline the viewers show: the summary, then "revocation not checked". -/
def SigVerdict.headline (v : SigVerdict) : String :=
  v.summary.text ++ "; revocation not checked"

/-! ## Building blocks -/

/-- The characters of a PDF name (bytes as Latin-1). -/
def nameText (n : Name) : String := String.ofList (n.bytes.map fun b => Char.ofNat b.toNat)

/-- `/SubFilter`. -/
def nameSubFilter : Name := Name.ofString "SubFilter"
/-- `/Cert`. -/
def nameCert : Name := Name.ofString "Cert"
/-- `/M`. -/
def nameM : Name := Name.ofString "M"
/-- `/Subtype`. -/
def nameSubtype : Name := Name.ofString "Subtype"
/-- `/Widget`. -/
def nameWidget : Name := Name.ofString "Widget"
/-- `/Parent`. -/
def nameParent : Name := Name.ofString "Parent"

/-- **The covered bytes in one buffer**: `bytes[0, a) ++ bytes[b, b + c)` copied into one
array allocated with capacity `a + c` (no intermediate copies). The verdict does not use it
since task 14.18 (it hashes the ranges in place, `rangeDigests`); kept for callers that want
the bytes. -/
def coveredBytes (bytes : ByteArray) (a b c : Nat) : ByteArray :=
  let first := bytes.copySlice 0 (ByteArray.emptyWithCapacity (a + c)) 0 a
  bytes.copySlice b first first.size c

/-- Copying a prefix into an empty buffer is `extract`. -/
theorem copySlice_empty (bytes : ByteArray) (a n : Nat) :
    bytes.copySlice 0 (ByteArray.emptyWithCapacity n) 0 a = bytes.extract 0 a := by
  apply ByteArray.ext
  simp [ByteArray.copySlice, ByteArray.emptyWithCapacity]
  exact Nat.zero_le _

/-- Copying a slice to the end of a buffer appends it. -/
theorem copySlice_end (bytes x : ByteArray) (b c : Nat) :
    bytes.copySlice b x x.size c = x ++ bytes.extract b (b + c) := by
  apply ByteArray.ext
  simp [ByteArray.copySlice]
  have h1 : x.data.extract 0 x.size = x.data := Array.extract_size
  have h2 : x.data.extract (x.size + min c (bytes.size - b)) x.size = #[] := by
    apply Array.extract_eq_empty_of_le
    simp only [ByteArray.size]
    omega
  rw [h1, h2]
  simp

/-- `coveredBytes` is `Coverage.covered`. -/
theorem coveredBytes_eq (bytes : ByteArray) (a b c : Nat) :
    coveredBytes bytes a b c = Coverage.covered bytes a b c := by
  simp only [coveredBytes, copySlice_empty, copySlice_end, Coverage.covered]

/-- **The digests of the covered bytes, in place** (task 14.18): each hash fed the two ranges
`bytes[0, a)` and `bytes[b, b + c)` of the file without copying them (SHA-224 has no
implementation and is never asked for: empty). -/
def rangeDigests (bytes : ByteArray) (a b c : Nat) : Cms.ContentDigests
  | .sha1 => Crypt.Sha1.final (Crypt.Sha1.update (Crypt.Sha1.update Crypt.Sha1.init bytes 0 a)
      bytes b (b + c))
  | .sha256 => Crypt.Sha2.final256 (Crypt.Sha2.update256
      (Crypt.Sha2.update256 Crypt.Sha2.init256 bytes 0 a) bytes b (b + c))
  | .sha384 => Crypt.Sha2.final384 (Crypt.Sha2.update512
      (Crypt.Sha2.update512 Crypt.Sha2.init384 bytes 0 a) bytes b (b + c))
  | .sha512 => Crypt.Sha2.final512 (Crypt.Sha2.update512
      (Crypt.Sha2.update512 Crypt.Sha2.init512 bytes 0 a) bytes b (b + c))
  | .sha224 => ByteArray.empty

/-- **The in-place digests are the digests of the covered bytes** (`Coverage.covered`, the
bytes the ByteRange covers): by the two-window theorems of the incremental hashes. -/
theorem rangeDigests_eq (bytes : ByteArray) (a b c : Nat) :
    rangeDigests bytes a b c = Cms.coveredDigests (Coverage.covered bytes a b c) := by
  funext h
  cases h
  · exact Crypt.Sha1.final_update_update bytes 0 a bytes b (b + c)
  · rfl
  · exact Crypt.Sha2.final256_update_update bytes 0 a bytes b (b + c)
  · exact Crypt.Sha2.final384_update_update bytes 0 a bytes b (b + c)
  · exact Crypt.Sha2.final512_update_update bytes 0 a bytes b (b + c)

/-- **The streamed check is the check over the covered bytes**: `Cms.verifyDigests` with the
in-place digests is `Cms.verify` over `Coverage.covered` (what the verdict ran before task
14.18, through the copy `coveredBytes`, `coveredBytes_eq`). -/
theorem verifyDigests_range (lim : Limits) (sf : SubFilter) (contents : ByteArray)
    (certs : List ByteArray) (bytes : ByteArray) (a b c : Nat) :
    Cms.verifyDigests lim sf contents certs (rangeDigests bytes a b c) =
      Cms.verify lim sf contents certs (Coverage.covered bytes a b c) := by
  rw [rangeDigests_eq, Cms.verify_eq]

/-- Whether a flaw is about the `/ByteRange` itself (rather than the revision rule). -/
def isRangeFlaw : Flaw → Bool
  | .notRevisionEnd | .prefixNotStrict _ | .chainMismatch => false
  | _ => true

/-- The signature dictionary of a field (its `/V`, an indirect dictionary). -/
def sigDictOf (d : OpenDoc) (lim : Limits) (f : SigField) : Option Dict :=
  match f.value with
  | .ref n g =>
    match Doc.resolve d lim (.ref n g) with
    | .ok (.dict sd) => some sd
    | _ => none
  | _ => none

/-- The ByteRange of a field checked as `Coverage.checkField` checks it, without the
revision rule. -/
def rangeOf (d : OpenDoc) (lim : Limits) (f : SigField) : Except Flaw (Nat × Nat × Nat) :=
  match f.value with
  | .ref n g =>
    match Doc.resolve d lim (.ref n g) with
    | .ok (.dict sd) =>
      match Dict.get? sd nameByteRange with
      | none => .error .byteRangeMissing
      | some brRaw =>
        let br := match Doc.resolve d lim brRaw with
          | .ok o => o
          | .error _ => .null
        checkRange d.bytes.size (locateContents d n g) br
    | _ => .error .notSigDict
  | _ => .error .notIndirect

/-- **The `/Contents` value at the ByteRange gap**: the decoded hexadecimal string token that
starts at `a` and ends exactly at `b` (what the ByteRange excludes, and nothing else). -/
def contentsAt (bytes : ByteArray) (a b : Nat) : Option ByteArray :=
  match Lex.tokenAt bytes a with
  | .ok (some (.hexString s, q)) => if q = b then some s else none
  | _ => none

/-- The `/Cert` strings of an `adbe.x509.rsa_sha1` signature dictionary (a string or an
array of at most `maxCertChain` strings; the first is the signer's). -/
def certsOf (d : OpenDoc) (lim : Limits) (sd : Dict) : List ByteArray :=
  match Dict.get? sd nameCert with
  | some o =>
    match Doc.resolve d lim o with
    | .ok (.string s) => [s]
    | .ok (.array xs) =>
      (xs.take lim.maxCertChain).filterMap fun x =>
        match Doc.resolve d lim x with
        | .ok (.string s) => some s
        | _ => none
    | _ => []
  | none => []

/-- The English text of a CMS refusal. -/
def cmsErrorText : CmsError → String
  | .der e => s!"the signature is not DER ({reprStr e})"
  | .trailing off => s!"non-zero bytes after the signature value (offset {off})"
  | .notSignedData => "not a CMS SignedData"
  | .malformed w => s!"malformed signature: {w}"
  | .multipleSigners n => s!"{n} signers in one signature (one is supported)"
  | .noSigner => "no signer in the signature"
  | .signerNotFound => "the signer certificate is not in the signature"
  | .ambiguousSigner => "several different certificates match the signer"
  | .profile w => s!"SubFilter profile: {w}"

/-- How a CMS refusal is reported: encodings beyond the DER limits and several signers are
unsupported; everything else is invalid. -/
def cmsErrorStatus (e : CmsError) : CmsStatus :=
  match e with
  | .der (.depth _) | .der (.tooLarge _) | .der (.highTag _) | .multipleSigners _ =>
    .unsupported (cmsErrorText e)
  | _ => .invalid (cmsErrorText e)

/-- The digest status of a CMS result. -/
def digestOf : DigestCheck → DigestStatus
  | .ok => .ok
  | .mismatch => .mismatch
  | .inSignature => .inSignature
  | .unsupported w => .unsupported w

/-- The signature status of a CMS result. -/
def signatureOf : SigCheck → SignatureStatus
  | .ok => .ok
  | .invalid w => .invalid w
  | .unsupported w => .unsupported w

/-- **Key match**: the SubjectPublicKeyInfo `Cms` checked the signature with, parsed by X.509's
key parser, against the key X.509 parsed from the signer certificate. -/
def keyMatchOf (lim : Limits) (r : CmsResult) (signer : Except X509.CertError Cert) : KeyMatch :=
  match signer with
  | .error _ => .unknown "the signer certificate does not parse as X.509"
  | .ok c =>
    match Der.parse lim r.signerKey with
    | .error _ => .unknown "the signature's public key is not DER"
    | .ok node =>
      match X509.parseSpki lim r.signerKey node with
      | .error _ => .unknown "the signature's public key does not parse"
      | .ok k =>
        if k = c.key then
          match k with
          | .other _ => .unknown "a public key algorithm X.509 does not model"
          | _ => .same
        else .different

/-- The bit length of an RSA modulus. -/
def rsaBits (n : Nat) : Nat := Nat.log2 n + 1

/-- Whether a certificate signature algorithm uses SHA-1. -/
def sigAlgSha1 : X509.SigAlg → Bool
  | .rsaPkcs1 .sha1 | .ecdsa .sha1 | .rsaPss .sha1 _ _ => true
  | _ => false

/-- **The weak-algorithm warnings** of a verified signature with chain path `path`. -/
def warningsOf (r : CmsResult) (path : List Cert) : List Warning :=
  (if r.digestWeak then [.sha1Digest] else []) ++
  (path.zipIdx.filterMap fun (c, i) =>
    if i + 1 < path.length && sigAlgSha1 c.sigAlg then some (.sha1Certificate i) else none) ++
  (path.zipIdx.filterMap fun (c, i) =>
    match c.key with
    | .rsa n _ => if rsaBits n < 2048 then some (.weakRsaKey i (rsaBits n)) else none
    | _ => none)

/-! ## Pages of signature widgets -/

/-- At most this many annotations are resolved to find the pages of signature widgets. -/
def pageScanBudget (lim : Limits) : Nat := 16 * lim.maxSigNodes

/-- The inherited `/V` of a field node through `/Parent` (at most `fuel` levels). -/
def parentValue (d : OpenDoc) (lim : Limits) : Nat → PdfObject → Option PdfObject
  | 0, _ => none
  | fuel + 1, o =>
    match Doc.resolve d lim o with
    | .ok (.dict nd) =>
      match Dict.get? nd nameV with
      | some v => some v
      | none =>
        match Dict.get? nd nameParent with
        | some p => parentValue d lim fuel p
        | none => none
    | _ => none

/-- The field value of a widget annotation (`/V`, inherited through `/Parent`), if `a` is
one. -/
def widgetValue (d : OpenDoc) (lim : Limits) (a : PdfObject) : Option PdfObject :=
  match Doc.resolve d lim a with
  | .ok (.dict ad) =>
    if Dict.get? ad nameSubtype = some (.name nameWidget) then
      match Dict.get? ad nameV with
      | some v => some v
      | none =>
        match Dict.get? ad nameParent with
        | some p => parentValue d lim lim.maxSigFieldDepth p
        | none => none
    else none
  | _ => none

/-- The pages of the document, in order (the page-tree walk; empty when it fails). -/
def pagesOf (d : OpenDoc) (lim : Limits) : List Doc.Page :=
  match d.trailer.root? with
  | none => []
  | some (n, g) =>
    match Doc.resolve d lim (.ref n g) with
    | .ok (.dict cat) =>
      match Dict.get? cat (Name.ofString "Pages") with
      | some (.ref pn pg) =>
        match Doc.walk d lim pn pg with
        | .ok st => st.pages.reverse
        | .error _ => []
      | _ => []
    | _ => []

/-- The annotations of a page (unresolved). -/
def pageAnnots (d : OpenDoc) (lim : Limits) (p : Doc.Page) : List PdfObject :=
  match Doc.resolve d lim (.ref p.num p.gen) with
  | .ok (.dict pd) =>
    match Doc.key d lim pd "Annots" with
    | .ok (.array xs) => xs
    | _ => []
  | _ => []

/-- **The page of each widget's field value**: pairs (value, page index), for the first
`pageScanBudget` annotations of the document in page order. -/
def sigPages (d : OpenDoc) (lim : Limits) : List (PdfObject × Nat) :=
  let annots := ((pagesOf d lim).zipIdx.flatMap fun (p, i) =>
    (pageAnnots d lim p).map fun a => (a, i)).take (pageScanBudget lim)
  annots.filterMap fun (a, i) => (widgetValue d lim a).map fun v => (v, i)

/-- The page of a signature value. -/
def pageOf (pages : List (PdfObject × Nat)) (v : PdfObject) : Option Nat :=
  (pages.find? fun p => decide (p.1 = v)).map (·.2)

/-! ## One signature -/

/-- What every signature of one call shares. -/
structure Ctx where
  /-- The limits. -/
  lim : Limits
  /-- The displayed document (strict open). -/
  d : OpenDoc
  /-- The trust anchors, parsed (those that do not parse are dropped). -/
  anchors : List Cert
  /-- The caller's time. -/
  now : Time
  /-- Pages of signature widgets (`sigPages`). -/
  pages : List (PdfObject × Nat)

/-- The cryptographic part of a verdict. -/
structure Crypto where
  /-- The `/SubFilter` name. -/
  subFilter : Option String := none
  /-- The container check. -/
  cms : CmsStatus := .notChecked
  /-- The digest check. -/
  digest : DigestStatus := .notChecked
  /-- The signature check. -/
  signature : SignatureStatus := .notChecked
  /-- The ESS check. -/
  ess : EssCheck := .absent
  /-- The key match. -/
  keyMatch : KeyMatch := .unknown "not checked"
  /-- Chain building's result. -/
  chain : Option ChainResult := none
  /-- The claimed signing time. -/
  signingTime : Option SigningTime := none
  /-- The signer's subject. -/
  signer : Option String := none
  /-- The warnings. -/
  warnings : List Warning := []

/-- The chain of a verified CMS result: `buildChain` from its signer certificate (parsed by
X.509) through its bag to the anchors; a signer that does not parse is `unsupported`. -/
def chainOf (cx : Ctx) (r : CmsResult) (signer : Except X509.CertError Cert) : ChainResult :=
  match signer with
  | .error e => ⟨.unsupported, .badCertificate e, []⟩
  | .ok s => X509.buildChain cx.lim cx.anchors (X509.parseAll cx.lim r.certs) cx.now s

/-- The verdict parts of a verified CMS result. -/
def cryptoOfResult (cx : Ctx) (sfn : String) (r : CmsResult) : Crypto :=
  let signer := X509.parseCert cx.lim r.signerCert
  let chain := chainOf cx r signer
  { subFilter := some sfn, cms := .ok, digest := digestOf r.digest,
    signature := signatureOf r.signature, ess := r.ess, keyMatch := keyMatchOf cx.lim r signer,
    chain := some chain, signingTime := r.signingTime,
    signer := signer.toOption.map fun c => c.subject.render,
    warnings := warningsOf r (match chain.path, signer with
      | [], .ok c => [c]
      | p, _ => p) }

/-- **The cryptographic checks of one signature**: SubFilter, `/Contents` at the gap,
`Cms.verifyDigests` with the digests of the covered bytes computed in place (`rangeDigests`;
the same as `Cms.verify` over the covered bytes, `verifyDigests_range`), key match, chain. -/
def cryptoOf (cx : Ctx) (sd : Option Dict) (rng : Except Flaw (Nat × Nat × Nat)) : Crypto :=
  let sfName : Option String := sd.bind fun sd =>
    match Dict.get? sd nameSubFilter with
    | some (.name n) => some (nameText n)
    | _ => none
  match rng with
  | .error _ => { subFilter := sfName }
  | .ok (a, b, c) =>
    match sfName with
    | none => { cms := .unsupported "no /SubFilter" }
    | some sfn =>
      match SubFilter.ofName? sfn with
      | none => { subFilter := sfName, cms := .unsupported s!"SubFilter {sfn} is not supported" }
      | some sf =>
        match contentsAt cx.d.bytes a b with
        | none => { subFilter := sfName, cms := .invalid "/Contents is not a hexadecimal string" }
        | some contents =>
          let certs := match sd, sf with
            | some sd, .x509RsaSha1 => certsOf cx.d cx.lim sd
            | _, _ => []
          match Cms.verifyDigests cx.lim sf contents certs (rangeDigests cx.d.bytes a b c) with
          | .error e => { subFilter := sfName, cms := cmsErrorStatus e }
          | .ok r => cryptoOfResult cx sfn r

/-- **The verdict of one signature field**, from its structural report (as
`Coverage.verifyCoverage` makes it). -/
def verdictOf (cx : Ctx) (r : SigReport) : SigVerdict :=
  let sd := sigDictOf cx.d cx.lim r.field
  let rc : Except Flaw (Nat × Nat × Nat) × CoverageStatus := match r.result with
    | .ok cov => (.ok cov.range, .ok cov.covered cov.sections cov.changes)
    | .error fl =>
      if isRangeFlaw fl then (.error fl, .notChecked) else (rangeOf cx.d cx.lim r.field, .bad fl)
  let ext : List TrailerChange × Nat := match r.result with
    | .ok cov => (cov.trailer, cov.trailing)
    | .error _ => ([], 0)
  let cr := cryptoOf cx sd rc.1
  { fieldName := r.field.name, page := pageOf cx.pages r.field.value, subFilter := cr.subFilter,
    byteRange := match rc.1 with
      | .ok (a, b, c) => .ok a b c
      | .error f => .bad f,
    coverage := rc.2, cms := cr.cms, digest := cr.digest, signature := cr.signature,
    ess := cr.ess, keyMatch := cr.keyMatch, chain := cr.chain, revocation := .notChecked,
    signingTime := cr.signingTime,
    dictTime := sd.bind fun sd => match Dict.get? sd nameM with
      | some (.string s) => some s
      | _ => none,
    signer := cr.signer, warnings := cr.warnings, trailerChanges := ext.1, trailing := ext.2 }

/-! ## Entry point -/

/-- **Verifies every signature of a PDF** (pure): `anchors` are trust-anchor certificates
(DER), `now` the time to judge validity at (both from the caller). The file must open on the
strict path (else the error); then one verdict per signature field, in harvest order. -/
def verifySignatures (lim : Limits) (bytes : ByteArray) (anchors : List ByteArray) (now : Time) :
    Except Error (List SigVerdict) :=
  match Xref.Chain.loadChain lim bytes with
  | .error e => .error e
  | .ok revs =>
    match Open.strictOpen lim bytes with
    | .error e => .error e
    | .ok d =>
      let fields := harvest d lim
      let cx : Ctx := { lim, d, anchors := X509.parseAll lim anchors, now,
                        pages := if fields.isEmpty then [] else sigPages d lim }
      .ok (fields.map fun f => verdictOf cx ⟨f, checkField lim revs d f⟩)

/-! ## Theorems -/

/-- **A valid summary implies every check passed**: ByteRange well formed, coverage
established, container ok, digest ok (or carried by the signature), signature ok, ESS ok or
absent, the same key, and a trusted chain. -/
theorem summary_valid (v : SigVerdict) (h : v.summary.isValid = true) :
    v.byteRange.isOk = true ∧ v.coverage.isOk = true ∧ v.cms = .ok ∧ v.digest.isOk = true ∧
      v.signature = .ok ∧ essOk v.ess = true ∧ v.keyMatch = .same ∧
      ∃ c, v.chain = some c ∧ c.status = .trusted := by
  unfold SigVerdict.summary at h
  split at h
  · simp [Summary.isValid] at h
  · split at h
    · simp [Summary.isValid] at h
    · split at h
      · rename_i hc
        simp only [SigVerdict.checksOk, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
        refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
        split at h
        · simp [Summary.isValid] at h
        · rename_i c hch
          split at h
          · exact ⟨c, hch, by assumption⟩
          · simp [Summary.isValid] at h
      · simp [Summary.isValid] at h

/-- **A valid summary is `validSummary` of an established coverage**: the coverage is
`ok k n ch`, and the summary is decided by `validSummary` from it, the trailer changes and the
bytes after the covered prefix. -/
theorem summary_valid_form (v : SigVerdict) (h : v.summary.isValid = true) :
    ∃ k n ch, v.coverage = .ok k n ch ∧
      v.summary = validSummary k n ch v.trailerChanges v.trailing := by
  have h' := h
  unfold SigVerdict.summary at h'
  split at h'
  · simp [Summary.isValid] at h'
  · rename_i hi
    split at h'
    · simp [Summary.isValid] at h'
    · rename_i hu
      split at h'
      · rename_i hc
        split at h'
        · simp [Summary.isValid] at h'
        · rename_i c hch
          split at h'
          · rename_i ht
            split at h'
            · rename_i k n ch hcov
              refine ⟨k, n, ch, hcov, ?_⟩
              unfold SigVerdict.summary
              simp [hi, hu, hc, hch, ht, hcov]
            · simp [Summary.isValid] at h'
          · simp [Summary.isValid] at h'
      · simp [Summary.isValid] at h'

/-- `validSummary` says "covers the whole document" only for every section covered, no
object change, no trailer change and nothing after the covered prefix. -/
theorem validSummary_whole {k n : Nat} {ch : List (Nat × ChangeKind)} {tr : List TrailerChange}
    {tl : Nat} (h : validSummary k n ch tr tl = .validWhole) :
    k = n ∧ ch = [] ∧ tr = [] ∧ tl = 0 := by
  unfold validSummary at h
  split at h
  · split at h
    · rename_i hkn
      split at h
      · exact ⟨hkn.1, hkn.2, rfl, by assumption⟩
      · cases h
    · cases h
  · cases h

/-- `validSummary` says "N objects changed" only with no trailer change, and not for a whole
coverage with no object change. -/
theorem validSummary_changed {k n m : Nat} {ch : List (Nat × ChangeKind)}
    {tr : List TrailerChange} {tl : Nat} (h : validSummary k n ch tr tl = .validChanged m) :
    tr = [] ∧ ch.length = m ∧ ¬ (k = n ∧ ch = []) := by
  unfold validSummary at h
  split at h
  · split at h
    · split at h <;> cases h
    · rename_i hkn
      simp only [Summary.validChanged.injEq] at h
      exact ⟨rfl, h, hkn⟩
  · cases h

/-- `validSummary` names the trailer keys exactly when there is a trailer change. -/
theorem validSummary_trailer {k n m : Nat} {ch : List (Nat × ChangeKind)}
    {tr : List TrailerChange} {tl : Nat} {ks : List TrailerKey}
    (h : validSummary k n ch tr tl = .validTrailer ks m) :
    tr ≠ [] ∧ ks = tr.map (·.key) ∧ ch.length = m := by
  unfold validSummary at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · simp only [Summary.validTrailer.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, rfl, rfl⟩

/-- `validSummary` reports unshown bytes only for a whole coverage with no change and a
nonzero count of bytes after the covered prefix. -/
theorem validSummary_unshown {k n m : Nat} {ch : List (Nat × ChangeKind)}
    {tr : List TrailerChange} {tl : Nat} (h : validSummary k n ch tr tl = .validUnshown m) :
    k = n ∧ ch = [] ∧ tr = [] ∧ tl = m ∧ m ≠ 0 := by
  unfold validSummary at h
  split at h
  · split at h
    · rename_i hkn
      split at h
      · cases h
      · rename_i htl
        simp only [Summary.validUnshown.injEq] at h
        subst h
        exact ⟨hkn.1, hkn.2, rfl, rfl, htl⟩
    · cases h
  · cases h

/-- **"Covers the whole document"** implies the coverage is revisions 0..n−1 of n (`i = n − 1`
with `covered = i + 1`) and nothing changed after signing (plus everything `summary_valid`
gives). -/
theorem summary_whole (v : SigVerdict) (h : v.summary = .validWhole) :
    ∃ n, v.coverage = .ok n n [] := by
  obtain ⟨k, n, ch, hcov, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  obtain ⟨rfl, rfl, -, -⟩ := validSummary_whole hs.symm
  exact ⟨k, hcov⟩

/-- **"Covers the whole document", exactly** (tasks 14.19, 14.20): every section is covered,
no object changed, **no trailer entry changed** (`/Root`, `/Encrypt`, `/Info`) and **nothing
but whitespace follows the covered prefix** (`trailing = 0`). -/
theorem summary_whole_exact (v : SigVerdict) (h : v.summary = .validWhole) :
    ∃ n, v.coverage = .ok n n [] ∧ v.trailerChanges = [] ∧ v.trailing = 0 := by
  obtain ⟨k, n, ch, hcov, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  obtain ⟨rfl, rfl, htr, htl⟩ := validSummary_whole hs.symm
  exact ⟨k, hcov, htr, htl⟩

/-- **"Valid, N objects changed after signing"**: the coverage is established, `N` is the
length of the change list, and the signature does not cover the whole document with no
changes. -/
theorem summary_changed (v : SigVerdict) {m : Nat} (h : v.summary = .validChanged m) :
    ∃ k n ch, v.coverage = .ok k n ch ∧ ch.length = m ∧ ¬ (k = n ∧ ch = []) := by
  obtain ⟨k, n, ch, hcov, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  obtain ⟨-, hm, hkn⟩ := validSummary_changed hs.symm
  exact ⟨k, n, ch, hcov, hm, hkn⟩

/-- **"Valid, N objects changed" (and "later revisions change no objects") never hides a
trailer change** (task 14.19): those summaries imply no `/Root`, `/Encrypt` or `/Info`
change. -/
theorem summary_changed_trailer (v : SigVerdict) {m : Nat} (h : v.summary = .validChanged m) :
    v.trailerChanges = [] := by
  obtain ⟨k, n, ch, -, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  exact (validSummary_changed hs.symm).1

/-- **"Valid, trailer … changed after signing"** (task 14.19): the coverage is established,
the trailer change list is nonempty and the summary names its keys, and `m` objects changed. -/
theorem summary_trailer (v : SigVerdict) {ks : List TrailerKey} {m : Nat}
    (h : v.summary = .validTrailer ks m) :
    ∃ k n ch, v.coverage = .ok k n ch ∧ v.trailerChanges ≠ [] ∧
      ks = v.trailerChanges.map (·.key) ∧ ch.length = m := by
  obtain ⟨k, n, ch, hcov, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  obtain ⟨hne, hks, hm⟩ := validSummary_trailer hs.symm
  exact ⟨k, n, ch, hcov, hne, hks, hm⟩

/-- **"Valid, but N bytes after the signed revision are not displayed"** (task 14.20): every
section is covered, nothing changed, and `N ≠ 0` bytes that are not all whitespace follow the
covered prefix. -/
theorem summary_unshown (v : SigVerdict) {m : Nat} (h : v.summary = .validUnshown m) :
    ∃ n, v.coverage = .ok n n [] ∧ v.trailerChanges = [] ∧ v.trailing = m ∧ m ≠ 0 := by
  obtain ⟨k, n, ch, hcov, hs⟩ := summary_valid_form v (by rw [h]; rfl)
  rw [h] at hs
  obtain ⟨rfl, rfl, htr, htl, hm⟩ := validSummary_unshown hs.symm
  exact ⟨k, hcov, htr, htl, hm⟩

/-- `verifySignatures` runs `Coverage.verifyCoverage`'s checks: on success, its verdicts are
the verdicts of `verifyCoverage`'s reports, with the caller's limits, time and parsed
anchors, over the strictly opened file. -/
theorem verifySignatures_reports {lim : Limits} {bytes : ByteArray} {anchors : List ByteArray}
    {now : Time} {vs : List SigVerdict} (h : verifySignatures lim bytes anchors now = .ok vs) :
    ∃ reps cx, verifyCoverage lim bytes = .ok reps ∧ vs = reps.map (verdictOf cx) ∧
      cx.lim = lim ∧ cx.now = now ∧ cx.anchors = X509.parseAll lim anchors ∧
      Open.strictOpen lim bytes = .ok cx.d := by
  unfold verifySignatures at h
  split at h
  · cases h
  · rename_i revs hl
    split at h
    · cases h
    · rename_i d hd
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨(harvest d lim).map fun f => (⟨f, checkField lim revs d f⟩ : SigReport), (⟨lim, d, X509.parseAll lim anchors, now,
        if (harvest d lim).isEmpty then [] else sigPages d lim⟩ : Ctx), ?_, ?_, rfl, rfl, rfl,
        hd⟩
      · simp only [verifyCoverage, hl, hd]
      · simp only [List.map_map]
        rfl

/-- The coverage of a verdict is the coverage of its report. -/
theorem verdictOf_coverage {cx : Ctx} {r : SigReport} {k n : Nat} {ch : List (Nat × ChangeKind)}
    (h : (verdictOf cx r).coverage = .ok k n ch) :
    ∃ cov, r.result = .ok cov ∧ cov.covered = k ∧ cov.sections = n ∧ cov.changes = ch := by
  unfold verdictOf at h
  simp only at h
  split at h
  · rename_i cov hr
    simp only [CoverageStatus.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨cov, hr, rfl, rfl, rfl⟩
  · split at h <;> cases h

/-- The chain of `cryptoOfResult` is `chainOf`. -/
theorem cryptoOfResult_chain {cx : Ctx} {sfn : String} {r : CmsResult} {c : ChainResult}
    (h : (cryptoOfResult cx sfn r).chain = some c) (ht : c.status = .trusted) :
    ∃ bag signer, c = X509.buildChain cx.lim cx.anchors bag cx.now signer := by
  unfold cryptoOfResult chainOf at h
  simp only [Option.some.injEq] at h
  split at h
  · subst h; cases ht
  · exact ⟨_, _, h.symm⟩

/-- A trusted chain of `cryptoOf` is `buildChain` from a signer through some bag to the
call's anchors at the call's time. -/
theorem cryptoOf_chain {cx : Ctx} {sd : Option Dict} {rng : Except Flaw (Nat × Nat × Nat)}
    {c : ChainResult} (h : (cryptoOf cx sd rng).chain = some c) (ht : c.status = .trusted) :
    ∃ bag signer, c = X509.buildChain cx.lim cx.anchors bag cx.now signer := by
  unfold cryptoOf at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · exact cryptoOfResult_chain h ht

/-- A verdict's trusted chain is `buildChain` from a signer through some bag to the call's
anchors at the call's time. -/
theorem verdictOf_chain {cx : Ctx} {r : SigReport} {c : ChainResult}
    (h : (verdictOf cx r).chain = some c) (ht : c.status = .trusted) :
    ∃ bag signer, c = X509.buildChain cx.lim cx.anchors bag cx.now signer := by
  unfold verdictOf at h
  exact cryptoOf_chain h ht

/-- **A valid verdict of a file, end to end**: the checks of `summary_valid` hold, the
coverage is that of a `Coverage.verifyCoverage` report of the same file (so
`Spec.SigCoverage.verifyCoverage_sound` applies: the covered prefix is revisions 0..i of the
file's chain and the change list is exactly the objects whose value differs), and the chain
is a trusted `X509.buildChain` result over the caller's anchors at the caller's time (so
`X509.buildChain_trusted` applies). -/
theorem verifySignatures_valid {lim : Limits} {bytes : ByteArray} {anchors : List ByteArray}
    {now : Time} {vs : List SigVerdict} {v : SigVerdict}
    (h : verifySignatures lim bytes anchors now = .ok vs) (hv : v ∈ vs)
    (hval : v.summary.isValid = true) :
    v.byteRange.isOk = true ∧ v.cms = .ok ∧ v.digest.isOk = true ∧ v.signature = .ok ∧
      essOk v.ess = true ∧ v.keyMatch = .same ∧
      (∃ reps r cov, verifyCoverage lim bytes = .ok reps ∧ r ∈ reps ∧ r.result = .ok cov ∧
        v.coverage = .ok cov.covered cov.sections cov.changes) ∧
      ∃ bag signer, v.chain = some (X509.buildChain lim (X509.parseAll lim anchors) bag now signer) ∧
        (X509.buildChain lim (X509.parseAll lim anchors) bag now signer).status = .trusted := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, c, hc, ht⟩ := summary_valid v hval
  obtain ⟨reps, cx, hcov, rfl, hlim, hnow, hanc, -⟩ := verifySignatures_reports h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  refine ⟨h1, h3, h4, h5, h6, h7, ?_, ?_⟩
  · revert h2
    generalize hcv : (verdictOf cx r).coverage = cv
    intro h2
    cases cv with
    | ok k n ch =>
      obtain ⟨cov, hres, rfl, rfl, rfl⟩ := verdictOf_coverage hcv
      exact ⟨reps, r, cov, hcov, hr, hres, rfl⟩
    | bad _ => cases h2
    | notChecked => cases h2
  · obtain ⟨bag, signer, rfl⟩ := verdictOf_chain hc ht
    rw [hlim, hnow, hanc] at hc ht
    exact ⟨bag, signer, hc, ht⟩

/-- The trailer changes and the bytes after the covered prefix of a verdict are its report's. -/
theorem verdictOf_extras {cx : Ctx} {r : SigReport} {cov : Coverage.Coverage}
    (h : r.result = .ok cov) :
    (verdictOf cx r).trailerChanges = cov.trailer ∧ (verdictOf cx r).trailing = cov.trailing := by
  unfold verdictOf
  simp only [h, and_self]

/-- The ByteRange of a verdict with an established coverage is the report's range. -/
theorem verdictOf_range {cx : Ctx} {r : SigReport} {cov : Coverage.Coverage}
    (h : r.result = .ok cov) :
    (verdictOf cx r).byteRange = .ok cov.range.1 cov.range.2.1 cov.range.2.2 := by
  unfold verdictOf
  simp only [h]

/-- **"Covers the whole document", end to end** (tasks 14.19, 14.20). A verdict of a file
whose summary is `validWhole` has a ByteRange `[0 a b c]` such that: the file loads as the chain
`revs` and opens strictly as the displayed document `d`; the covered prefix `bytes[0, b + c)`
loads as **the same chain** `revs` and opens strictly as the signed document `dP` with the same
cross-reference section; `d` and `dP` have the same `/Root` (the same catalog), `/Encrypt` and
`/Info`, the same objects reachable from the catalog, and every fetch of every object agrees;
and **every byte from `b + c` to the end of the file is whitespace** — the file ends at the
covered prefix. -/
theorem verifySignatures_whole {lim : Limits} {bytes : ByteArray} {anchors : List ByteArray}
    {now : Time} {vs : List SigVerdict} {v : SigVerdict}
    (h : verifySignatures lim bytes anchors now = .ok vs) (hv : v ∈ vs)
    (hw : v.summary = .validWhole) :
    ∃ revs d dP a b c, Xref.Chain.loadChain lim bytes = .ok revs ∧
      Open.strictOpen lim bytes = .ok d ∧ v.byteRange = .ok a b c ∧ b + c ≤ bytes.size ∧
      Xref.Chain.loadChain lim (bytes.extract 0 (b + c)) = .ok revs ∧
      Open.strictOpen lim (bytes.extract 0 (b + c)) = .ok dP ∧ d.xref = dP.xref ∧
      d.trailer.root? = dP.trailer.root? ∧
      (∀ k, Coverage.trailerValue d.trailer k = Coverage.trailerValue dP.trailer k) ∧
      (∀ n g, Spec.SigCoverage.Reach d lim n g ↔ Spec.SigCoverage.Reach dP lim n g) ∧
      (∀ n g, (d.getObject lim n g).toOption = (dP.getObject lim n g).toOption) ∧
      ∀ j (hj : j < bytes.size), b + c ≤ j → Lex.isWhite bytes[j] = true := by
  obtain ⟨n, hcov, htr, htl⟩ := summary_whole_exact v hw
  obtain ⟨reps, cx, hrep, rfl, -, -, -, -⟩ := verifySignatures_reports h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  obtain ⟨cov, hres, hk, hn, hch⟩ := verdictOf_coverage hcov
  obtain ⟨htr', htl'⟩ := verdictOf_extras (cx := cx) hres
  rw [htr'] at htr
  rw [htl'] at htl
  obtain ⟨revs, d, dP, a, b, c, hl, hd, hrange, hle, hlP, hdP, hx, hroot, hval, hreach, hget,
    hws⟩ := Spec.SigCoverage.verifyCoverage_whole hrep hr hres (by rw [hk, hn]) hch htr htl
  refine ⟨revs, d, dP, a, b, c, hl, hd, ?_, hle, hlP, hdP, hx, hroot, hval, hreach, hget, hws⟩
  rw [verdictOf_range hres, hrange]

/-! ## Checks -/

#guard coveredBytes "0123456789".toUTF8 3 6 4 == Coverage.covered "0123456789".toUTF8 3 6 4
#guard (coveredBytes "0123456789".toUTF8 3 6 4).toList == "0126789".toUTF8.toList
#guard (rangeDigests "0123456789".toUTF8 3 6 4 .sha256).data ==
  (Crypt.Sha2.sha256 (Coverage.covered "0123456789".toUTF8 3 6 4)).data
#guard (rangeDigests "0123456789".toUTF8 3 6 4 .sha1).data ==
  (Crypt.Sha1.sha1 "0126789".toUTF8).data
#guard contentsAt "<< /Contents <ab12> >>".toUTF8 13 19 == some ⟨#[0xab, 0x12]⟩
#guard contentsAt "<< /Contents <ab12> >>".toUTF8 13 18 == none
#guard contentsAt "<< /Contents (ab) >>".toUTF8 13 17 == none
#guard rsaBits 65537 == 17 && rsaBits (2 ^ 2047 + 1) == 2048 && rsaBits (2 ^ 1023 + 1) == 1024

/-- A verdict with every check passing, for the summary checks below. -/
private def okVerdict : SigVerdict :=
  { fieldName := none, page := none, subFilter := some "adbe.pkcs7.detached",
    byteRange := .ok 10 20 30, coverage := .ok 1 1 [], cms := .ok, digest := .ok,
    signature := .ok, ess := .absent, keyMatch := .same,
    chain := some ⟨.trusted, .ok, []⟩, revocation := .notChecked, signingTime := none,
    dictTime := none, signer := none, warnings := [], trailerChanges := [], trailing := 0 }

#guard okVerdict.summary.text == "valid, covers the whole document"
#guard { okVerdict with coverage := .ok 1 2 [(3, .changed), (8, .added)] }.summary.text ==
  "valid, 2 objects changed after signing"
#guard { okVerdict with coverage := .ok 1 2 [] }.summary.text ==
  "valid, later revisions change no objects"
#guard { okVerdict with keyMatch := .different }.summary.text ==
  "invalid: the signer certificate's key is not the key the signature was checked with"
#guard { okVerdict with digest := .mismatch }.summary.text ==
  "invalid: digest mismatch: the signed bytes were changed after signing"
#guard { okVerdict with chain := some ⟨.expired, .expiredAt 0, []⟩ }.summary.text ==
  "signer not trusted: certificate 0 has expired"
#guard { okVerdict with signature := .unsupported "x" }.summary.text == "unsupported: signature: x"
-- invalid wins over unsupported, warnings never change the summary
#guard { okVerdict with signature := .unsupported "x", digest := .mismatch }.summary.isValid == false
#guard { okVerdict with warnings := [.sha1Digest, .weakRsaKey 0 1024] }.summary.isValid
#guard { okVerdict with chain := none }.summary.text == "signer not trusted: no signer certificate"
/-- A `/Root` swap, for the checks below. -/
private def rootSwap : TrailerChange :=
  { key := .root, signed := some (.ref 1 0), now := some (.ref 11 0) }

/-- A verdict with another coverage, for the checks below. -/
private def SigVerdict.withCoverage (v : SigVerdict) (c : CoverageStatus) : SigVerdict :=
  { v with coverage := c }

/-- A new `/Info`, for the checks below. -/
private def newInfo : TrailerChange := { key := .info, signed := none, now := some (.ref 7 0) }

-- task 14.19: a trailer change is never "no objects changed"
#guard { okVerdict with coverage := .ok 1 2 [], trailerChanges := [rootSwap] }.summary.text ==
  "valid, trailer /Root changed after signing"
#guard ({ okVerdict with trailerChanges := [rootSwap, newInfo] } |>.withCoverage
    (.ok 1 2 [(3, .changed)])).summary.text ==
  "valid, trailer /Root, /Info and 1 object changed after signing"
-- task 14.20: bytes after the covered prefix are never "covers the whole document"
#guard { okVerdict with trailing := 215 }.summary.text ==
  "valid, but 215 bytes after the signed revision are not displayed"
#guard { okVerdict with trailing := 215 }.summary.isValid
#guard { okVerdict with coverage := .ok 1 2 [(3, .changed)], trailing := 215 }.summary.text ==
  "valid, 1 object changed after signing"

end SafePdf.Core.Sig.Verify
