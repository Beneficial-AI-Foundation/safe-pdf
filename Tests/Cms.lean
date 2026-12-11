import SafePdf.Core.Sig.Cms

/-!
# CMS `SignedData` verification (task 14.6; Plan.md §6 Phase 14)

Runs `Core.Sig.Cms` on the fixtures of `Tests/fixtures-cms/` (made by `generate.py` with
OpenSSL 3.5 and throwaway keys; `content.bin` stands for the ByteRange bytes):

* **positive**: RSA PKCS#1 v1.5 (SHA-256, SHA-512; with and without signed attributes; signer
  by issuerAndSerialNumber and by subjectKeyIdentifier), ECDSA P-256/SHA-256 and P-384/SHA-384,
  CAdES-BES with ESS signing-certificate-v2 (RSA and EC), RSASSA-PSS (SHA-256 salt 32 with
  signed attributes, SHA-384 salt 48 without), legacy `adbe.pkcs7.sha1` (smime, and cms
  without attributes) and `adbe.x509.rsa_sha1` (SHA-1 and SHA-256) — each must be `valid`,
  also with `/Contents`-style zero padding;
* **negative**: digest mismatch (changed ByteRange bytes) for every signature kind, a modified
  signed attribute, a bag certificate with the signer's issuer and serial but another key, no
  matching certificate, an unknown signature algorithm OID, an unsupported digest (SHA3-384),
  two SignerInfos, trailing garbage after the DER (directly and after zero padding),
  truncation, an ESS hash mismatch (same key, issuer and serial; other validity), CAdES
  without ESS or signed attributes, eContent in a detached signature, the wrong entry point;
* **algorithm spelling** (patched at run time): `sha256WithRSAEncryption` instead of
  `rsaEncryption` verifies; `sha512WithRSAEncryption` with a SHA-256 digestAlgorithm is
  unsupported;
* **mutation sweep**: every single-bit flip inside the SignerInfo of two fixtures (RSA with
  attributes, CAdES) is refused or not `valid`.
-/

namespace SafePdf.Tests.Cms

open SafePdf
open SafePdf.Core.Sig.Cms

/-- The fixtures' directory. -/
def dir : System.FilePath := "Tests" / "fixtures-cms"

/-- Reports a failed check; 1 on failure. -/
def check (what : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL cms: {what}"
  return 1

/-- The default limits. -/
def lim : Limits := {}

/-- A fixture's bytes. -/
def load (name : String) : IO ByteArray := IO.FS.readBinFile (dir / name)

/-- `n` zero bytes appended (the `/Contents` padding). -/
def pad (b : ByteArray) (n : Nat) : ByteArray := b ++ ⟨Array.replicate n 0⟩

/-- A short description of an outcome. -/
def describe : Except CmsError CmsResult → String
  | .error e => s!"error {repr e}"
  | .ok r => s!"digest {repr r.digest}, signature {repr r.signature}, ess {repr r.ess}"

/-- Whether the outcome is a `valid` result. -/
def isValid : Except CmsError CmsResult → Bool
  | .ok r => r.valid
  | .error _ => false

/-- The result, if any. -/
def resultOf : Except CmsError CmsResult → Option CmsResult
  | .ok r => some r
  | .error _ => none

/-- Whether the outcome is an error satisfying `p`. -/
def errIs (p : CmsError → Bool) : Except CmsError CmsResult → Bool
  | .error e => p e
  | .ok _ => false

/-- The signature reason of an unsupported or invalid signature (empty otherwise). -/
def sigReason : SigCheck → String
  | .ok => ""
  | .invalid w => w
  | .unsupported w => w

/-- The byte span of the (single) SignerInfo of a CMS fixture. -/
def signerSpan (b : ByteArray) : Option (Nat × Nat) :=
  match parseContents lim b with
  | .ok root =>
    match signedDataOf b root with
    | some sd => match signerInfosOf sd with
      | [si] => some (si.start, si.stop)
      | _ => none
    | none => none
  | .error _ => none

/-- Flips every bit of `[a, e)` in turn; returns the number of flips that still verify as
`valid` (must be 0) and the number tried. -/
def sweep (sf : SubFilter) (b covered : ByteArray) (a e : Nat) : Nat × Nat := Id.run do
  let mut bad := 0
  let mut n := 0
  for i in [a:e] do
    for k in [0:8] do
      let m : ByteArray := ⟨b.data.modify i fun x => x ^^^ (1 <<< k.toUInt8)⟩
      n := n + 1
      if isValid (verifyCms lim sf m covered) then bad := bad + 1
  return (bad, n)

/-- `b` with the last byte of the last occurrence of `pat` replaced by `x` (`b` if absent). -/
def patchLast (b pat : ByteArray) (x : UInt8) : ByteArray := Id.run do
  let mut at? : Option Nat := none
  for i in [0:b.size + 1 - pat.size] do
    if bytesEq (b.extract i (i + pat.size)) pat then at? := some i
  match at? with
  | some i => return ⟨b.data.modify (i + pat.size - 1) fun _ => x⟩
  | none => return b

/-- Median wall time in ms of `act` over `reps` runs. -/
def timeMs (reps : Nat) (act : Nat → IO Bool) : IO (Float × Bool) := do
  let mut ts : Array Nat := #[]
  let mut ok := true
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let r ← act i
    let t1 ← IO.monoNanosNow
    ok := ok && r
    ts := ts.push (t1 - t0)
  let sorted := ts.qsort (· < ·)
  return ((sorted.getD (reps / 2) 0).toFloat / 1e6, ok)

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  let content ← load "content.bin"
  let changed : ByteArray := ⟨content.data.modify 100 (· ^^^ 1)⟩
  let rsaCrt ← load "rsa.crt.der"
  let ecCrt ← load "ec256.crt.der"
  -- Positive cases: (file, SubFilter, signed attributes?, ESS expected ok?).
  let positives : List (String × SubFilter × Bool × Bool) := [
    ("rsa-sha256-attrs", .pkcs7Detached, true, false),
    ("rsa-sha256-noattr", .pkcs7Detached, false, false),
    ("rsa-sha512-attrs", .pkcs7Detached, true, false),
    ("rsa-ski", .pkcs7Detached, true, false),
    ("ec256-sha256-attrs", .pkcs7Detached, true, false),
    ("ec384-sha384-noattr", .pkcs7Detached, false, false),
    ("cades-rsa", .cadesDetached, true, true),
    ("cades-rsa", .pkcs7Detached, true, true),
    ("cades-ec", .cadesDetached, true, true),
    ("pss-sha256", .pkcs7Detached, true, false),
    ("pss-sha384-noattr", .pkcs7Detached, false, false),
    ("sha1-legacy", .pkcs7Sha1, true, false),
    ("sha1-legacy-noattr", .pkcs7Sha1, false, false)]
  let mut nPos := 0
  for (name, sf, attrs, ess) in positives do
    let b ← load (name ++ ".der")
    let r := verifyCms lim sf b content
    f := f + (← check s!"{name} as {sf.name}: valid (got {describe r})" (isValid r))
    f := f + (← check s!"{name} as {sf.name}: padded with zeros still valid"
      (isValid (verifyCms lim sf (pad b 4096) content)))
    match resultOf r with
    | some res =>
      f := f + (← check s!"{name}: signed attributes {attrs}" (res.signedAttrs == attrs))
      f := f + (← check s!"{name}: digest {if attrs then "ok" else "inSignature"}"
        (res.digest == if attrs then .ok else .inSignature))
      f := f + (← check s!"{name}: ESS {if ess then "ok" else "absent"}"
        (res.ess == if ess then .ok else .absent))
      f := f + (← check s!"{name}: signing time present iff signed attributes"
        (res.signingTime.isSome == attrs))
      f := f + (← check s!"{name}: one certificate in the bag equal to the signer's"
        (res.certs.length == 1 && res.certs.all (bytesEq · res.signerCert)))
      f := f + (← check s!"{name}: digestWeak iff SHA-1"
        (res.digestWeak == (sf == .pkcs7Sha1)))
    | none => pure ()
    -- Digest mismatch: the same signature over changed ByteRange bytes.
    let rc := verifyCms lim sf b changed
    f := f + (← check s!"{name} over changed bytes: not valid (got {describe rc})" !(isValid rc))
    match resultOf rc with
    | some res =>
      f := f + (← check s!"{name} over changed bytes: digest mismatch or signature invalid"
        (if attrs then res.digest == .mismatch else
          (res.digest == .inSignature || res.digest == .mismatch) &&
            (match res.signature with | .invalid _ => true | _ => sf == .pkcs7Sha1)))
      if sf == .pkcs7Sha1 then
        f := f + (← check s!"{name} over changed bytes: digest mismatch" (res.digest == .mismatch))
    | none => f := f + (← check s!"{name} over changed bytes: a result" false)
    nPos := nPos + 1
  -- Field spot checks.
  let rsaAttrs ← load "rsa-sha256-attrs.der"
  match resultOf (verifyCms lim .pkcs7Detached rsaAttrs content) with
  | some r =>
    f := f + (← check "rsa-sha256-attrs: signer certificate is rsa.crt.der"
      (bytesEq r.signerCert rsaCrt))
    f := f + (← check "rsa-sha256-attrs: signerKey is a span of the signer certificate"
      (0 < r.signerKey.size && (List.range (rsaCrt.size + 1 - r.signerKey.size)).any fun i =>
        bytesEq (rsaCrt.extract i (i + r.signerKey.size)) r.signerKey))
    f := f + (← check "rsa-sha256-attrs: version 1, SHA-256, no CRLs"
      (r.version == 1 && r.digestAlg == some "SHA-256" && !r.crls))
    f := f + (← check s!"rsa-sha256-attrs: signing time is a 13-character UTCTime \
      ({repr r.signingTime})"
      (match r.signingTime with | some t => !t.generalized && t.text.length == 13 | none => false))
  | none => f := f + (← check "rsa-sha256-attrs: a result" false)
  match resultOf (verifyCms lim .pkcs7Detached (← load "rsa-ski.der") content) with
  | some r => f := f + (← check "rsa-ski: version 3" (r.version == 3))
  | none => pure ()
  -- signatureAlgorithm spelled sha256WithRSAEncryption (accepted) or with another hash (refused).
  let rsaEncTlv := bs [0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]
  let r := verifyCms lim .pkcs7Detached (patchLast rsaAttrs rsaEncTlv 0x0b) content
  f := f + (← check s!"sha256WithRSAEncryption: valid (got {describe r})" (isValid r))
  let r := verifyCms lim .pkcs7Detached (patchLast rsaAttrs rsaEncTlv 0x0d) content
  f := f + (← check s!"sha512WithRSAEncryption with a SHA-256 digestAlgorithm: unsupported \
    (got {describe r})"
    ((resultOf r).any fun r => r.digest == .ok &&
      sigReason r.signature == "signature hash differs from the digestAlgorithm" &&
      match r.signature with | .unsupported _ => true | _ => false))
  -- Profiles.
  let noattr ← load "rsa-sha256-noattr.der"
  let sha1 ← load "sha1-legacy.der"
  f := f + (← check "CAdES without signed attributes: profile error"
    (errIs (fun | .profile _ => true | _ => false) (verifyCms lim .cadesDetached noattr content)))
  f := f + (← check "CAdES without ESS: profile error"
    (errIs (fun | .profile _ => true | _ => false)
      (verifyCms lim .cadesDetached rsaAttrs content)))
  f := f + (← check "eContent under adbe.pkcs7.detached: profile error"
    (errIs (fun | .profile _ => true | _ => false) (verifyCms lim .pkcs7Detached sha1 content)))
  f := f + (← check "detached signature under adbe.pkcs7.sha1: profile error"
    (errIs (fun | .profile _ => true | _ => false) (verifyCms lim .pkcs7Sha1 rsaAttrs content)))
  -- adbe.x509.rsa_sha1.
  for (md, name) in [("SHA-1", "x509-rsa-sha1"), ("SHA-256", "x509-rsa-sha256")] do
    let b ← load (name ++ ".der")
    let r := verify lim .x509RsaSha1 b [rsaCrt] content
    f := f + (← check s!"{name}: valid (got {describe r})" (isValid r))
    f := f + (← check s!"{name}: padded still valid"
      (isValid (verify lim .x509RsaSha1 (pad b 1000) [rsaCrt] content)))
    f := f + (← check s!"{name}: digest {md}"
      ((resultOf r).any fun r => r.digestAlg == some md && r.digestWeak == (md == "SHA-1")))
    let rc := verify lim .x509RsaSha1 b [rsaCrt] changed
    f := f + (← check s!"{name} over changed bytes: invalid (got {describe rc})"
      ((resultOf rc).any fun r => match r.signature with | .invalid _ => true | _ => false))
    f := f + (← check s!"{name} with an EC certificate: unsupported"
      ((resultOf (verify lim .x509RsaSha1 b [ecCrt] content)).any fun r =>
        match r.signature with | .unsupported _ => true | _ => false))
    f := f + (← check s!"{name} without /Cert: signerNotFound"
      (errIs (fun | .signerNotFound => true | _ => false) (verify lim .x509RsaSha1 b [] content)))
    f := f + (← check s!"{name} through verifyCms: notSignedData"
      (errIs (fun | .notSignedData => true | _ => false) (verifyCms lim .pkcs7Detached b content)))
  f := f + (← check "verifyCms refuses adbe.x509.rsa_sha1"
    (errIs (fun | .profile _ => true | _ => false) (verifyCms lim .x509RsaSha1 rsaAttrs content)))
  -- Negative fixtures.
  let neg (name : String) (sf : SubFilter := .pkcs7Detached) : IO (Except CmsError CmsResult) :=
    return verifyCms lim sf (← load (name ++ ".der")) content
  let r ← neg "modified-attr"
  f := f + (← check s!"modified-attr: digest ok, signature invalid (got {describe r})"
    ((resultOf r).any fun r => r.digest == .ok &&
      match r.signature with | .invalid _ => true | _ => false))
  let r ← neg "wrong-cert"
  f := f + (← check s!"wrong-cert: signature invalid (got {describe r})"
    ((resultOf r).any fun r => match r.signature with | .invalid _ => true | _ => false))
  let r ← neg "missing-cert"
  f := f + (← check s!"missing-cert: signerNotFound (got {describe r})"
    (errIs (fun | .signerNotFound => true | _ => false) r))
  let r ← neg "unknown-sigalg"
  f := f + (← check s!"unknown-sigalg: unsupported, naming the OID (got {describe r})"
    ((resultOf r).any fun r => !r.valid &&
      match r.signature with
      | .unsupported w => w == "unknown signature algorithm 1.2.840.113549.1.1.99"
      | _ => false))
  let r ← neg "unknown-digest"
  f := f + (← check s!"unknown-digest: digest and signature unsupported (got {describe r})"
    ((resultOf r).any fun r => !r.valid && r.digestAlg.isNone &&
      (match r.digest with | .unsupported _ => true | _ => false) &&
      (match r.signature with | .unsupported _ => true | _ => false)))
  let r ← neg "two-signers"
  f := f + (← check s!"two-signers: multipleSigners 2 (got {describe r})"
    (errIs (fun | .multipleSigners 2 => true | _ => false) r))
  let r ← neg "cades-ess-mismatch" .cadesDetached
  f := f + (← check s!"cades-ess-mismatch: signature ok, ESS mismatch, not valid \
    (got {describe r})"
    ((resultOf r).any fun r => !r.valid && r.signature == .ok &&
      match r.ess with | .mismatch _ => true | _ => false))
  -- Trailing bytes and truncation.
  f := f + (← check "trailing non-zero byte: trailing at the DER end"
    (errIs (fun | .trailing q => q == rsaAttrs.size | _ => false)
      (verifyCms lim .pkcs7Detached (rsaAttrs.push 1) content)))
  f := f + (← check "non-zero byte after zero padding: trailing at the DER end"
    (errIs (fun | .trailing q => q == rsaAttrs.size | _ => false)
      (verifyCms lim .pkcs7Detached ((pad rsaAttrs 100).push 0x20) content)))
  f := f + (← check "truncated /Contents: DER error"
    (errIs (fun | .der _ => true | _ => false)
      (verifyCms lim .pkcs7Detached (rsaAttrs.extract 0 (rsaAttrs.size - 1)) content)))
  f := f + (← check "empty /Contents: DER error"
    (errIs (fun | .der _ => true | _ => false) (verifyCms lim .pkcs7Detached .empty content)))
  -- SubFilter names.
  f := f + (← check "SubFilter names round-trip"
    (([SubFilter.pkcs7Detached, .cadesDetached, .pkcs7Sha1, .x509RsaSha1].all fun s =>
      SubFilter.ofName? s.name == some s) && (SubFilter.ofName? "adbe.pkcs7.s3").isNone))
  -- Mutation sweep over the SignerInfo.
  let cades ← load "cades-rsa.der"
  let mut swept := 0
  for (name, sf, b) in [("rsa-sha256-attrs", SubFilter.pkcs7Detached, rsaAttrs),
                        ("cades-rsa", .cadesDetached, cades)] do
    match signerSpan b with
    | some (a, e) =>
      let (bad, n) := sweep sf b content a e
      swept := swept + n
      f := f + (← check s!"{name}: {bad} of {n} SignerInfo bit flips still valid" (bad == 0))
    | none => f := f + (← check s!"{name}: SignerInfo located" false)
  -- Timings.
  let ec ← load "ec256-sha256-attrs.der"
  let (tRsa, okRsa) ← timeMs 21 fun i =>
    return isValid (verifyCms lim .cadesDetached (pad cades i) content)
  let (tEc, okEc) ← timeMs 21 fun i =>
    return isValid (verifyCms lim .pkcs7Detached (pad ec i) content)
  f := f + (← check "timing runs verify" (okRsa && okEc))
  IO.println s!"  cms: {nPos} positive cases (+ padded, + changed bytes), 2 x509.rsa_sha1, \
    {swept} SignerInfo bit flips; CAdES RSA-2048 {tRsa} ms, ECDSA P-256 {tEc} ms (median)"
  -- Task 14.17: a hostile signer key (16384-bit modulus, full-size exponent; 0.74 s per check
  -- before) is refused before any exponentiation, and a huge unknown OID is not rendered.
  let nH := 2 ^ 16384 - 1
  let (tH, okH) ← timeMs 5 fun _ =>
    return verifyWith (.rsa ⟨nH, nH - 2⟩ false) (.rsaPkcs1 .sha256) ⟨Array.replicate 32 7⟩
      ⟨Array.replicate 2048 1⟩ == .unsupported "RSA public exponent longer than 64 bits"
  f := f + (← check s!"full-size RSA exponent: unsupported ({tH} ms)" (okH && tH < 50.0))
  let mib := 1 <<< 20
  let oidBytes : ByteArray := ⟨#[0x2a] ++ Array.replicate (mib - 2) 0x81 ++ #[0x01]⟩
  let (tO, okO) ← timeMs 3 fun _ =>
    return arcsText oidBytes (.prim 0x06 0 0 mib) == s!"(an OID of {mib} bytes)"
  f := f + (← check s!"1 MiB OID described by its length ({tO} ms)" (okO && tO < 50.0))
  f := f + (← check "short OID rendered"
    (arcsText ⟨#[0x2a, 0x86, 0x48]⟩ (.prim 0x06 0 0 3) == "1.2.840"))
  return f

end SafePdf.Tests.Cms
