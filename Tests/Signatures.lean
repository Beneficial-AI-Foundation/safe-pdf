import SafePdf.Api

/-!
# The signature verdict (task 14.8)

Plan.md §6 Phase 14 ("Pure verdict in `Api`"), M14 (1)–(2): `SafePdf.Api.verifySignatures`
over really signed PDFs. Fixtures: `Tests/fixtures-sig-verify/` (`generate.py`: OpenSSL-signed,
stdlib Python; see its docstring for each file) and, for the structural refusals, a few of
`Tests/fixtures-sig/` (task 14.7, dummy `/Contents`).

Every case runs at the fixed time 2026-12-05 12:00:00Z with the given anchors and checks the
summary text and the parts that justify it (ByteRange, coverage, digest, signature, key
match, chain status, warnings, field name, page). Every verdict must also say revocation was
not checked. The limit cases check that `Limits` bound the walk, the chain and the DER sizes
with verdicts, not errors.
-/

namespace SafePdf.Tests.Signatures

open SafePdf SafePdf.Api
open SafePdf.Core.Sig.Verify (DigestStatus SignatureStatus KeyMatch CmsStatus CoverageStatus
  Warning Revocation)
open SafePdf.Core.Sig.Coverage (ChangeKind)
open SafePdf.Core.Sig.X509 (ChainStatus)

/-- Fixture directory. -/
def dir : System.FilePath := "Tests" / "fixtures-sig-verify"

/-- The fixed time of the tests: 2026-12-05 12:00:00Z. -/
def now : Time := Core.Sig.X509.Time.ofUnix 1796472000

/-- The chain status of a verdict (`none`: no chain). -/
def chainStatus (v : SigVerdict) : Option ChainStatus := v.chain.map (·.status)

/-- The coverage of a verdict as `(covered, sections, changes)`. -/
def coverageOf (v : SigVerdict) : Option (Nat × Nat × List (Nat × ChangeKind)) :=
  match v.coverage with
  | .ok k n ch => some (k, n, ch)
  | _ => none

/-- A test case: file, anchors (fixture file names), limits, and the checks on the single
verdict. -/
structure Case where
  /-- Fixture path. -/
  file : System.FilePath
  /-- Anchor certificate files. -/
  anchors : List String := ["root.der"]
  /-- Limits. -/
  limits : Limits := {}
  /-- The expected summary text. -/
  summary : String
  /-- Further checks on the verdict (name, check pairs). -/
  checks : List (String × (SigVerdict → Bool)) := []

/-- Checks shared by the valid RSA-style fixtures. -/
def validChecks : List (String × (SigVerdict → Bool)) :=
  [ ("byteRange ok", fun v => v.byteRange.isOk),
    ("cms ok", fun v => v.cms == .ok),
    ("signature ok", fun v => v.signature == .ok),
    ("key same", fun v => v.keyMatch == .same),
    ("chain trusted", fun v => chainStatus v == some .trusted),
    ("field Sig1", fun v => v.fieldText == some "Sig1"),
    ("page 0", fun v => v.page == some 0),
    ("dict time", fun v => v.dictTime.isSome) ]

/-- The cases. -/
def cases : List Case :=
  [ { file := dir / "rsa.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++
        [ ("digest ok", fun v => v.digest == .ok), ("coverage 1 1 []", fun v =>
            coverageOf v == some (1, 1, [])),
          ("no warnings", fun v => v.warnings.isEmpty),
          ("signing time claimed", fun v => v.signingTime.isSome),
          ("signer subject", fun v =>
            ((v.signer.getD "").splitOn "CN=safe-pdf verify test rsa").length == 2),
          ("subfilter", fun v => v.subFilter == some "adbe.pkcs7.detached"),
          ("no trailer change, nothing after the prefix", fun v =>
            v.trailerChanges.isEmpty && v.trailing == 0) ] },
    { file := dir / "ecdsa.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++ [("digest ok", fun v => v.digest == .ok)] },
    { file := dir / "cades.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++ [("ess ok", fun v => v.ess == .ok),
        ("subfilter", fun v => v.subFilter == some "ETSI.CAdES.detached")] },
    { file := dir / "noattr.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++ [("digest in signature", fun v => v.digest == .inSignature),
        ("no signing time", fun v => v.signingTime.isNone)] },
    { file := dir / "annotated.pdf", summary := "valid, 2 objects changed after signing",
      checks := validChecks ++ [("coverage 1 of 2, page changed, annot added", fun v =>
        coverageOf v == some (1, 2, [(3, .changed), (8, .added)])),
        ("no trailer change", fun v => v.trailerChanges.isEmpty)] },
    { file := dir / "tampered.pdf",
      summary := "invalid: digest mismatch: the signed bytes were changed after signing",
      checks := [("digest mismatch", fun v => v.digest == .mismatch),
        ("byteRange ok", fun v => v.byteRange.isOk)] },
    { file := dir / "rsa.pdf", anchors := ["other-root.der"],
      summary := "signer not trusted: no issuer found for certificate 0 (not issued by a trust anchor)",
      checks := [("incomplete", fun v => chainStatus v == some .incomplete),
        ("signature ok", fun v => v.signature == .ok)] },
    { file := dir / "rsa.pdf", anchors := [],
      summary := "signer not trusted: no issuer found for certificate 0 (not issued by a trust anchor)" },
    { file := dir / "expired.pdf", summary := "signer not trusted: certificate 0 has expired",
      checks := [("expired", fun v => chainStatus v == some .expired),
        ("digest ok", fun v => v.digest == .ok), ("signature ok", fun v => v.signature == .ok)] },
    { file := dir / "sha1.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++ [("weak warnings", fun v =>
        v.warnings == [.sha1Digest, .sha1Certificate 0, .weakRsaKey 0 1024]),
        ("subfilter", fun v => v.subFilter == some "adbe.pkcs7.sha1")] },
    { file := dir / "x509-sha1.pdf", summary := "valid, covers the whole document",
      checks := validChecks ++ [("sha1 warning", fun v => v.warnings == [.sha1Digest]),
        ("digest in signature", fun v => v.digest == .inSignature)] },
    { file := dir / "rfc3161.pdf",
      summary := "unsupported: SubFilter ETSI.RFC3161 is not supported",
      checks := [("byteRange ok", fun v => v.byteRange.isOk),
        ("coverage ok", fun v => v.coverage.isOk)] },
    -- structural refusals (task 14.7 fixtures, dummy /Contents)
    { file := "Tests" / "fixtures-sig" / "gap-shift.pdf",
      summary := "invalid: ByteRange: gap-not-contents",
      checks := [("coverage not checked", fun v => match v.coverage with
        | .notChecked => true | _ => false), ("cms not checked", fun v => v.cms == .notChecked)] },
    { file := "Tests" / "fixtures-sig" / "appended-mid.pdf",
      summary := "invalid: the signed bytes are not a complete revision (not-revision-end)",
      checks := [("byteRange ok", fun v => v.byteRange.isOk)] },
    { file := "Tests" / "fixtures-sig" / "signed.pdf",
      summary := "invalid: the signature is not DER (SafePdf.Core.Der.DerError.nonMinimalLength 1)" },
    -- limits: verdicts, not errors
    { file := dir / "rsa.pdf", limits := { maxCertChain := 1 },
      summary := "signer not trusted: the chain is longer than 1 certificates",
      checks := [("unsupported chain", fun v => chainStatus v == some .unsupported)] },
    { file := dir / "rsa.pdf", limits := { maxDerBytes := 256 },
      summary := "unsupported: the signature is not DER (SafePdf.Core.Der.DerError.tooLarge 0)" } ]

/-- Run one case. -/
def runOne (c : Case) : IO Nat := do
  let bytes ← IO.FS.readBinFile c.file
  let mut anchors : Array ByteArray := #[]
  for a in c.anchors do
    anchors := anchors.push (← IO.FS.readBinFile (dir / a))
  let label := s!"{c.file.fileName.getD ""} [{", ".intercalate c.anchors}]"
  let t0 ← IO.monoMsNow
  let res := verifySignatures bytes anchors.toList now c.limits
  match res with
  | .error e =>
    IO.println s!"FAIL signatures {label}: {e}"
    return 1
  | .ok [v] =>
    let t1 ← IO.monoMsNow
    let bad := c.checks.filter (fun (_, f) => !f v) |>.map (·.1)
    let bad := if v.summary.text == c.summary then bad else bad ++ ["summary"]
    let bad := if v.revocation == .notChecked && v.notes.contains "revocation not checked" &&
      v.headline.endsWith "; revocation not checked" then bad else bad ++ ["revocation"]
    if bad.isEmpty then
      IO.println s!"ok   signatures {label}: {v.summary.text} ({t1 - t0} ms)"
      return 0
    else
      IO.println s!"FAIL signatures {label}: {v.summary.text}; failed checks {bad}; notes {v.notes}"
      return 1
  | .ok vs =>
    IO.println s!"FAIL signatures {label}: expected one verdict, got {vs.length}"
    return 1

/-- The field walk is bounded by `maxSigNodes`: with 0, no field is visited. -/
def runFieldLimit : IO Nat := do
  let bytes ← IO.FS.readBinFile (dir / "rsa.pdf")
  match verifySignatures bytes [] now { maxSigNodes := 0 } with
  | .ok [] => IO.println "ok   signatures field limit: no verdicts"; return 0
  | _ => IO.println "FAIL signatures field limit"; return 1

/-- Trailing whitespace after the final `%%EOF` (task 14.20): still "covers the whole
document" (the file ends at the covered prefix up to whitespace). -/
def runTrailingWhitespace : IO Nat := do
  let bytes ← IO.FS.readBinFile (dir / "rsa.pdf")
  let anchor ← IO.FS.readBinFile (dir / "root.der")
  match verifySignatures (bytes ++ " \r\n\n\t ".toUTF8) [anchor] now with
  | .ok [v] =>
    if v.summary.text == "valid, covers the whole document" && v.trailing == 0 then
      IO.println s!"ok   signatures trailing whitespace: {v.summary.text}"; return 0
    else
      IO.println s!"FAIL signatures trailing whitespace: {v.summary.text}, trailing {v.trailing}"
      return 1
  | .ok vs => IO.println s!"FAIL signatures trailing whitespace: {vs.length} verdicts"; return 1
  | .error e => IO.println s!"FAIL signatures trailing whitespace: {e}"; return 1

/-- **Suite entry point**: the number of failures. -/
def run : IO Nat := do
  let mut fails := 0
  for c in cases do
    fails := fails + (← runOne c)
  fails := fails + (← runFieldLimit)
  fails := fails + (← runTrailingWhitespace)
  return fails

end SafePdf.Tests.Signatures
