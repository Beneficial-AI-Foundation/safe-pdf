# Signature verification (Phase 14)

Status (2026-12-11): **built, milestone M14 not yet checked** (Plan.md §6 Phase 14). Tasks
14.1–14.13 and 14.15–14.20 are done; this document is task 14.14. What M14 (1) rests on until
real signed PDFs are added is said under [Known gaps](#known-gaps).

Scope: **verification only.** The project never signs documents (signing needs key custody,
a different threat model).

Words used below, as in [safety.md](safety.md): **proved** — a Lean theorem states it (named,
with its file; every theorem named here is in the axiom audit `scripts/axioms.lean`);
**vector-tested** — published or generated test vectors pass; **differential-tested** — the
same inputs give the same answer as other tools (`pdfsig`, OpenSSL, NSS); **fixture-tested** —
our own suites pin the verdict of each file.

## Trust model (task 14.11)

A signature is checked in three independent parts, and the viewers report each one:

1. **Integrity of what is signed**: the `/ByteRange` covers exactly the file minus the
   `/Contents` hole, the covered bytes are a byte prefix ending at a revision, and the digest
   over them matches the signed attributes (tasks 14.6, 14.7).
2. **The signature value**: RSA (PKCS#1 v1.5, PSS) or ECDSA over the signed attributes, with
   the signer certificate's public key (tasks 14.3, 14.4, 14.6).
3. **Trust in the signer**: a certificate chain from the signer to one of the *trust anchors*,
   valid at a given time (task 14.5).

Parts 1 and 2 need no trust decisions. Part 3 does, and it is where readers differ most.

### Anchors are data, never ambient state

The core never reads a certificate store, a directory, an environment variable or the clock
(S4: no ambient authority). The verdict function takes the anchors and the current time as
arguments (`verifySignatures bytes anchors now`, task 14.8); the confined worker receives
them in the request (task 14.9). Only the shells read anchor files and the clock, and they
pass the certificates on as DER bytes and the time as a number.

### Anchor sources (as built)

Every source is a certificate file the user names, or a folder of them the user names (task
14.22a), DER or PEM (a PEM file may hold several `CERTIFICATE` blocks; they are split into DER
in pure Lean, `Views.Signatures.certsOfFile`). Each file is read once through the capped read
(at most `Limits.maxDerBytes` = 4 MiB). A file that cannot be read is skipped and said so; a
certificate that does not parse is dropped by the verdict itself (`X509.parseAll`).

**Anchor folders** (`--anchor-dir=DIR`, inspector and Tk viewer, repeatable): the regular files
directly in DIR (not recursive; symbolic links followed) named `*.der`, `*.cer`, `*.crt` or
`*.pem`, the extension in any case; other files and sub-folders are ignored. They are read in
name order (byte order), after the `--anchor=FILE` files; the folders in command-line order.
Under Phase 17's effect layer the folder is a command-line read grant (`Op.cliGrant DIR
false`), listed by `Op.listDir` and each file read by `Op.readChild` of a plain file name under
that grant — `Effect.listDir_justified` and `Effect.readChild_justified`: in every reachable
trace the folder's grant was minted by the user (the command line), the name has no `/` and
is not `.` or `..` (so the file lies directly inside the folder), and the files-touched log
records the folder and each file read. No existing capability theorem changed.

**Bounded**: the whole anchor set (files and folders) is at most `Limits.maxSigAnchors` = 1024
certificates of `maxSigAnchorBytes` = 8 MiB in all (`Views.Signatures.loadAnchors`,
`AnchorSet.add_bounded`). Past the limit the first certificates in the order above are used, no
further file is read, and the shell says so (inspector: stderr; Tk viewer: stderr and a
"skipped:" line in Signature details…); the document is still verified.

| Shell | How anchors are given | The time |
|---|---|---|
| Inspector (`inspect --view signatures FILE`) | `--anchor=FILE`, repeatable; each a command-line read grant (`Op.cliGrant FILE false`, Phase 17); `--anchor-dir=DIR`, repeatable (above) | `SAFEPDF_NOW=SECONDS` (Unix seconds), **required** — unset, the view prints a message on stderr and nothing on stdout |
| Tk viewer | `--anchor=FILE` and `--anchor-dir=DIR`, repeatable, as the inspector; listed in Help → Files touched… | the wall clock, `Op.wallSeconds` (capability `clock`, interpreted only in `Shell/Run.lean`) |
| macOS app | File ▸ Trust Anchors… (an open panel: folders and files, several at once), File ▸ Clear Trust Anchors (forgets the folder); a folder is **remembered across launches** (a plain path in the defaults: the app is not sandboxed) and read again at launch and at every document open, by the `--anchor-dir` rule and limits (decided in Lean, `safepdf_anchor_names`, `safepdf_anchor_set_*`; task 14.22b); files are kept for the session only; each listing and read recorded in Files Touched | `Date()` as Unix seconds, passed through the C API as data |

On macOS a chosen anchor folder is remembered across launches (task 14.22b: its path in the
app's defaults, key `TrustAnchorFolders`; the app runs without App Sandbox, so no
security-scoped bookmark is needed) and is listed and read again at launch and at every document
open, so certificates added to it count; anchor files chosen one by one are kept for the session
only. The folder's filter, order and the limits are the inspector's (`Sigs.anchorOrder_names`:
the same rule as `anchorNames`; `Sigs.anchorSet_ok`: the set the app sends is within
`maxSigAnchors`/`maxSigAnchorBytes`). No shell reads a system store. Decision 14.11 planned a
user-set anchor *directory* and an opt-in export of the macOS Keychain. The directory is built
in all three shells (`--anchor-dir`, task 14.22a; the macOS folder, task 14.22b); the Keychain
export is not built (optional: the Plan says "and/or").

**No bundled list.** Whether to ship Adobe's Approved Trust List (AATL) and/or the EU Trusted
Lists (EUTL) is the human's decision (licensing, update cadence, size); it is open in the
ledger's Blocked list (recommendation: none for now). Until then a signature whose chain does
not reach a user-supplied anchor is reported as **"signer not trusted"** — never as invalid,
and never silently as valid.

### TLS roots are the wrong default

The system's TLS root store (the certificates browsers use for HTTPS) is **not** an
appropriate default for document signing: those roots vouch for domain names, not for people
or organisations signing documents, and many issue no document-signing certificates at all.
A reader that trusts them by default would mark arbitrary signatures from any web
certificate holder as trusted. The shells therefore never use the TLS store as anchors.

### What the verdict never claims

* **Revocation is not checked** (no OCSP/CRL fetching — the worker has no network; CRLs
  carried in the signature are ignored); every verdict says so.
* **The signing time is the signer's claim**: the signed-attribute signing time and the
  dictionary's `/M` are shown, marked unverified; no timestamp token is verified.
* **Name constraints and certificate policies are not processed.** A certificate that marks
  either extension critical is unusable (any unknown critical extension is), so the chain
  fails rather than passes; every verdict lists "not checked: name constraints, certificate
  policies, revocation".

## What is checked, and the limits

`Api.verifySignatures` (`SafePdf/Api.lean`, over `Core/Sig/Verify.lean`) runs per signature
field:

| Step | Module | What it decides |
|---|---|---|
| Strict open, field harvest | `Core/Sig/Coverage.lean` | the file must open on the strict path (else no verdict at all); signature fields from the catalog's `/AcroForm /Fields` through `/Kids` with inherited `/FT`/`/V` |
| ByteRange and coverage | `Core/Sig/Coverage.lean`, `Spec/SigCoverage.lean`, `Spec/PrefixStableRev.lean` | `/ByteRange` exactly `[0 a b c]`, the gap exactly the `/Contents` hex token of the signature object's own bytes; the covered prefix ends at `%%EOF`, opens strictly on its own and its chain is the oldest part of the file's chain: the signature covers revisions 0..i of n; the objects and trailer entries that differ afterwards, and the bytes after the covered end |
| CMS container | `Core/Sig/Cms.lean`, `Core/Der.lean` | `/Contents` read from the ByteRange gap (decryption cannot touch it); exactly one DER value, then only zero bytes; the SubFilter's profile; digest of the covered bytes (streamed, task 14.18) against `messageDigest`; the signature over the re-tagged signed attributes; ESS signing-certificate(-v2) |
| Key match | `Core/Sig/Verify.lean` | the key the CMS check used equals the key X.509 parses from the signer certificate |
| Chain | `Core/Sig/X509.lean` | a path from the signer through the certificate bag to an anchor, valid at `now` |

**Algorithms supported.**

* **SubFilters**: `adbe.pkcs7.detached`, `ETSI.CAdES.detached` (strict: signed attributes and
  an ESS signing-certificate attribute required), legacy `adbe.pkcs7.sha1` and
  `adbe.x509.rsa_sha1` (with `/Cert`). Any other (including the document timestamp
  `ETSI.RFC3161`) is "unsupported".
* **Digests**: SHA-256, SHA-384, SHA-512; SHA-1 for legacy signatures (`Core/Crypt/Sha1.lean`).
  The signature algorithm's hash must equal the digest algorithm.
* **RSA** (`Core/Crypt/Rsa.lean`): PKCS#1 v1.5, strict — the expected encoding is rebuilt from
  the expected digest and compared whole (the signature's padding is never parsed); only the
  DigestInfo with an explicit NULL parameter is accepted. RSASSA-PSS with explicit hash, MGF1
  hash and salt length, trailer `0xbc`. Keys: odd modulus of at most 16,384 bits; odd exponent
  with 3 ≤ e < n and **e < 2⁶⁴** (task 14.17; RFC 8017 allows larger, no real CA uses one).
* **ECDSA** (`Core/Crypt/Ecdsa.lean`): P-256 and P-384; uncompressed and compressed public
  keys (`0x00` and the hybrid forms refused); signatures in strict DER or fixed-width P1363;
  explicit curve parameters are "unsupported". All inputs are public, so nothing is
  constant-time.
* **X.509** (`Core/Sig/X509.lean`): basicConstraints, keyUsage and extendedKeyUsage, each at
  most once; any other critical extension makes the certificate unusable. Issuer and subject
  matched by DER byte equality; chain building is greedy (anchors first, then bag certificates
  that pass the issuer checks) without backtracking — it may report a chain incomplete, never
  invents one. Every certificate, the anchor included, must be valid at `now`; CA flag (v1/v2
  anchors without basicConstraints accepted), keyCertSign, pathLen. The signer needs
  digitalSignature or nonRepudiation, and an EKU that is absent, anyExtendedKeyUsage,
  emailProtection, documentSigning (RFC 9336), Adobe 1.2.840.113583.1.1.5 or Microsoft
  1.3.6.1.4.1.311.10.3.12.
* **CMS**: one SignerInfo (several signers are "unsupported" — never valid because one of
  them is); the signer certificate found by issuer and serial or by subjectKeyIdentifier,
  several matches refused; DER only (BER refused).

**Weak algorithms are warnings, never failures**: SHA-1 in the signature's digest, SHA-1 in a
certificate signature below the anchor, RSA keys under 2048 bits. The summary stays "valid"
and the warning is shown ("weak: the signature uses SHA-1", …).

**Limits** (`Limits`, `SafePdf/Core/Limits.lean`; exceeding one is "unsupported" or a refusal,
never a truncated pass):

| Limit | Default | Bounds |
|---|---|---|
| `maxDerBytes` | 4 MiB | a DER value (signature container, certificate, anchor file) |
| `maxDerDepth` | 64 | DER nesting |
| `maxCertChain` | 10 | certificates on a path (`buildChain_length`); also the `/Cert` array |
| `maxCertBag` | 32 | certificates carried in the signature — a larger bag is refused before any signature check (task 14.17) |
| `maxSigNodes`, `maxSigFieldDepth` | 1000, 32 | the signature-field walk |
| `maxSigAnchors`, `maxSigAnchorBytes` | 1024, 8 MiB | the anchors one `verifySigs` request may carry (worker; beyond them → "not verified") |

Chain building costs at most `maxCertChain · (anchors + maxCertBag)` signature checks, and
lengths are checked before numbers are built (serials ≤ 64 bytes, OIDs ≤ 586 bytes, RSA sizes
as above); a 256-certificate hostile bag that took about 150 s before task 14.17 is
refused in 0 ms, and the worst accepted case measured 691 ms (Decision 14.17).

**Not checked, by decision** (Decisions 14.1, 14.6): SET OF sort order (hashed as received),
string character sets and time field ranges beyond X.509's own checks, membership of the
digest algorithm in `digestAlgorithms`, RSASSA-PSS key parameter restrictions. A signature
dictionary inside an object stream has no locatable `/Contents` bytes: "invalid: ByteRange:
contents-unlocatable".

## What "covers the whole document" means (tasks 14.19, 14.20)

A valid signature covers revisions 0..i of the file; the verdict then compares the signed
document (the covered prefix, opened on its own) with the displayed one (the whole file) and
reports three kinds of difference:

* **Objects** added, changed or freed after signing (task 14.7): every object whose fetched
  value differs, after decryption.
* **Trailer entries** (task 14.19): `/Root` (which catalog, so which document, is displayed —
  an update can select a second document that was already inside the signed bytes without
  changing any object), `/Encrypt` (whether and how the file is decrypted) and `/Info` (the
  document properties), reported as `trailer /Root: 1 0 R → 11 0 R`. `/ID` is not reported: its
  second element is meant to change with every update, and its one effect on reading (the key
  of an encrypted file) already shows in the decrypted object values. `/Size`, `/Prev` and
  `/XRefStm` are structure, checked by the strict open.
* **Bytes after the signed revision** (task 14.20): the number of bytes from the end of the
  covered range to the end of the file, unless they are all whitespace. When the signature
  covers every revision this reader displays, such bytes belong to no displayed revision — for
  instance a complete update whose final `startxref` points back at the signed revision: this
  reader shows the signed document, but readers that scan the file for objects show the update.

The summaries, in order: **"valid, trailer /Root changed after signing"** (with the count of
changed objects, if any); **"valid, covers the whole document"** only when every revision is
covered, nothing changed and nothing but whitespace follows the signed bytes; **"valid, but N
bytes after the signed revision are not displayed"** when everything is covered and unchanged
but bytes follow; otherwise **"valid, N objects changed after signing"** ("later revisions
change no objects" when N = 0 — there are later revisions, but no object or trailer entry
differs). Proved (`Sig.Verify.verifySignatures_whole`): "covers the whole document" implies
that the signed prefix loads as the file's whole cross-reference chain, has the same catalog
reference, `/Encrypt` and `/Info`, the same objects reachable from the catalog with the same
values, and that the file ends at the signed bytes up to whitespace.
(`Spec.SigCoverage.reach_iff`: with no trailer change and no listed object reachable from the
catalog, the displayed object graph is the signed one.)

**Files without a verdict.** `verifySignatures` returns an error, not verdicts, when the file
does not open on the strict path (for instance data after the final `%%EOF`:
`sig-isa-no-xref.pdf`, `sig-br-trailing-junk.pdf` in `Tests/adversarial/`). Nothing about such
a file's signatures has been checked, and the viewers show it as **"not verified"** — never as
valid, invalid or unsigned — with the open error as the reason (tasks 14.10a, 14.10b). A
repaired file is never verified: its revision structure is not trustworthy.

## The status vocabulary (what the shells show)

Every text below is made by the core (`SigVerdict.summary`, `.headline`, `.notes` in
`Core/Sig/Verify.lean`) and carried unchanged to the shells (`WireVerdict.ofVerdict_summary`,
`ofVerdict_headline`, `ofVerdict_notes` in `Shell/Worker/Protocol.lean`), so the inspector,
the Tk viewer and the macOS app use the same words.

**Summaries** (the first that applies):

| Summary text | Meaning |
|---|---|
| `invalid: REASON` | a check failed: ByteRange flaw, the signed bytes are not a complete revision, malformed container or profile violation, digest mismatch, signature does not verify, ESS mismatch, a different key |
| `unsupported: REASON` | the signature could not be checked: unknown SubFilter, algorithm, key or encoding, several signers, a limit exceeded |
| `signer not trusted: REASON` | integrity and signature hold, the chain is not trusted, with the chain's reason (e.g. `no issuer found for certificate 0 (not issued by a trust anchor)`, `certificate 0 has expired`, `… extendedKeyUsage does not allow document signing`) |
| `valid, trailer /Root changed after signing` | (also `/Encrypt`, `/Info`, `and N objects`) — a valid, trusted signature, but the displayed document is selected or read differently |
| `valid, covers the whole document` | the only fully green state |
| `valid, but N bytes after the signed revision are not displayed` | everything displayed is signed; bytes follow that this reader does not display |
| `valid, N objects changed after signing` | `valid, later revisions change no objects` when N = 0 |

A certificate problem is never "invalid": the cryptography held, only trust failed.

**Headline**: the summary followed by `; revocation not checked` (`SigVerdict.headline`), e.g.
`valid, covers the whole document; revocation not checked`.

**Notes** every verdict carries (`SigVerdict.notes`): `revocation not checked`; `the signing
time is the signer's claim (not verified)` when a signing time or `/M` is present; `not
checked: name constraints, certificate policies, revocation`; then any weak-algorithm warning.
In the details panels the claimed signing time and `/M` are each marked "claimed by the signer,
not verified", and the check list ends with "revocation: not checked".

**No verdict**: `not verified (WHY)` — the file does not open strictly, the worker failed or
stalled past its deadline, or the anchors exceed the worker's limits.

### Tk bar and macOS badge

Both shells ask the worker and never verify in process; while the answer is pending they show
no verdict (the Tk bar is hidden, the macOS badge says "checking signatures…"), never a stale or
optimistic one; they show nothing for a document without signature fields,
and open a details panel with the same per-signature text: field and page, headline, signer,
claimed times (unverified), coverage statement with changes, trailer changes and undisplayed
bytes, each check with its reason, chain status, reason and path, "revocation: not checked",
warnings and notes.

**One badge rule** (`Shell/SigBadge.lean`, task 14.21) decides the class in both shells: each
signature's class from its summary, ranked

  valid < changed < unsupported < signer not trusted < not verified < invalid

and the worst one is the document's badge (the first of that class names it); "not verified"
is the class of an answer without a verdict. An unsupported signature is its own class, with the
core's `unsupported: …` headline in the details. Proved there: the ranking is a total order
(`Class.le_refl`, `le_trans`, `le_antisymm`, `le_total`), the worst verdict is one of them
(`worst_mem`) and an upper bound (`worst_max`), the document's class (`docClass`) is none
exactly without signature fields (`docClass_eq_none_iff`) and valid only when every signature
covers the whole document (`docClass_valid`); and **both shells show the same class on the same
answer** (`Ffi.Sigs.shells_agree`, via `App.Sigs.badge_kind`). They differ only in the words:

| | Tk viewer (bar under the toolbar, task 14.10a) | macOS app (titlebar accessory, task 14.10b) |
|---|---|---|
| Text | the **full headline** of the weakest signature, e.g. `valid, 2 objects changed after signing; revocation not checked` or `unsupported: SubFilter ETSI.RFC3161 is not supported; revocation not checked`; with several, prefixed `N signatures: ` or `K of N signatures: ` | **short words**: `signature valid`, the core's summary for a changed document, `signature unsupported`, `signer not trusted`, `signature invalid`; with several, `N signatures valid` or `N signatures: …`; no verdict: `signatures not verified` (the reason in the tooltip and the panel) |
| Classes (the shared rule) | valid (green), changed (yellow), unsupported and not trusted (orange), not verified (grey), invalid (red) | the same classes (C `SAFEPDF_SIG_BADGE_*`, codes in rank order); unsupported and not trusted orange, invalid red |
| Not verified | `not verified (WHY)`; a file that does not open strictly shows it only when the leniently opened document is signed (else every repaired unsigned file would get a bar) | always for a file that does not open strictly, a failure or the deadline |
| Proved (`Shell/App/Sigs.lean` / `Shell/Ffi/Sigs.lean`) | `badge_not_optimistic` (the badge is at least as bad as every verdict), `badge_valid` (a valid badge ⇒ every signature covers the whole document), `badge_none_iff`, `badge_kind` (the kind is `SigBadge.docClass`), `ofOutcome_failed`, `ofOutcome_notVerified` | `docBadge_valid` (valid ⇒ every summary is "covers the whole document"), `docBadge_eq_none_iff` (no badge iff no signature field), `docBadge_notVerified`, `docBadge_failed`, `docBadge_mem`, `docBadge_upper`, `docBadge_eq_worst`, `shells_agree` |

The inspector's `signatures` view prints the whole verdict as stable text (the golden files
`Tests/golden/sig/*.expected`) or JSON lines (`--json`); see [api.md](api.md#signatures).

## The worker message (`verifySigs`, task 14.9)

Request tag 16, `verifySigs anchors now`: the anchors as DER byte strings (at most
`maxSigAnchors` = 1024 and `maxSigAnchorBytes` = 8 MiB) and the time as `Int` Unix seconds —
data, the worker reads no environment or clock. Answers: `sigVerdicts` (a list of
`WireVerdict`, the pure projection `WireVerdict.ofVerdict` of each core verdict: statuses as
data, the chain as status, reason text and display subjects — never certificates — and the
signer as the common name of the path's first certificate) or `sigNotVerified why` (the file
does not open strictly; `sigNotVerified_ne`: never decodes as a verdict list). Anchors beyond
the limits are refused with an error answer, shown as "not verified".

Proved in `Shell/Worker/Protocol.lean`: request and response round trips, framing, prefix and
size-cap theorems as for every message (`verifySigs_request_roundtrip`, `sigVerdicts_roundtrip`,
`sigNotVerified_roundtrip`, …), the text helpers equal the core's texts
(`WireVerdict.ofVerdict_summary`, `ofVerdict_headline`, `ofVerdict_notes`,
`ofVerdict_fieldText`), and `WireVerdict.ofVerdict_valid`. Proved in
`Shell/Worker/Serve.lean`: the worker's answer is the in-process verdict, projected —
`sigAnswerOf_verdicts`, `sigAnswerOf_notVerified`, the converse `sigAnswerOf_sigVerdicts`, and
`answer_verifySigs` (with a document open, the answer is `sigAnswerOf` on the open document's
bytes). These are stated on the opened document's bytes; that `Api.openBytes` keeps the input
bytes is **not proved** — the `worker` suite checks it per case (33 files).

## Proved, vector-tested, differential-tested

| Claim | Level | Evidence |
|---|---|---|
| DER decoder ≡ its spec; canonical encode/decode round trips; trailing bytes after a value detected; the signed attributes re-tagged as SET for the digest | **proved** | `parseIn_spec`, `parsePrefixIn_spec`, `parseIn_trailing`, `retagSet_spec` (`Core/Der.lean`); `decode_encode`, `encode_decode` (`Spec/Der.lean`) |
| Typed DER values: two's-complement INTEGER, OID arcs, BOOLEAN, BIT STRING, UTCTime/GeneralizedTime round trips; the Core accessors equal the spec decoders | **proved** | `decInt_encInt`, `decOid_encOid`, `Value.decode_encode` (`Spec/Der.lean`); `natVal_eq`, `intVal_eq`, `oidArcs_eq`, … (`Core/Der.lean`) |
| SHA-1, SHA-256/384/512 compute the standard functions | **vector-tested** | NIST SHAVS vectors as `#guard`s, the 10⁶-`a` message (`Core/Crypt/Sha1.lean`, `Sha2.lean`) |
| Streaming the digest gives the one-shot digest | **proved** | `update_update`, `final_update_update` (`Core/Crypt/Sha1.lean`, `Stream.lean`; `update256_update`, … in `Sha2.lean`); `rangeDigests_eq`, `verifyDigests_range` (`Core/Sig/Verify.lean`); `Cms.verify_eq` |
| RSA modular exponentiation is `b ^ e % m`; accepted keys have e < 2⁶⁴ | **proved** | `powMod_eq`, `checkKey_exponent` (`Core/Crypt/Rsa.lean`) |
| RSA PKCS#1 v1.5 and PSS verification | **vector-tested** | NIST CAVP SigVer15 (360) and SigVerPSS (270), 36 OpenSSL-made cases incl. Bleichenbacher-2006-style garbage (`Tests/Rsa.lean`) |
| ECDSA: field operation bounds, infinity laws; a pass implies the key and range checks passed | **proved** | `addMod_lt`, `mulMod_lt`, `add_infinity_left`, `verifyDigestOn_ok` (`Core/Crypt/Ecdsa.lean`) |
| ECDSA P-256/P-384 verification (the group law and the inverse are **not** proved) | **vector-tested** | CAVP 90, Wycheproof 3,098, OpenSSL 62 (`Tests/Ecdsa.lean`); group law by evaluated `#guard`s |
| A `trusted` chain is sound: starts at the signer, each link verified by the next key, ends at an anchor byte for byte, every certificate valid at `now`, all issuer and signer checks passed; paths are bounded | **proved** | `buildChain_trusted`, `buildChain_length` (`Core/Sig/X509.lean`) |
| X.509 parsing and chain building on real certificates | **fixture-tested**, **differential-tested** | `Tests/X509.lean`; trust and its reason class vs OpenSSL and NSS |
| `/Contents` accepted iff one DER value then zeros; the hashed bytes are the re-tagged signed attributes; a pass only from a resolved algorithm, the matching key type and a passing primitive | **proved** | `parseContents_ok_iff`, `signedInput_spec`, `verifyWith_ok` (`Core/Sig/Cms.lean`) |
| CMS profiles, ESS, the four SubFilters | **fixture-tested**, **differential-tested** | `Tests/Cms.lean`, `Tests/Signatures.lean`; integrity vs `openssl cms -verify` and `pdfsig` |
| **Coverage, theorem (1)**: a coverage report means the ByteRange is `[0 a b c]` with the gap the `/Contents` token, the covered prefix ends at a revision end, opens strictly, and the file's chain is `newer ++ (prefix chain)` | **proved** | `verifyCoverage_sound`, `coverageOf_ok_iff` (`Spec/SigCoverage.lean`); `loadChain_prefix_iff` (`Spec/PrefixStableRev.lean`) |
| **Coverage, theorem (2)** (anti-shadow): an object is listed iff its value differs between the signed and the displayed document; every unlisted fetch is identical | **proved** | `sigCoverage_spec`, `getObject_unchanged`, `resolve_unchanged` (`Spec/SigCoverage.lean`) |
| Trailer changes and undisplayed bytes are reported; with no trailer change and no listed reachable object the displayed graph is the signed one | **proved** | `trailerChanges_eq_nil_iff`, `catalog_unchanged`, `reach_iff`, `same_view`, `trailingBytes_eq_zero_iff` (`Spec/SigCoverage.lean`) |
| A valid summary means every check passed, the coverage is `verifyCoverage`'s, the chain is a trusted `buildChain` over the given anchors and time; "covers the whole document" unfolds to the file; "N objects changed" never hides a trailer change | **proved** | `summary_valid`, `summary_whole`, `summary_whole_exact`, `summary_changed`, `summary_changed_trailer`, `verifySignatures_reports`, `verifySignatures_valid`, `verifySignatures_whole` (`Core/Sig/Verify.lean`); `SafePdf.Api.verifySignatures_valid` (`Api.lean`) |
| Worker answer = in-process verdict, projected | **proved** (on the opened document's bytes) + **fixture-tested** | `sigAnswerOf_verdicts`, `answer_verifySigs` (`Shell/Worker/Serve.lean`); `Tests/Worker.lean` |
| Badges never optimistic; "valid" only when every signature covers the whole document; both shells show the same class | **proved** | `badge_not_optimistic`, `badge_valid`; `docBadge_valid`; `SigBadge.worst_max`, `shells_agree` (see above) |
| The shells show the verdicts | **smoke-tested** | `scripts/viewer-smoke.sh` case `14.10a signatures`; `macos/tests/core_test.c` `test_sigs`, `scripts/macos-smoke.sh 14.10b` (macOS in CI only) |
| Verdicts agree with other tools | **differential-tested** on generated files | `scripts/differential-signatures.sh` (below) |

Not proved anywhere: the RSA padding checks, the ECDSA group law, the SHA functions (all by
vectors), X.509 and CMS parsing beyond the theorems named, and the shells' rendering of the
texts.

**The differential** (task 14.12, [corpus.md](corpus.md#signed-pdfs-task-1412-m14-1)):
`scripts/differential-signatures.sh` compares our verdict per signature with `pdfsig`
(integrity, whole-document, trust), `openssl cms -verify` (integrity and trust) and NSS
`vfychain` (trust), with the same anchors and time, on the 18-file matrix of
`Tests/golden/sig/` (every key × hash pair, every RSA cell in v1.5 and PSS, the three CMS
SubFilters) plus `annotated`, `two-sigs` and `two-sigs-annotated`, and on 14.8's fixtures with
their root, an unrelated root and at 2037-01-01. Result (2026-12-11): **0 unexplained
disagreements**; the documented differences are pdfsig bugs or limits and our stricter
ByteRange checks. Trust *policy* differs by tool (OpenSSL `-purpose any`, NSS email signer,
our document-signing EKUs) and is untested: the fixtures carry no EKU. The golden verdicts
(`Tests/golden/sig/*.expected`) are checked in the same script.

## Attack coverage (task 14.13)

`Tests/adversarial/` holds 60 really signed files (README rows `sig-*`): 2 controls and 58
attacks after Mladenov et al. (CCS 2019: universal signature forgery, incremental saving
attack, signature wrapping) and Mainka et al. (NDSS 2021: shadow hide, replace,
hide-and-replace), plus incremental tampering, ByteRange tricks (hole ≠ `/Contents`, overlap,
negative, extra ranges, past the end, mid-revision and inner `%%EOF` prefixes), certificate
tricks (expired, not yet valid, keyUsage, EKU, self-signed, fake root, non-CA intermediate,
algorithm label confusion) and CMS attribute and key tricks. `Tests/Adversarial.lean` pins each
file's summary and change list, checks "revocation not checked" and a 300 ms budget per call
(calls take 0.07–7 ms).

Task 14.13 first found **58 of 60** as expected and two findings:

* `sig-shadow-root-swap.pdf` (an update only sets `/Root` to a second document already inside
  the signed bytes) read "valid, later revisions change no objects" — fixed by **14.19**:
  trailer entries are compared, the file now reads "valid, trailer /Root changed after
  signing".
* `sig-isa-stale-startxref.pdf` (a complete update whose final `startxref` points back at the
  signed revision) read "valid, covers the whole document" for what we display, with 215
  uncovered bytes unreported — fixed by **14.20**: "valid, but 215 bytes after the signed
  revision are not displayed".

Now **60/60**: every attack is flagged — invalid, unsupported, signer not trusted, or valid
with its changes listed; the two files with data after `%%EOF` get no verdict and show "not
verified" — and both controls read "valid, covers the whole document".

## Out of scope

* **Signing** — never.
* **Timestamps and long-term validation**: RFC 3161 signature timestamps in unsigned
  attributes are not verified, document timestamps (`ETSI.RFC3161`) are "unsupported", the
  Document Security Store (`/DSS`) is not read.
* **Revocation**: no OCSP or CRL fetching (the worker has no network); embedded revocation
  data is ignored. Every verdict says "revocation not checked".
* **Name constraints and certificate policies**: not processed (critical → the certificate is
  unusable).
* **Permissions** (`/DocMDP`, `/FieldMDP`) and **usage-rights signatures** (`/Perms /UR3`):
  not evaluated; only signature form fields are verified.

## Known gaps

* **M14 (1) rests on generated files.** None of the 81 corpus files has a signed form field
  (the one corpus signature is USCIS G-1145's `/UR3` usage-rights signature, which neither we
  nor `pdfsig` report). Real signed PDFs (e.g. GPO's govinfo.gov) wait for a sandbox approval
  in the ledger's Blocked list; until then the differential runs on the generated matrix.
* **`Api.openBytes` keeps the input bytes** is not proved, so the worker-vs-in-process theorems
  are stated on the opened document's bytes and the link to the file is checked per case.
* **A hidden update between two displayed revisions that changes nothing** still reads "valid,
  later revisions change no objects" (Decision 14.19/14.20); the adversarial suite counts that
  summary as unflagged.
* **Theorem (1) is checked, not derived**: the covered prefix is opened strictly on its own.
  Deriving it from the whole file's strict open is false in general (an older revision's own
  checks can fail while the whole file opens; Decision 14.15); `coverageOf_ok_iff` states
  exactly what is decided.
* **Compatibility**: PKCS#1 v1.5 DigestInfo without the NULL parameter, BER-encoded containers,
  several signers and chains that need backtracking are refused or reported untrusted where
  other readers may pass them; no corpus evidence yet on how common these are.
* **Memory**: one call peaks at about twice the file when the signed prefix is shorter than the
  file (`Coverage.coverageOf` copies the prefix; reused when it is the whole file).
* **Answer size**: a `sigVerdicts` answer has no structural bound; above the response cap it
  becomes `responseTooLarge` (shown as "not verified").
* `X509.parseTime` is not yet tied to the proved `decUtc`/`decGen` decoders (Decision 14.16).
* macOS: a verification stalled into the deadline is not covered by `core_test` (Decision
  14.10b); the Swift is compiled only in CI.
