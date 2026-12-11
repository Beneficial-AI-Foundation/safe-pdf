# Signature verification (Phase 14)

Status: **in progress** (Plan.md §6 Phase 14, milestone M14). This document starts with the
trust model (task 14.11); the verification pipeline, what is proven and what is only
vector-tested, and the status vocabulary the viewers show are added by task 14.14.

Scope: **verification only.** The project never signs documents (signing needs key custody,
a different threat model).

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
them in the request (task 14.9). Only the shells read anchor sources, and they pass the
certificates on as bytes.

### Anchor sources

* **A user-set directory** of DER or PEM certificates (one certificate per file; files that
  do not parse are listed and skipped). This is the default and the only source on Linux.
* **An export of the platform store** where one exists and the user opts in (macOS
  Keychain: the app exports the certificates the user marked as trusted for signing).
* **No bundled list yet.** Whether to ship Adobe's Approved Trust List (AATL) and/or the EU
  Trusted Lists (EUTL) is the human's decision (licensing, update cadence, size); it is asked
  in the ledger's Blocked list. Until then a signature whose chain does not reach a
  user-supplied anchor is reported as **"signer not trusted"** — never as invalid, and
  never silently as valid.

### TLS roots are the wrong default

The system's TLS root store (the certificates browsers use for HTTPS) is **not** an
appropriate default for document signing: those roots vouch for domain names, not for people
or organisations signing documents, and many issue no document-signing certificates at all.
A reader that trusts them by default would mark arbitrary signatures from any web
certificate holder as trusted. The shells therefore never use the TLS store as anchors.

### What the verdict never claims

* **Revocation is not checked** (no OCSP/CRL fetching — the worker has no network, and
  embedded revocation data is out of scope for now); every verdict says so.
* **The signing time is the signer's claim** unless a timestamp token is verified (timestamps
  and long-term validation are out of scope); the viewers show it as unverified.
* Name constraints and certificate policies are not processed (recorded as out of scope when
  14.5 lands).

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
a file's signatures has been checked, and the viewers must show it as **"not verified"** —
never as valid, invalid or unsigned — with the open error as the reason (task 14.10 builds the
UI). A repaired file is never verified: its revision structure is not trustworthy.
