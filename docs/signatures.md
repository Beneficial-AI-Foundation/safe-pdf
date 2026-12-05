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
