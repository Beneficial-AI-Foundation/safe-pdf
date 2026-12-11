# safe-pdf guarantees, side by side

How safe-pdf's guarantees (Plan.md §4: S1–S8 security, C1–C6 correctness) compare with the
other formal-methods work on PDF and with the deployed defenses that share our threat model
(reading a hostile PDF safely). Status date: 2026-12-05 — milestones M0–M12 met their
recorded exit criteria, a mix of machine-checked proofs and measurements (see progress.md
for which is which); Phase 13 (M13) is in progress. Revised 2026-11-30: the rows on features
(annotations are saved) and compromise containment (the confined worker, Phase 12). Revised
2026-12-05 (task 13.21): the memory-safety, resource-bound, repair and containment rows say
what is proven, what CI enforces and what is measured ([safety.md](safety.md) §2.2). Revised
2026-12-11 (task 14.14): signature verification (Phase 14, in progress; M14 not yet checked;
[signatures.md](signatures.md)).

Legend: **proven** = machine-checked proof; **by construction** = follows from the
architecture or language, no separate proof artifact; **enforced** = checked by CI on every build (not a theorem); **tested** /
**measured** = empirical evidence (fuzzing, differential testing, timing, red-teaming);
**—** = not provided / out of scope.

## Table 1 — formal-methods work on PDF

| | **safe-pdf** (Lean 4) | **Bogk & Schöpl 2014** (Coq) | **Li et al. 2021** (ACL2) | **Caradoc** (ANSSI, OCaml) | **SafeDocs / DaeDaLus** (Galois) |
|---|---|---|---|---|---|
| Scope | Full read path: parse → document → interpret → rasterize → positioned text; viewer shell | Subset parser only | Reference parser + semantic validator (proof of concept) | Strict/relaxed parser, formal grammar for a restricted syntax, object type checker | Declarative format spec → generated parsers; PDF reference implementation + Arlington object model |
| Memory safety (S1) | Lean's safe fragment with proof-carrying indexing; premises **enforced** by CI on the built environment (no `unsafe`, `partial`, `@[extern]`, `@[implemented_by]` or extra axiom in the strict modules); the Lean→C toolchain exercised by an assertions build, our C by sanitizers | By construction (Coq) | By construction (ACL2/Lisp) | By construction (OCaml) | By construction: generated "safe-by-construction" parsers (C++/Haskell) |
| Termination on **any** input (S2) | **Proven**, incl. xref `/Prev` cycles (`loadChain_terminates`, no fuel), cyclic `/Length`, self-containing object streams, `/Kids` cycles — all rejected via `Error.cycle` in < 0.01 ms | **Proven** for their subset (the result that showed xref cycles hang real readers) | Proven (ACL2 admits only terminating functions) | — (engineered, not proven) | — (language has formal semantics, but termination of the PDF driver's xref walk is hand-written Haskell, not proven) |
| Resource bounds (S3) | **Proven** on modelled steps and bytes: decode bounds (`decodeStream_size_le`), a decode budget per call, Flate work bound, ops/page bound, render work allowance; 74 decompression-bomb cases rejected with `limitExceeded`. Wall-clock time **measured** (scaling suite, adversarial time budgets, long-input fuzzing) and contained by the worker's deadline | — | — | — | — |
| No ambient authority (S4) | Core has no `IO` in its type; checked by compiler | n/a (parser study) | n/a | n/a (CLI validator) | n/a (parser library) |
| Unambiguity (S6) | **Proven**: one winner per object id across incremental updates, newest-revision-wins (`Spec.Unambiguous`, prefix-stability) | — | Validator checks semantics, no unambiguity theorem | Restricted grammar reduces ambiguity (paper argument) | Core program goal — deterministic parsing is a language design property, not a machine-checked theorem about PDF |
| Malformed files (S7, C4) | Strict path first; repair path proven total + bounded; strict *precedence* proven (a successful strict open wins); C4 as first sketched is false (`repair-diff.pdf`: an independent repair scan diverges on a strict-valid file), so agreement with the strict parser is proven under explicit hypotheses (`Spec/RepairAgree*.lean`); result flagged `repaired` | Rejects | Rejects | Strict + relaxed pair (the architecture we adopted), no proofs | Strictness profiles in the driver |
| Spec conformance (C5) | **Proven**: impl ≡ denotational spec for lexer (`LexEquiv`), objects (`ObjEquiv`, round-trip `parseObject_print`), interpreter (`step_iff_exec`, `steps_iff_runOps`) | Spec is the implementation | Spec is the implementation (reference-level) | — | By construction: parser generated from the spec; the *generator* is trusted, not verified |
| Rendering + text (C2, C3, C6) | C2 coordinate round-trips proven (`toPage_toScreen`); C3 glyph provenance/positions proven (`glyph_provenance`); C6 same-pass provenance (`pageText_glyphs`, stated with annotations off; invisible OCR text kept by default — provenance, not visibility); raster faithfulness **tested** vs MuPDF (by design) | — | — | — | — |
| Device and network capabilities | **Proven** for the shipped Lean executables: no `Op` reaches the camera, the microphone or the network; every file read and write is justified by an open/save dialog, the command line or the inspector's output variables; complete files-touched list of issued operations (`no_network`, `fs_ops_user_justified`, `filesTouched_eq_fsOps`; safety.md §2.6). The Swift/Tcl layers are CI-scanned | — | — | — | — |
| Scripting/forms surface | Excluded by design (no JS, no AcroForm/XFA, no launch actions) | n/a | n/a | Detects/reports | n/a |
| Encryption | RC4-40/128, AES-128/256 open and decrypt (M4, tested against gov't corpus) | — | — | Partial (detects) | In the driver |
| Signature verification | Phase 14 (M14 not yet checked): what a signature covers is **proven** — revisions 0..i, and the objects and trailer entries that differ afterwards listed exactly (`verifyCoverage_sound`, `sigCoverage_spec`); "valid" ⇒ every check passed and a trusted chain (`verifySignatures_valid`); DER ≡ spec; RSA/ECDSA **tested** by vectors | — (parser study) | — | — | — (parsers; not in the cited sources) |
| Evidence | Machine-checked proofs (axioms: `propext`/`Classical.choice`/`Quot.sound` only) + fuzzing + differential vs qpdf/MuPDF/pdftotext + adversarial suite + corpus dashboard | Coq proofs | ACL2 proofs | Formal grammar on paper, corpus testing | Formal language semantics + red team: the only PDF parser found **free of defects** in SafeDocs red-teaming |
| Trusted base | Lean kernel (re-checked by lean4lean) + Lean→C compiler and runtime (exercised, not proven) + limits config + OS sandbox of the worker; shell/Tk outside the core | Coq kernel + extraction | ACL2 | OCaml toolchain | DaeDaLus compiler + host toolchain (C++/Haskell) |

## Table 2 — deployed readers and isolation defenses

| | **safe-pdf** | **pdf.js** (Mozilla) | **MuPDF / pdfium / Poppler** | **Dangerzone** (FPF) |
|---|---|---|---|---|
| Approach | Prove the core correct and total | Memory-safe language (JS/WASM) inside the browser sandbox | Native C/C++ engines, hardened by fuzzing; pdfium sandboxed in Chrome | Don't trust the parser at all: convert to pixels inside a disposable sandbox, rebuild a clean file |
| Memory safety | Lean's safe fragment with proof-carrying indexing; premises enforced by CI on the built environment; toolchain exercised by an assertions build, our C by sanitizers | Inherited from the JS runtime | — (decades of parser CVEs; mitigated by OSS-Fuzz + process sandbox) | Inherited from containment |
| Termination / DoS | Proven total; cyclic files rejected in bounded time | — (ad hoc; hangs historically possible — the 2014 cyclic-xref file class) | — (ad hoc limits) | Bounded by sandbox timeouts |
| Resource bounds | Proven on modelled steps and bytes, structured `limitExceeded`; wall-clock time measured (scaling suite, adversarial budgets, long-input fuzzing) and contained by the worker's deadline | Ad hoc | Ad hoc | Sandbox quotas |
| Compromise containment | Core: nothing to contain (no IO by type); all document processing — open, render, text, save — runs in a separate worker confined by the OS sandbox (macOS seatbelt, Linux seccomp) with an empty environment, killed on deadline or memory/CPU limits (safety.md §2.4); a CI scan shows the release GUI code does not reach the parser, renderer or writer; the GUI process itself (Tk or AppKit, file and clipboard access) is not sandboxed | Browser origin sandbox | OS process sandbox (Chrome) or none (library use) | **The** guarantee: compromise stays in the container/VM; trusts kernel/container runtime |
| Fidelity & text | Extracted text provably from the rendering pass (C6, annotations off; invisible OCR text kept by default); positions proven (C3) | Text layer is a separate pass from rendering (poisoning mismatch possible) | High fidelity, no guarantees | Lossy: pixels only; text restored by OCR ≠ original text |
| Scripting/forms | Excluded by design | AcroForm JS executed (sandboxed interpreter) — surface present | Optional JS engines (V8/mujs) — surface present | Stripped by reconstruction |
| Signatures | Verified in the confined worker against user-chosen anchors (no bundled list, no system store); coverage proven (above); honest statuses ("signer not trusted", "revocation not checked", claimed signing time unverified); 60/60 wrapping, shadow, tampering, ByteRange and certificate attack files flagged; 0 unexplained disagreements with `pdfsig`/OpenSSL/NSS on generated files | Not verified | Poppler (`pdfsig`, NSS) and MuPDF verify; what is covered is checked by each reader's own code, not proven | Lost: pixels only |
| Features | Viewing plus annotations (highlights, notes, free text, ink) saved as an incremental update; academic/office corpus (target); no JS/forms/multimedia | Full-featured | Full-featured, fastest | Read-only output |
| Evidence | Proofs + tests (above) | Massive deployment, fuzzing | Massive deployment, OSS-Fuzz | Audits of the sandbox |

## Methodology relatives (no table column — different formats)

* **EverParse / EverCBOR** (F\*, Microsoft): the strongest verified-parser guarantees in
  production (memory safety, functional correctness, non-malleability; deployed in Hyper-V).
  Our C5 spec/impl discipline follows their pattern; they never faced PDF's cross-reference
  graphs, filters or rendering.
* **Narcissus** (Coq) and **RecordFlux** (SPARK): correct-by-construction encoder/decoder
  derivation for simpler binary formats.
* **Verified parser generators** — CompCert's validated LR(1) frontend, CoStar (verified
  ALL(\*)): grammar-level guarantees; PDF is not context-free, which is why our termination
  arguments (§5.2) are bespoke measures, not grammar theorems.
* **Yardsticks** — CompCert, seL4, CakeML set the scale for "verified system" claims and the
  TCB framing (trust a proof kernel, not a hypervisor). **HACL\* / Project Everest** verified
  crypto is a pointed contrast: our RC4/AES/SHA are *tested against vectors, not proven*
  (Plan.md §8 open question).

## What no other project provides (the gap safe-pdf fills)

1. Machine-checked **termination of xref resolution on arbitrary input** — full model
   (classic tables, xref streams, object streams, hybrids, incremental updates), not a subset.
2. **Proven resource bounds** through the filter stack (decompression bombs rejected by
   theorem, not by luck).
3. **Proven unambiguity** across incremental updates (anti shadow-attack property).
4. **Same-pass text provenance** (C6) — extracted glyphs derive from the pass that renders;
   no other viewer ties them together (visibility is separate: invisible OCR text is kept by
   default).
5. A **proven-total, bounded repair path** that never overrides a successful strict parse
   and agrees with it under explicit hypotheses (C4).
6. **Proven signature coverage** (Phase 14): which revisions a signature covers and exactly
   which objects and trailer entries changed after signing — the property the signature
   wrapping, incremental-saving and shadow attacks broke in other readers.

## Honest gaps (ours)

* Raster pixel faithfulness and font quality are **tested** (differential vs MuPDF), not
  proven — deliberate (Plan.md §4 "Tested, not proven").
* Crypto primitives tested against vectors, not proven (for signatures: SHA-1, RSA PKCS#1
  v1.5/PSS, ECDSA P-256/P-384; RSA's modular exponentiation is proven).
* Signatures: no bundled trust list, no revocation, timestamp, name-constraint or policy
  checks; the differential runs on generated signed files only (no signed corpus file yet).
* Reading-order heuristic for text extraction is tested, not proven (M6: text similarity
  0.9949 vs MuPDF).
* Wall-clock time and memory of the compiled code are measured, not proven: the S3 theorems
  bound modelled steps and bytes; the Lean→C compiler and runtime are exercised (assertions
  build, compiled-vs-interpreted differential), not verified.
* The viewer shell and inspector are unverified by design; the GUI process is not sandboxed,
  only the document worker is.
* All testing is self-run: no in-the-wild exploit corpus, no OSS-Fuzz, no external review yet.
* Proofs are against *our* spec of ISO 32000; differential testing is what ties that spec to
  the world (deviations recorded in `docs/deviations-from-spec.md`).

## Sources

* Plan.md §2 (prior-art table) and progress.md exit criteria (theorem names, measurements).
* [Galois — DaeDaLus project](https://www.galois.com/project/daedalus);
  [DaeDaLus: Safer Document Parsing (paper)](https://researchconnect.buffalo.edu/en/publications/daedalus-safer-document-parsing/)
  — generated memory-safe parsers; PDF reference implementation "the only parser … found free
  of defects" in red-teaming.
* [DARPA SafeDocs program](https://www.darpa.mil/research/programs/safe-documents);
  [DARPA formal-methods spotlight](https://www.darpa.mil/research/research-spotlights/formal-methods/examples).
* [PDF Association — SafeDocs research](https://pdfa.org/safedocs-latest-research-into-securing-pdf/)
  (Arlington PDF Model validation), [SafeDocs: DARPA does PDF](https://www.pdfa.org/safedocs-darpa-does-pdf).
* [Bogk & Schöpl 2014](https://ieee-security.org/TC/SPW2014/papers/5103a198.PDF) (Coq subset
  parser, cyclic-xref DoS); [Li et al. 2021](https://conferences.computer.org/sp/pdfs/spw/2021/893400a142.pdf)
  (ACL2 reference parser + validator); [Caradoc](https://github.com/ANSSI-FR/caradoc) (ANSSI).
* [EverCBOR / EverParse](https://www.microsoft.com/en-us/research/wp-content/uploads/2025/10/evercbor.pdf);
  [pdf.js](https://mozilla.github.io/pdf.js/); [MuPDF](https://mupdf.com);
  [pdfium](https://pdfium.googlesource.com/pdfium/); [Dangerzone](https://dangerzone.rocks).
