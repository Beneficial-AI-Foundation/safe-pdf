# safe-pdf vs. DARPA SafeDocs — the guarantees, side by side

What each effort guarantees, and on what evidence. safe-pdf status as of 2026-12-05
(milestones M0–M12 met their exit criteria in [progress.md](../progress.md); Phase 13 is in
progress). Revised 2026-11-30: the rows on writes (annotations are saved into the PDF),
broken-file repair (C4) and rendering faithfulness (M7). Revised 2026-12-05 (task 13.21): the
memory-safety row says what is proven, what CI enforces and what is only exercised
([safety.md](safety.md) §2.2). Revised 2026-12-11 (task 14.14): the signature verification row
(Phase 14, in progress; [signatures.md](signatures.md)).
[Plan.md](../Plan.md) §2 already credits SafeDocs for the subset-first strategy and the
format-description starting point; this compares the *guarantees*.

SafeDocs ([DARPA program](https://www.darpa.mil/research/programs/safe-documents)) produced,
among other tools, [DaeDaLus](https://www.galois.com/project/daedalus) (Galois): a
data-description language whose compiler generates memory-safe parsers in conventional
languages, applied to ~20 formats. With the
[PDF Association](https://www.pdfa.org/safedocs-darpa-does-pdf) it built a PDF reference
parser that was the only parser found free of defects in the program's red-team exercise
([PLDI 2024](https://dl.acm.org/doi/10.1145/3656410); secondary accounts attribute the
defects that were found to the hand-written C++ driver around the generated parser, but we
could not verify that against the paywalled paper, so it carries no weight here),
and the [Arlington PDF Model](https://pdfa.org/safedocs-latest-research-into-securing-pdf/),
a machine-readable model of PDF 2.0 objects.

## Scope

| | SafeDocs (DaeDaLus + PDF Association) | safe-pdf |
|---|---|---|
| Artifact | Spec language + generated parsers/validators (bytes → DOM); Arlington model; ~20 formats | One format, the whole viewer: bytes → objects → xref/revisions → filters → document → DisplayList → raster + positioned text; library API (`SafePdf.Api`) + Tk shell |
| Rendering, text extraction, viewer | Out of scope | In scope (C2/C3/C6 proven; rasterizer tested against MuPDF) |

## Guarantees

Legend: ✓ held today (with the evidence named) · ◐ partial / in progress · — not claimed.

| Guarantee | SafeDocs | safe-pdf | safe-pdf evidence today |
|---|---|---|---|
| Memory safety | ✓-by-construction: generated code in memory-safe style; trusts the DaeDaLus compiler + host-language runtime; no machine-checked proof | Lean's safe fragment with proof-carrying indexing; premises enforced by CI on the built environment (no `unsafe`, `partial`, `@[extern]`, `@[implemented_by]` or extra axiom in the strict modules); the Lean→C toolchain exercised by an assertions build, our C by sanitizers; trusts the Lean compiler and runtime | ✓ environment scan of every definition and theorem of the strict modules and `#print axioms` audit (only `propext`/`Classical.choice`/`Quot.sound`), guard tested on planted violations; assertions build and sanitizer jobs in CI |
| Termination on **arbitrary** input | — (the xref/object-stream driver around the generated parsers is hand-written; the language's semantics are paper semantics) | Machine-checked: every core function total; xref `/Prev` chains, object streams, page tree, form recursion all carry proven measures | ✓ `Spec.XrefTerm.loadChain_terminates` (no fuel), `openFile_cycle`; Bogk-style cyclic files rejected in < 0.01 ms (M2) — first machine-checked proof that PDF xref resolution terminates |
| Resource bounds (decompression bombs, DoS) | — | Proven on modelled steps and bytes: output and work bounds, a decode budget per call, a render work allowance; exceeding a limit returns `Error.limitExceeded`; wall-clock time measured (scaling suite, adversarial time budgets, long-input fuzzing) and contained by the worker's deadline | ✓ `decodeStream_size_le`, `flateDecodeW_steps_le`, `lzwDecode_size_le`, `loadChainB_cost`; 37-bomb suite, all rejected within limits (M3) |
| Unambiguous interpretation | Addressed at the *format* level: deterministic spec language, Arlington model, safe-subset definition | Proven at the *file* level: one winner per object id across incremental updates, newest-revision-wins | ✓ `Spec/Unambiguous.lean` (tasks 2.5, 2.12) |
| Spec ↔ implementation | Parser *generated from* the spec; the generator is trusted, not verified | Denotational spec and efficient implementation are separate artifacts with machine-checked equivalence per layer (C5) | ✓ lexer + objects (`LexEquiv`, `ObjEquiv`, round-trip `parse (print o) = o`, M1); interpreter (`step_iff_exec`, `steps_iff_runOps`, M5) |
| Functional correctness evidence | Empirical: red team found zero defects (only PDF parser so) | Theorems plus fuzzing plus differential testing | ✓ objects 71,854/71,854 agree with qpdf; page count/boxes 2,450/2,450 pages agree (M4); text similarity 0.9949 vs MuPDF (M6 met) |
| No ambient authority / conservative writes | — (ordinary programs in a host language) | The core's type contains no `IO`: cannot touch network, filesystem, processes. The only write is an explicit save of the user's annotations: the core writer emits `bytes ++ update` (an incremental update), saved to a new file or over the opened one after the user confirms; the original bytes are never rewritten (XFDF is import/export only) | ✓ compiler-checked (S4); C7 proven per writer rule (`c7`, `c7Value'`, `c7Update`), result strictly re-parsed before writing (S8) |
| Failure behavior | Parse errors reported | Structured `Error` values, page-local failure, `repaired := true` flag, proven structured cycle errors | ✓ S7; `Error.cycle` theorems (2.13) |
| Broken-file repair | — | Lenient path proven total and bounded; a successful strict parse always wins; C4 as first sketched is false (`Tests/golden/xref/repair-diff.pdf`), so agreement with the strict parser is proven under explicit hypotheses | ✓ totality + bounds (2.6); C4 with hypotheses (`Spec/RepairAgree*.lean`) |
| Coordinates, text ↔ position, extracted = displayed | Out of scope | C2 zoom/rotate round-trips, C3 glyph provenance, C6 one interpreter pass feeds both raster and text | ✓ `toPage_toScreen`/`toScreen_toPage`, `glyph_provenance`, `pageText_glyphs` (`SafePdf.Api`) |
| Signature verification: what a signature covers | Not among the cited artifacts | Proven at the file level: a valid ByteRange covers revisions 0..i, and the objects and trailer entries that differ between the signed and the displayed document are listed exactly (anti-shadow, on the same revision model as unambiguity); "valid" ⇒ every check passed and a trusted chain over the user's anchors at the given time; anchors and time are data; revocation never checked and always said | ◐ Phase 14 built, M14 not yet checked: `verifyCoverage_sound`, `sigCoverage_spec`, `verifySignatures_valid`, `verifySignatures_whole` (`Spec/SigCoverage.lean`, `Core/Sig/Verify.lean`); DER ≡ spec (`parseIn_spec`); RSA/ECDSA/SHA-1 by vectors; 60/60 adversarial signature files as expected; differential vs `pdfsig`/OpenSSL/NSS on generated files only (no signed corpus file yet) |
| Rendering faithfulness | Out of scope | Tested, not proven: pixel differential vs MuPDF, perceptual threshold | ✓ M7 met: 2,435 of 2,450 corpus pages within threshold (99.39%; target ≥ 95%) |

## Trusted computing base

* **SafeDocs:** the DaeDaLus compiler/interpreter, the host language's compiler and runtime,
  and the hand-written driver code around the generated parsers.
* **safe-pdf:** the Lean kernel (axioms audited per theorem), the Lean compiler/runtime, the
  unverified shell (which makes no document-data decisions), and our spec itself — the
  spec-vs-world gap is covered by differential testing (Plan.md §7), not by proof.

## Where SafeDocs is ahead

* **Breadth:** one toolchain over ~20 formats; safe-pdf is PDF only.
* **Independent adversarial validation:** a DARPA-run red team; safe-pdf's fuzzing and
  adversarial suites are self-run so far.
* **Standards impact:** the Arlington model and safe-subset work shaped the format itself.

## The headline difference

SafeDocs makes *parsers* that are memory-safe by construction and empirically defect-free.
safe-pdf makes a *whole viewer* whose core properties — totality on arbitrary input,
resource bounds, unambiguity, spec equivalence, text/position correctness — are theorems
checked by a proof assistant, rather than properties of a trusted generator; that includes
the first machine-checked termination proof of PDF xref resolution, which no SafeDocs
artifact claims.

Sources: [DARPA SafeDocs](https://www.darpa.mil/research/programs/safe-documents) ·
[Galois DaeDaLus](https://www.galois.com/project/daedalus) ·
[DaeDaLus: Safer Document Parsing (PLDI 2024)](https://dl.acm.org/doi/10.1145/3656410) ·
[PDF Association on SafeDocs](https://www.pdfa.org/safedocs-darpa-does-pdf) ·
[Arlington PDF Model](https://pdfa.org/safedocs-latest-research-into-securing-pdf/)
