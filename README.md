<p align="center"><img src="docs/branding/safe-pdf.png" alt="safe-pdf logo" width="200"></p>

# safe-pdf

**A PDF viewer and annotator in Lean 4, with a formally verified core.**

Formally verified work on PDF has so far covered parsers only, usually for restricted subsets.
safe-pdf goes further: parsing, cross-reference resolution, decompression, image decoding, the
content-stream interpreter, fonts, text extraction and rasterization form a **pure, total,
resource-bounded core** with machine-checked properties, and so does the annotation writer
that saves highlights and notes into the PDF. A thin, unverified shell (window, scrolling,
clipboard) drives it.

```
bytes → Except Error Document            -- parse (untrusted input)
Document → PageIndex → DisplayList       -- interpret content streams
DisplayList → Bitmap                     -- rasterize
Document → PageIndex → PositionedText    -- text extraction with glyph positions
```

The core's types contain no `IO`, so it cannot touch the network, the file system or other
processes. The design is in [Plan.md](Plan.md); progress, decisions and known gaps are in
[progress.md](progress.md).

## What "verified" means here

The full list, with what is proven and what is only tested, is in [Plan.md §4](Plan.md#4-the-properties-what-verified-means-here).
In short:

* **Security:** memory safety — an argument from Lean's safe fragment, its premises enforced by
  CI (no `unsafe`, no FFI in the core; [docs/safety.md](docs/safety.md) §2.2); **totality** — every
  core function terminates on every byte string, including xref cycles, self-referencing
  `/Length`, cyclic page trees and recursive XObjects; **bounded resources**, per operation —
  exceeding an explicit limit returns `Error.limitExceeded` instead of slowing down; no ambient authority;
  unambiguous interpretation across incremental updates; local, visible failure (a bad page
  never breaks another, repaired files are flagged).
* **Capabilities (proven):** the viewer, worker and inspector are written over an effect
  type checked by a reference monitor, so no operation can use the camera, the microphone or
  the network, files are read and written only under a grant (open/save dialog, command
  line, or the inspector's output variables), there is no delete operation, and the Files
  touched panel lists every file operation issued. CI keeps raw IO out of everything but the
  interpreter and checks that our code in the built binaries and the macOS plists makes no
  camera, microphone or network reference ([docs/safety.md §2.6](docs/safety.md)).
* **Correctness (proven):** coordinate round-trips, text ↔ glyph-position correspondence;
  the lexer, object parser and content-stream interpreter each ≡ an executable spec;
  extracted text comes from the same interpreter pass that renders the page (a provenance
  theorem: invisible text is kept, and the viewer flags it); saved annotations as a
  conservative incremental update (the original bytes stay a prefix); repair agrees with the
  strict parser under explicit hypotheses (a successful strict parse always wins; C4 as first
  sketched is false, see `SafePdf/Spec/RepairAgree.lean`).
* **Tested, not proven:** rendering faithfulness (pixel comparison against MuPDF: 2,435 of
  2,450 corpus pages within threshold), font rasterization quality, float-level behaviour of
  the rasterizer, and the cryptographic primitives (against published test vectors).

Top-level theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; the hygiene
guard (`scripts/check-hygiene.sh`) checks this and the core's coding rules on every commit.
[docs/safety.md](docs/safety.md) gives the safety account and its limits.

### Deliberately left out

JavaScript, interactive forms (AcroForm/XFA), launch actions and links to other files,
embedded-file execution, multimedia and 3D, and network access: the viewer opens no network
connection (the bib-lean integration was removed on 2026-12-10 as out of scope).
Annotations are saved as an incremental update, never by rewriting the file: to a new file,
or over the opened file after the user confirms (a temporary file, then an atomic rename). The original bytes stay a prefix,
so a deleted note's text remains recoverable from the earlier revision; the viewer says so.

## Status

Phases 0–12 and 17 of the roadmap are complete and merged (milestones M0–M12, M17); Phase 13
is complete (M13 checked) and awaiting merge; Phase 14, signature verification, is in progress
(per-task record in [progress.md](progress.md)):

* **Core (Phases 0–7):** lexer and object model, cross-reference tables and incremental
  updates, filters, document structure, encryption, the content-stream interpreter, fonts and
  text extraction, and the rasterizer, with the strict/repair parser pair and the proofs above.
* **Viewers (Phases 8–11):**
  * **macOS:** a native app, **SafePDF** (Swift/AppKit, macOS 15 or later), on top of the
    verified core through a C API.
  * **Linux (and macOS):** a Tcl/Tk viewer.
  * **What they do:** viewing, selection and search, links (external addresses are shown,
    never opened), outline, thumbnails, attachments (saved, never opened), layers,
    highlights, notes, free text and ink, saving marks into the PDF as an incremental
    update, and XFDF import/export.
* **Hardening (Phase 12),** from an independent security review:
  * every file read is capped, and a strict mode makes no repair attempts;
  * document processing runs in a sandboxed worker process that the GUI can kill and restart;
  * memory is budgeted per user operation;
  * every encrypted save gets fresh random IVs;
  * the viewer shows when a file was repaired or encrypted, and flags text that is hidden on
    the page;
  * CI re-checks every proof with an independent kernel (lean4lean) and runs a native macOS job.
* **Hardening II (Phase 13, complete; M13 checked, awaiting merge),** so that the binary matches the
  claims ([docs/safety.md](docs/safety.md) §2.2 says what is proven, enforced and measured):
  * memory safety rests on Lean's safe fragment with proof-carrying indexing; CI enforces its
    premises on the built environment (no `unsafe`, `partial`, `@[extern]`,
    `@[implemented_by]` or extra axiom in the strict modules), and the Lean→C toolchain is
    exercised by an assertions build, our C by sanitizers;
  * resource bounds are proven on modelled steps and bytes, now including a render work
    allowance per page; wall-clock time is measured (a scaling suite, adversarial time budgets,
    long-input fuzzing) and contained in the viewers by the worker's deadline;
  * both viewers open, save and preview through the sandboxed worker, and a CI scan shows
    their release code does not reach the parser, renderer or writer; the GUI process itself
    is not sandboxed.
* **Signature verification (Phase 14, in progress; M14 not yet checked),** verification only,
  never signing ([docs/signatures.md](docs/signatures.md)):
  * RSA (PKCS#1 v1.5, PSS) and ECDSA (P-256, P-384) over SHA-1/256/384/512, X.509 chains and
    CMS for the four common SubFilters, in pure Lean, run in the sandboxed worker;
  * what a signature covers is proven: the revisions it signs, and exactly which objects and
    trailer entries changed afterwards — the property signature-wrapping and shadow attacks
    break; all 60 adversarial signature files get their expected verdict;
  * both viewers show a badge and a details panel with honest statuses ("signer not trusted",
    "revocation not checked", the signing time as the signer's claim); trust anchors are
    certificate files the user chooses — no list is bundled, no system store is read;
  * crypto primitives are tested against published vectors; the differential against
    `pdfsig`/OpenSSL/NSS runs on generated signed files, since the corpus has none yet.
* **Measured on the 81-file corpus:** every page of every file displays, 0 render errors.
  * Tk viewer: median 73 ms per page.
  * macOS app: median 103 ms, 95th percentile 401 ms; peak memory 308 MiB.

Known gaps:

* JBIG2 images render as placeholder boxes. The viewer decodes JPEG, CCITT fax and JPEG 2000
  in Lean. All 45 painted JPEG 2000 image and mask comparisons in the pinned corpus pass. [JPEG 2000 corpus results](docs/jpx-pages.md#confined-worker-results)
* `Separation`, `DeviceN` and `Lab` colours are approximated.
* VoiceOver can't read the page content in the macOS app (only its controls).
* The macOS app is ad-hoc signed, not notarised.
* The external security review is deferred.

The remaining items of the plan are in [Plan.md §6, "Tier 2 / later"](Plan.md).

## Requirements

* [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain`
  (`leanprover/lean4:v4.36.0`). Lake fetches the one dependency, the pure Lean JPEG 2000
  decoder [`jpeg2000-lean`](https://github.com/Beneficial-AI-Foundation/jpeg2000-lean), at the
  revision in `lake-manifest.json`.
* For the macOS app only: macOS 15 or later with the Xcode command line tools (Swift 6, the
  macOS 26 SDK to build).
* For the Tk viewer only: Tcl/Tk development files (Debian/Ubuntu `tk-dev`, Tk 8.6 or 9.0;
  macOS `brew install tcl-tk`).
* Python 3 (standard library only) for the corpus and differential scripts.

## Build, test, run

```sh
lake build                          # library, inspector, example client
lake build tests fuzz && lake exe tests
scripts/check-hygiene.sh            # proof hygiene and axiom audit

lake exe inspect FILE.pdf           # inspector CLI (lake exe inspect --help)
lake exe extract FILE.pdf [PAGE]    # example client of the library API (text)
lake exe extract --render FILE.pdf [PAGE]

lake build macosApp                 # macOS: the native app -> macos/build/SafePdf.app
open macos/build/SafePdf.app        # or, with a file: open -a "$PWD/macos/build/SafePdf.app" FILE.pdf
                                    # (open -a needs an absolute path to the .app)

lake build viewer worker            # Tk viewer (Linux or macOS; needs Tk)
lake exe viewer FILE.pdf

lake build app                      # the platform's viewer: macosApp on macOS, Tk elsewhere
```

None of the viewer targets is a default target: `lake build` and the tests never compile Tk or
Swift.

The inspector prints views of a file (summary, objects, xref, revisions, repair, streams,
pages, outline, ops, svg, text, raster; `--list-views`), with `--json` for machine-readable
output. The Tk viewer is described in [docs/viewer.md](docs/viewer.md); the macOS app,
its C API and its tests in [macos/README.md](macos/README.md), its design in
[docs/macos-design.md](docs/macos-design.md).

## Using the core as a library

`SafePdf.Api` is a small, pure facade over the verified core: open a file or bytes, pages,
text with glyph positions, page rendering to RGBA, outline, links and annotations. From
another Lake project on the same toolchain:

```lean
require «safe-pdf» from git
  "https://github.com/Beneficial-AI-Foundation/safe-pdf.git" @ "main"
```

then `import SafePdf.Api`. See [docs/api.md](docs/api.md) for the reference, guarantees and
limits.

## Repository layout

| Path | Contents |
|---|---|
| `SafePdf/Core/` | The verified core: pure, no `IO`, no `partial`, no `unsafe`, no `sorry` |
| `SafePdf/Spec/` | Denotational specifications and the theorems |
| `SafePdf/Repair.lean` | The lenient path for damaged files (total, bounded, conservative) |
| `SafePdf/Api.lean` | The library API (`safe-pdf-core`) |
| `SafePdf/Quarantine/` | Image decoders (JPEG, CCITT fax) whose output is re-validated |
| `SafePdf/Shell/` | Unverified shell: inspector CLI, the Tk viewer, the sandboxed document worker, the C API exports |
| `apps/` | The executables' root modules (`main` only), outside the `SafePdf` library so that VeriLib's probe-lean accepts the layout |
| `macos/` | The native macOS app (Swift), its C API headers and C tests |
| `c/` | Small C shims (Tk, worker sandbox) |
| `Tests/` | Unit and property suites, golden files, fuzzing, adversarial inputs |
| `scripts/` | Guards, benchmarks, corpus and differential tooling, viewer smoke tests (Tk and macOS) |
| `docs/` | API, viewer, safety account, comparisons, proof patterns, deviations from the spec |
| `corpus/` | Manifest of the evaluation corpus (the PDFs themselves are downloaded, not committed) |

## Further reading

* [Plan.md](Plan.md) — vision, architecture, properties, roadmap
* [docs/safety.md](docs/safety.md) — threat model and what the proofs do and do not cover
* [docs/viewer.md](docs/viewer.md), [macos/README.md](macos/README.md), [docs/macos-design.md](docs/macos-design.md) — the viewers
* [docs/comparison.md](docs/comparison.md), [docs/safedocs-comparison.md](docs/safedocs-comparison.md) — comparison with other projects
* [docs/release.md](docs/release.md) — Linux releases built, certified and signed by VeriLib
* [docs/proof-patterns.md](docs/proof-patterns.md) — reusable proof techniques
* [docs/deviations-from-spec.md](docs/deviations-from-spec.md) — where the implementation knowingly differs from ISO 32000

## License

MIT — see [LICENSE](LICENSE). Copyright (c) 2026 Beneficial AI Foundation.
