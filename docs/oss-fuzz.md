# OSS-Fuzz onboarding plan

Task 12.6 (Plan.md §6 Phase 12, "Independent verification"; `docs/safety.md` §5 item 10).
Status: **plan only.** Nothing here has been submitted to OSS-Fuzz or run under libFuzzer;
the blockers below have to be cleared first.

## Why fuzz a verified core at all

The core's theorems say every entry point is total and bounded (S1–S3), so a fuzzer cannot
find a crash *in the proofs' model*. What it can find lies outside that model:

* **Codegen and runtime**: the Lean → C compiler, `lean.h` inlines, the runtime's allocator
  and reference counting, `ByteArray`/`Array` bounds checks on the compiled path, stack
  depth of non-tail recursion on hostile nesting (the proofs bound *fuel*, not native stack).
* **Resource behaviour**: inputs that stay within `Limits` but are slow or memory-hungry in
  compiled code (the timeout and RSS limits of ClusterFuzz report these).
* **The C shim**: `macos/safepdf_core.c` (task 11.1) marshals pointers, sizes and strings by
  hand; that code has no proofs at all.
* **Spec misreadings are out of scope** for a fuzzer: it checks robustness, not that we
  parse what Acrobat parses (that is the differential suites' job).

The in-tree campaign (`Tests/Fuzz/`, `scripts/fuzz.sh`; table below) already drives the
parser, the content interpreter, the decoders, the font parsers, the repair path, XFDF import,
the worker protocol and the writer deterministically in CI; OSS-Fuzz adds coverage guidance,
scale (continuous, many cores), sanitizers on the C side, and triage.

## In-tree targets (tasks 0.6, 13.6, 13.7)

`lake exe fuzz` runs every target registered in `Tests/Fuzz/Main.lean` (`--target NAME` for
one); `scripts/fuzz.sh` has two profiles, both in CI (`.github/workflows/ci.yml`, job `build`):
**smoke** (short inputs, 2,000 iterations per target, 500 for `content`, 300 for `writer`, seed
20260101; about a minute) and **long** (tasks 13.6/13.7: each target's long inputs up to 4 MiB,
seed 20260128, 240 s for `parser` and 45 s for every other target; about 9 minutes). Every call
is held to a **linear budget**: a fixed part (1,000 ms; `content` and `filters` 4,000 ms) plus a
rate per KiB of the case's size; a call over its budget, abandoned after twice its budget, or
violating its target's property is a failure (exit code 3). Seeds come from `Tests/golden` and
`Tests/adversarial` plus the directories named below. Findings (problems a target found, kept
out of the gating run by a narrow filter, reproduced with `--findings`) are in
[`Tests/Fuzz/findings/`](../Tests/Fuzz/findings/README.md).

| Target | Entry points | Property (besides totality and the budget) | Budget (µs/KiB) | Worst measured (µs/KiB, long run) |
|---|---|---|---|---|
| `parser` | `SafePdf.parse`; `parseObjectAt` at 0, at a random offset, with depth 8; `parseIndirectAt`; `Core.Lex.lexAll`; `Core.Content.runBytes` | — | 1,500 / 1,000 ×5 / 1,500 | 587 / 222 / 21 / 253 / 280 / 89 / 843 (worst call 46 % of its budget: `runBytes`, 500,000 `l` operators, 2.5 s) |
| `content` | `Core.Content.interpBytes`; `runBytes` (no document); `runBytes` on a host page (its resources, `Text.docSource`); `Text.extractPage` on the host page | — | 1,500 / 1,500 / 1,500 / 6,000 (fixed part 4,000 ms) | 293 / 329 / 364 / 3,775 (worst call 37 %: `extractPage`, 4 MiB of `TJ` elements, 10.7 s) |
| `filters` | `Filter.decodeOne` Flate (strict, lenient), LZW, ASCIIHex, ASCII85, RunLength; `Filter.predict`; `Filter.decodeStream` (chains); `Quarantine.CCITT.decode`, `DCT.decode`, `JPX.decode` | an unmutated encoding decodes to exactly the encoded data | 3,000 ×7 / 6,000 ×4 (fixed part 4,000 ms) | 70 / 69 / 128 / 42 / 36 / 41 / 19 / 100 / 3,426 / 4,498 / — (no JPX case of 64 KiB or more; worst call 38 %: DCT at the pixel cap, 3.1 s) |
| `fonts` | `Font.TrueType.parse` / `parseFace` + `glyphOutline` of every glyph; `Font.CFF.parse` + `outline`; `Font.Type1.parse` + `outline`; `Font.CMap.parse` + `decode` | — | 1,000 / 2,000 / 2,000 / 3,000 | 39 / 428 / 291 / — (F2, F3 fixed by 13.39, F6 by 13.47: no CMap filter left; worst call 21 %. Task 13.47's bounded run, `FUZZ_LONG_TARGET_SECONDS=300`, 2,177 iterations, calibration 24 / 109 / 88 / 2,097: 4 MiB of the F6 shapes, recipes `lit-open` and `lit-nested`, 0.3 s each; the worst `cmap` calls, 4 MiB of the `sections` recipe and of a seed slice, 7.6–8.6 s, 65 % of the budget, are `CMap.parse` + `decode` of repeated identical sections, quadratic before and after 13.47) |
| `repair` | `Repair.repair`; `Open.repairOpen`; `Api.openBytes` | every in-use entry of a repaired section points at its own `num gen obj` header | 3,000 ×3 | 296 / 245 / 239 (worst call 9 %) |
| `xfdf` | `Xfdf.parse`; `Xfdf.readXfdf`; import → `toXfdf` → `readXfdf` → import | importing the export of an import adds nothing | 1,000 / 3,000 / 6,000 | 267 / 212 / 801 (worst call 8 %) |
| `worker` | `Protocol.decodeBody response`; `decodeFrame response`; `decodeStream response`; `decodeBody request` | a decoded message is valid and its encoding decodes back to it | 1,000 ×4 | 14 / 14 / 14 / 14 (no call over 100 ms) |
| `writer` | `Write.Annots.writeMarks` (random Core marks); `Save.build` twice (random shell marks, then random edits of the read-back) | C7 at run time: output = original ++ update, strict reopen (not repaired), every mark reads back (`/NM` + `/Subtype`; `Save.verify`) | 20,000 / 40,000 (per KiB of host plus marks) | 4,007 / 5,904 (worst call 25 %) |

Sizes a budget scales with: the input, except `filters` (input plus the encoded data, since
decoding is linear in input and output) and `writer` (host document plus 64 bytes per mark, 16
per point, plus texts). Limits: the defaults, except `filters` (16 MiB per stream, 4 Mpixel per
image, so the fixed part covers a decompression bomb or a full-size image). Margins: in the recorded long run
every call of the new targets stayed within 38 % of its budget (2.6 times or more; the
`calibration` lines give the worst µs/KiB, which on 64 KiB cases include the fixed costs), the
parser's within 46 %; the fixed parts cover what the limits allow independently of the input size (100,000 form
expansions on a page with a form tree; a 4-Mpixel JPEG; 16 MiB of decoded data).

Extra seed directories: `filters` `Tests/fixtures-type3`, `Tests/images`; `fonts` `Tests/fonts`,
`Tests/fixtures-subst`; `repair` and `writer` `Tests/fixtures-write`; `xfdf` `Tests/xfdf`;
`worker` none (generated messages); `parser` `corpus/` when present.

Recorded runs (task 13.7; worktree build of 2026-12-04, Linux sandbox, aarch64, 8 cores shared
with other builds, so the figures above are pessimistic; `elapsed-ms` is the fuzzer's monotonic
clock). Both with no failure (exit 0). The last column names the recorded findings the run met,
counted as `known` (not failures).

| Profile | Target | Iterations | Seed | Time | Bytes | Input hash | Known |
|---|---|---:|---|---:|---:|---|---|
| smoke | `parser` | 2,000 | 20260101 | 1.2 s | 11.4 MB | `edc3504f5555c7c1` (as before 13.7) | — |
| smoke | `content` | 500 | 20260101 | 6.6 s | 0.7 MB | `02bca55b07f1d86b` | — |
| smoke | `filters` | 2,000 | 20260101 | 1.2 s | 3.4 MB | `8a182b90be428a30` | — |
| smoke | `fonts` | 2,000 | 20260101 | 0.1 s | 2.6 MB | `b32183e5e6715155` | — |
| smoke | `repair` | 2,000 | 20260101 | 1.6 s | 3.8 MB | `587e08064d33f0c0` | — |
| smoke | `xfdf` | 2,000 | 20260101 | 0.2 s | 2.5 MB | `e8488f658ce3194e` | F1 |
| smoke | `worker` | 2,000 | 20260101 | 0.05 s | 0.2 MB | `76eb7dec9f3d0609` | — |
| smoke | `writer` | 300 | 20260101 | 6.0 s | 0.6 MB | `14cf81f099d8879b` | — |
| long | `parser` | 860 | 20260128 | 240.9 s | 1,120 MB | `f1384ac9ef96b375` | — |
| long | `content` | 38 | 20260128 | 46.0 s | 67 MB | `c1d53613ceb50391` | — |
| long | `filters` | 614 | 20260128 | 45.8 s | 445 MB | `f1159ec1d5096a5c` | — |
| long | `fonts` | 742 | 20260128 | 45.0 s | 890 MB | `d37c43ec6675cbb0` | — |
| long | `repair` | 153 | 20260128 | 45.3 s | 293 MB | `646cf059cc42ced1` | — |
| long | `xfdf` | 375 | 20260128 | 45.5 s | 642 MB | `3e4d9e15f84c8d62` | F1 |
| long | `worker` | 108 | 20260128 | 45.4 s | 139 MB | `5ff30fa2e5f29f78` | — |
| long | `writer` | 6 | 20260128 | 51.3 s | (host + marks) | `7a5c382816ad335b` | F5 |

Update 2026-12-05 (task 13.41): F1 is fixed (the XFDF export keeps a note's stored icon box), so the `xfdf` runs above now meet no known finding (smoke input hash unchanged, `e8488f658ce3194e`, known 0); the fuzzer counts a re-import that adds marks as a violation again.

Smoke in all: 12,800 iterations, 17.9 s; long in all: 2,896 iterations, 566 s. In a long run the
time limit ends each target, so its iteration counts and hashes depend on the machine's speed;
the smoke hashes do not.

## What to fuzz

All targets take one byte buffer, so libFuzzer's `LLVMFuzzerTestOneInput(data, size)` maps
onto them directly. In order of value:

| Target | Entry point | Notes |
|---|---|---|
| `fuzz_open` | `SafePdf.Api.openBytes` (strict, then with repair) | xref, object streams, encryption dictionaries, repair scan |
| `fuzz_render` | `openBytes` + `Api.renderPage` on page 0 at zoom 1/4 | content streams, fonts, images, shading; the slowest, largest surface |
| `fuzz_text` | `openBytes` + `Api.pageText` on the first pages | text layout, ToUnicode / CMap chains |
| `fuzz_lex` | `Core.Lex.lexAll`, `parseObjectAt` | cheap, high exec/s; finds runtime issues fast |
| `fuzz_filters` | the `SafePdf/Core/Filter/` decoders (Flate, LZW, ASCII hex/85, RunLength, predictors) and the `Quarantine/` image decoders (CCITT, DCT) on raw bytes, with a 1-byte selector prefix | structure-free, very high exec/s |
| `fuzz_xfdf` | the XFDF parser (`SafePdf.Shell.App.Xfdf.parse`) | the only non-PDF input format |
| `fuzz_capi` | `safepdf_open_bytes` + `safepdf_render` through `macos/safepdf_core.h` | exercises the hand-written C marshalling under ASan/UBSan |

Seeds: `Tests/adversarial/*.pdf`, `Tests/golden/**/*.pdf`, the generated fixtures under
`Tests/fixtures-*`, and (not redistributed; fetched by the build script from the manifest,
hash-verified) a few small files of the pinned corpus subset (`scripts/corpus/pinned.txt`).
A PDF dictionary (`/Type`, `/Filter`, `obj`, `endobj`, `stream`, `xref`, `trailer`, `startxref`,
operators `BT ET Tf Tj TJ cm re f S Do`, …) as `fuzz_*.dict` helps libFuzzer a lot.

## Harness shape

Two ways to get a libFuzzer binary; plan for (A), keep (B) as the fallback.

**(A) Lean `@[export]` + a C harness (preferred).** A new module `SafePdf/Shell/FuzzEntry.lean`
exports one function per target, e.g.

```lean
@[export safepdf_fuzz_open] def fuzzOpen (b : ByteArray) : UInt32 := …  -- 0 = ran, result discarded
```

and `fuzz/fuzz_open.c` initialises the runtime once (as `safepdf_init` does: `lean_initialize_runtime_module`,
the module initialiser of the closure, `lean_io_mark_end_initialization`), then per input
copies `data` into a `lean_alloc_sarray`, calls the export and `lean_dec`s the result.
The Lake side mirrors `target macosFfi` (task 11.1): a static library of the
`FuzzEntry` closure, linked by the OSS-Fuzz build with `$LIB_FUZZING_ENGINE`.

`fuzz_capi` needs a bytes-based open in the C API, which does not exist yet:
`safepdf_open` takes a path. Add `safepdf_open_bytes(const uint8_t *data, size_t len,
char **error)` over `Api.openBytes` (a small change to `SafePdf/Shell/Ffi.lean` and
`macos/safepdf_core.{h,c}`; useful for embedders anyway). Until then, `fuzz_capi` writes the
input to a temp file, which works but is slower.

**(B) Pure-Lean driver.** Keep `Tests/Fuzz/Main.lean` and run it under OSS-Fuzz as a
"blackbox" fuzzer. No coverage guidance; only worth it if (A) stalls.

## Build script outline (`projects/safe-pdf/build.sh`)

```bash
#!/bin/bash -eu
# Toolchain: elan pinned by commit (same as .github/workflows/ci.yml), then lean-toolchain.
curl -sSfL "https://raw.githubusercontent.com/leanprover/elan/$ELAN_REF/elan-init.sh" -o /tmp/elan-init.sh
echo "$ELAN_INIT_SHA256  /tmp/elan-init.sh" | sha256sum -c -
sh /tmp/elan-init.sh -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd "$SRC/safe-pdf"
elan toolchain install "$(cat lean-toolchain)"

# Lean -> C for the fuzz entry closure (lake's own clang compiles Lean's C output).
lake build fuzzEntry                      # -> .lake/build/lib/libsafepdffuzz.a
prefix="$(lean --print-prefix)"

# The harnesses with OSS-Fuzz's compiler and flags (sanitizers, coverage).
for t in open render text lex filters xfdf; do
  $CC $CFLAGS -I "$prefix/include" -c "fuzz/fuzz_$t.c" -o "$WORK/fuzz_$t.o"
  $CXX $CXXFLAGS "$WORK/fuzz_$t.o" .lake/build/lib/libsafepdffuzz.a \
    -L "$prefix/lib/lean" -lInit -lStd -lleanrt -lleancpp -lgmp -luv -lpthread -ldl \
    $LIB_FUZZING_ENGINE -o "$OUT/fuzz_$t"
  zip -j "$OUT/fuzz_${t}_seed_corpus.zip" Tests/adversarial/*.pdf
  cp fuzz/pdf.dict "$OUT/fuzz_$t.dict"
done
```

The Dockerfile starts `FROM gcr.io/oss-fuzz-base/base-builder`, `git clone`s the repo and
installs `curl`, `zip`. No network access at fuzz time.

## `project.yaml` draft

```yaml
homepage: "https://github.com/Beneficial-AI-Foundation/safe-pdf"
language: c          # the harnesses; the Lean code arrives as generated C
primary_contact: "<maintainer e-mail, to be chosen by the maintainers>"
main_repo: "https://github.com/Beneficial-AI-Foundation/safe-pdf"
fuzzing_engines:
  - libfuzzer
  - afl
sanitizers:
  - address
  - undefined
  # memory: needs every linked library MSan-instrumented, incl. libleanrt / libgmp / libuv;
  # leave out until the Lean runtime is rebuilt with -fsanitize=memory (blocker 3).
architectures:
  - x86_64
```

OSS-Fuzz accepts projects with a significant user base or critical role; a pre-release
viewer may be declined. The same harnesses then run under **ClusterFuzzLite** in our own CI
(GitHub Action `google/clusterfuzzlite`, same `build.sh` / Dockerfile), which needs no
acceptance and is the realistic first step.

## Blockers and open questions

1. **Lean runtime in the base-builder image.** Lean's release tarball ships its own `clang`
   and links Lean code against bundled `libc++`/glibc stubs (see `lakefile.lean` on Linux
   sysroots). The harness must instead be linked by OSS-Fuzz's clang with
   `$LIB_FUZZING_ENGINE`. Untested: whether `libleanrt.a`, `libInit.a`, `libStd.a` from the
   release link cleanly with the base image's clang/libc++, or whether Lean has to be built
   from source inside the image (slow: ~30 min, but cacheable).
2. **Coverage instrumentation of Lean code.** `lake` compiles the generated C with its own
   clang and flags; for coverage guidance the generated C (`.lake/build/ir/**/*.c`) must be
   compiled with `$CC $CFLAGS` (which carry `-fsanitize=fuzzer-no-link` and the sanitizer).
   Plan: take the `.c` files from `.lake/build/ir` after `lake build`, compile them in
   `build.sh` ourselves. Without that, libFuzzer only sees the harness, i.e. blackbox.
3. **Sanitizers.** ASan/UBSan should work on generated C plus a rebuilt runtime; with the
   prebuilt `libleanrt.a` only the harness and our objects are instrumented. MSan needs the
   whole runtime and `gmp`/`uv` instrumented: out of scope at first.
4. **Runtime initialisation cost.** Module initialisers of the whole closure run once per
   process (they build `Limits`, font tables, CMaps…); measure it. Fork mode / persistent
   mode keep it out of the per-input cost.
5. **Lean panics and `IO` errors.** The core has no `panic!`, but the runtime aborts on
   out-of-memory and on stack overflow; ClusterFuzz will (correctly) report those. Decide
   per class whether it is a bug (unbounded native recursion: yes) or an accepted limit.
6. **Timeouts vs `Limits`.** ClusterFuzz's default 25 s per input is far above our budgets,
   but `fuzz_render` at default limits can legitimately take seconds; pass a reduced
   `Limits` record in the fuzz entries (smaller decode budget, page size cap) so slow-unit
   reports mean real problems.
7. **Threading.** The C API requires `safepdf_thread_enter` off the main thread; libFuzzer
   calls the harness on the main thread, so no change is needed, but `-fork=N` / AFL
   persistent mode must be checked once.

## Steps

1. Add `safepdf_open_bytes` to the C API and `SafePdf/Shell/FuzzEntry.lean` with one export
   per target; a `fuzzEntry` Lake target modelled on `macosFfi`.
2. Write `fuzz/fuzz_*.c` and `fuzz/pdf.dict`; run them locally with clang `-fsanitize=fuzzer,address`.
3. ClusterFuzzLite in CI (a short PR-time run plus a nightly batch), via a `.clusterfuzzlite/`
   directory with the Dockerfile and `build.sh` above. (CI workflow changes go through a patch
   under `docs/`, since pushes cannot touch `.github/workflows/`.)
4. Once stable, file the OSS-Fuzz project (`projects/safe-pdf/` with `project.yaml`,
   `Dockerfile`, `build.sh`).
