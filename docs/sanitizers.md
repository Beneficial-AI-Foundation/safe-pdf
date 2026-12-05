# Sanitizers on the C around the core (task 13.11)

Review priority 6 of `docs/safety.md` §5: the hand-written C (`c/tk_shim.c`,
`c/worker_sandbox.c`, the macOS C API glue `macos/safepdf_*.c` and its C test programs) built
with AddressSanitizer (ASan) and UndefinedBehaviorSanitizer (UBSan) and run in CI, plus
hardening flags on the normal builds of the same files. Only **our** objects are
instrumented. This page records what that can and cannot see (the spike), how to run it, and
the results.

## 1. How to run

| Where | Command | What it covers |
|---|---|---|
| Linux | `scripts/sanitize.sh [--tests] [--no-viewer] [--no-glue] [--out DIR]` | `worker`, `worker-probe`, `viewer`, `viewer-dev` re-linked with instrumented `c/*.c`; the glue and `core_test`, `view_test`, `marks_test` over a pthread stand-in for libdispatch |
| macOS | `SAFEPDF_SANITIZE=1 macos/tests/run_all.sh` (or any `run*.sh`, or `macos/build.sh`) | the glue and all four C tests (`core_test`, `view_test`, `marks_test`, `select_test`) with Apple's clang and the real libdispatch |
| CI | job `sanitizers` (Linux); step "C API suites under ASan and UBSan" in job `macos` | both of the above; any report fails the job |

`scripts/sanitize.sh` never writes under `.lake/build`: it compiles our C with
`-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer -g -O1`
into `DIR` (default `.lake/sanitize`) and re-links the executables from the object files of
the normal build (the `.rsp` link lists Lake leaves in `.lake/build/bin`) through `leanc` with
`LEAN_CC=cc`, so the system compiler supplies the sanitizer runtime (the toolchain's bundled
clang has none). The unmodified test scripts then run in a shadow tree (`DIR/tree`: symlinks
to the sources, the sanitized executables in `.lake/build/bin`). Steps: canary (§2), a
report from inside the confined worker (§3), `scripts/worker-confinement-test.sh`, every
suite of `lake exe tests` (`--tests`), `scripts/viewer-smoke.sh`, the glue tests. On macOS
the scripts source `macos/tests/cflags.sh` and write to `macos/build/*-sanitize` (and
`macos/build/sanitize`), never over the normal objects.

## 2. The spike: what ASan and UBSan see when only our C is instrumented

**Where memory comes from.** Lean objects (constructors, closures, `Array`, `ByteArray`,
`String`, thunks) are allocated by the Lean runtime from its own heap: `lean_alloc_small_object`
→ `lean_alloc_small_object_core` / `mi_malloc` (the toolchain's `lean/config.h` defines
`LEAN_MIMALLOC`; mimalloc 3.4.5 is compiled into `libleanrt.a` under its own `mi_` names and
does **not** replace `malloc`). mimalloc takes its arenas from the OS with `mmap`. ASan never
sees those blocks: no redzones around them, no quarantine after `mi_free`, and the shadow of
the arenas stays "addressable". Everything else — our `malloc`/`strdup`, Tcl/Tk's allocations,
GMP limbs of big `Nat`/`Int`, libuv — goes through `malloc`, which ASan replaces process-wide.

**The canary** (`scripts/sanitize-canary.c`, step 1 of the script, linked with the
uninstrumented Lean runtime exactly like the real executables) pins this down:

| Case | Result |
|---|---|
| `memset` one byte past a `malloc`'d block | ASan: heap-buffer-overflow |
| read of a freed `malloc`'d block | ASan: heap-use-after-free |
| `1 << 40` on an `int` in our C | UBSan: shift exponent too large |
| one byte past a 16-byte `ByteArray` (`lean_alloc_sarray`) | **nothing** (lands in mimalloc's size class) |
| one byte past a 1 MiB `ByteArray` | **nothing** |
| read of a freed Lean constructor (`lean_dec_ref`, then `lean_ctor_get_uint64`) | **nothing** |
| `lean_array_set_core` out of range | `lean.h`'s own `assert` fires (our C is compiled without `NDEBUG`) |

A direct store one past a `malloc(16)` is caught too, but first by UBSan's object-size check
(gcc 14 knows `malloc`'d sizes at run time through `__builtin_dynamic_object_size`), which is
why the canary goes through `memset`. If a later toolchain makes a "nothing" case visible, the
script prints a note instead of failing.

**What this catches** in our C:

* overflows and use-after-free of `malloc`'d memory, by our code or by any intercepted libc
  call (`memcpy`, `memset`, `strlen`, `snprintf`, …) from anywhere, Tcl/Tk and the Lean
  runtime included — e.g. the copies out of Lean `ByteArray`s into `malloc`'d buffers for
  Swift (`macos/safepdf_core.c`), `strdup`'d error strings, `tcl_to_lean`'s buffer;
* stack and global overflows of our own variables (the seccomp filter array, `snprintf`
  buffers);
* undefined behaviour in our C and in the `lean.h` inline functions compiled into it
  (`lean_alloc_ctor`, `lean_box_uint32`, `lean_sarray_cptr`, …): shifts, signed overflow,
  misaligned or null pointers, out-of-range `bool`/`enum` loads, object-size violations;
* in the glue tests on Linux, leaks of `malloc`'d memory by the glue (LeakSanitizer).

**What it cannot catch:**

* any out-of-bounds access or use-after-free **of a Lean object**, by our C or by Lean code —
  `memcpy` from `lean_sarray_cptr(a)` past `lean_sarray_size(a)` reads mimalloc memory that is
  "addressable" to ASan; an interceptor checks only the `malloc`'d side of such a copy;
* reference-count errors (a missing `lean_inc`, a double `lean_dec_ref`): the block goes back
  to mimalloc and is reused silently;
* anything inside the Lean runtime, the Lean-generated C, Tcl/Tk or the system libraries,
  except through the interceptors (none of that code is instrumented);
* leaks of Lean objects (not `malloc`). LeakSanitizer does not scan mimalloc's arenas, so a
  `malloc`'d block referenced only from a Lean object looks leaked: GMP limbs of big-number
  constants are reported unless suppressed (`leak:__gmp_default_allocate`). In the confined
  worker LeakSanitizer cannot run at all (its stop-the-world needs `ptrace` and a non-thread
  `clone`, which the seccomp filter refuses and `PR_SET_DUMPABLE 0` forbids), so it is off
  there and in the viewer (Tcl/Tk's exit-time allocations would drown it).

**What covers the Lean heap instead:** the proofs (every proof-carrying index `a[i]'h`), the
assertions build (task 13.10, `lean.h`'s array asserts in the generated C), and the fuzzers.
Seeing Lean objects with ASan would need a Lean runtime rebuilt with mimalloc's
`MI_TRACK_ASAN` (or without `LEAN_MIMALLOC`), i.e. a custom toolchain: out of scope here.

**A side observation (not a sanitizer finding).** A failing `lean.h` assert calls the
runtime's `lean_notify_assert`, which prints "(C)ontinue, (A)bort/exit, (S)top/trap" and
**reads the answer from stdin** (end of input: abort). In the worker, stdin is the request pipe,
and the client sends the document's bytes over it. Our C objects keep those asserts (no
`NDEBUG`), as does the whole assertions build of task 13.10: a failing assert there would
consume a byte of the request stream, and a `C` would continue past the violation.

## 3. Making reports reachable from the confined worker

The client starts the worker with an **empty environment** (so `ASAN_OPTIONS` cannot be passed)
and **stderr discarded**, and after confinement the worker cannot open files. So the sanitizer
build links one more object (generated by the script, never part of a release):

* `__asan_default_options` / `__ubsan_default_options`: `halt_on_error=1`, `exitcode=86`,
  `detect_leaks=0`, `print_stacktrace=1`, `strict_string_checks=1`,
  `check_initialization_order=1`;
* a constructor that opens `DIR/logs/san/<exe>.<pid>.log` before `main` (so before
  confinement), moves it to a descriptor ≥ 20 (the viewer's bib-lean path reads an inherited
  fd 3), hands it to `__sanitizer_set_report_fd` of **each** runtime (gcc links ASan and UBSan
  as two libraries with separate report files; UBSan's lazy initialisation resets the report
  path through ASan's exported setter, which closes ASan's descriptor, so each runtime gets its
  own), and loads the symbolizer while `/proc/self/exe` is still readable.

Frames the confined process cannot symbolize (`(MODULE+0xOFFSET)`) are resolved afterwards
with `addr2line` into `<log>.sym`. The script's step 2 proves the path end to end: the
production worker, linked with `-Wl,--wrap=safepdf_worker_confine` and an overflow (ASan) or a
bad shift (UBSan) right after confinement, started like the client starts it (`env -i`, cwd
`/`), must exit 86 with a symbolized report naming the wrapper in its log.

## 4. Hardening flags on the normal builds

| Files | Flags | Where set |
|---|---|---|
| `c/worker_sandbox.c` (both variants), `c/tk_shim.c` | `-O2 -Wall -Wextra -fstack-protector-strong -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2 -Wformat -Wformat-security` | `lakefile.lean` (`ourCFlags`) |
| `macos/safepdf_*.c`, `macos/tests/*.c` | the same hardening flags after `-O2` | `macos/tests/cflags.sh` (`harden`), used by `macos/build.sh` and `macos/tests/run*.sh` |

`_FORTIFY_SOURCE` needs optimisation (`-O1`+; all these builds use `-O2`); `-U` first because
some compilers predefine it (Ubuntu's gcc: level 3). Checked on Linux: the objects reference
`__snprintf_chk`, `__stack_chk_fail` and `__stack_chk_guard` (`worker_sandbox.o`; `tk_shim.o`
has no fortifiable call, only the canary). The sanitizer builds leave the hardening out on
purpose: FORTIFY's checked functions (`__memcpy_chk`, …) are not ASan's interceptors and
would hide overflows from it.

## 5. Results

Linux aarch64 (Debian trixie, gcc 14.2, Tk 9.0), 2026-12-05, `scripts/sanitize.sh --tests`:

| Step | Result |
|---|---|
| canary | all 7 cases as in §2 |
| selftest | ASan and UBSan reports from the confined worker reached their logs, exit 86, symbolized |
| `worker-confinement-test.sh` | PASS (every probe denied in the sanitized confined child) |
| `lake exe tests` (`--tests`) | 49 suites PASS, the worker suites driving the sanitized worker |
| `viewer-smoke.sh` (Xvfb) | 39 passed, 0 skipped, 0 failed |
| glue: `core_test` / `view_test` / `marks_test` | 161 / 314 / 173 checks, 0 failures (LeakSanitizer on) |
| sanitized processes | viewer 50, viewer-dev 2, worker 246 (the glue tests' included), worker-probe 6 |
| sanitizer reports | 0 from our objects in the executables |

Wall time 4 min 31 s on 8 cores (the build of the normal targets excluded); peak RSS 0.8 GB.
The same run without `--tests` and the viewer, with `SAFEPDF_SANITIZE_CC=clang` (Debian clang
19.1.7, one combined runtime, `-fsanitize=function` included): all steps pass, no report.

**Findings.**

1. `macos/tests/marks_test.c` (test code, not the glue): `strstr` on the buffer returned by
   `safepdf_marks_xfdf_export`, which is a length-delimited `safepdf_marks_bytes`, not a
   NUL-terminated string — an out-of-bounds read past the 613-byte `malloc` block (ASan,
   `strict_string_checks=1`; without it the interceptor stops at the first match, which is
   why it went unnoticed). The glue and the Swift caller (`Data(bytes:count:)`) use the size
   correctly. Fixed in the test (`bytes_contain`, a bounded search).
2. gcc's `-Wmisleading-indentation` on the `EMIT` macro of `c/worker_sandbox.c` (an `if` and
   the next statement on one line after expansion): braces added, no behaviour change.

Nothing else was reported by either sanitizer in `c/worker_sandbox.c`, `c/tk_shim.c` or the
three glue files exercised on Linux.

macOS: not run here (no macOS machine); the `macos` CI job runs
`SAFEPDF_SANITIZE=1 macos/tests/run_all.sh`. On Linux the four glue files compile without
warnings against a libdispatch stub, with the hardening flags and with the sanitizers, and
three of the four tests run (above); `select_test` needs blocks and runs only on macOS.
