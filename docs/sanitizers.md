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
`-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer -g -O1
-U_FORTIFY_SOURCE` (§3 says why the last) into `DIR` (default `.lake/sanitize`) and re-links the executables from the object files of
the normal build (the `.rsp` link lists Lake leaves in `.lake/build/bin`) through `leanc` with
`LEAN_CC=cc`, so the system compiler supplies the sanitizer runtime (the toolchain's bundled
clang has none). The unmodified test scripts then run in a shadow tree (`DIR/tree`: symlinks
to the sources, the sanitized executables in `.lake/build/bin`). Steps: canary (§2), a
report from inside the confined worker (§3), `scripts/worker-confinement-test.sh`, every
suite of `lake exe tests` (`--tests`), `scripts/viewer-smoke.sh`, the glue tests (with
`SAFEPDF_TIME_SCALE=4` unless set: the instrumented binaries are slower, so the time bounds and
worker deadlines are multiplied; task 13.c5). On macOS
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

**A side observation (not a sanitizer finding), fixed by task 13.62.** A failing `lean.h`
assert called the runtime's `lean_notify_assert`, which prints "(C)ontinue, (A)bort/exit,
(S)top/trap" and **reads the answer from stdin**; in the worker, stdin is the request pipe. Our
C and the whole assertions build of task 13.10 now abort instead, without reading anything: §6.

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
`/`), must exit 86 with a symbolized report naming the wrapper in its log. The two faults are
two executables (`worker-selftest-asan`, `worker-selftest-ubsan`), each run and checked on its
own, so `halt_on_error` in one never hides the other's report.

The ASan fault is a one-byte store one past a 16-byte `malloc` block, through a `volatile`
pointer, and must be reported as `heap-buffer-overflow` (task 13.c2). Two forms that looked
equivalent are not:

* `memset(p, 0, n + 1)` passed on Debian's gcc 14 but failed on the x86_64 CI runner (Ubuntu
  24.04, gcc 13.3): Ubuntu's gcc predefines `_FORTIFY_SOURCE=3` at `-O1`, `memset` then comes
  from `string_fortified.h`, gcc instruments it inline and reports the **start** of the
  17-byte range, whose shadow is addressable, so ASan classifies it `unknown-crash`. Debian's
  gcc 14 with `-D_FORTIFY_SOURCE=3` does the same; without it the call goes through ASan's
  interceptor, which reports the first bad byte. Reproduced on aarch64 in an `ubuntu:24.04`
  container with the runner's gcc, so this is the distribution default, not the architecture.
  The sanitizer compiles now pass `-U_FORTIFY_SOURCE` (§4: FORTIFY's checked functions are
  not ASan's interceptors), so every distribution builds the same instrumented code.
* `p[n] = 1` on the pointer `malloc` returned is caught first by UBSan's `object-size` check
  ("store to address … with insufficient space"), which with `halt_on_error` ends the process
  before ASan sees it; the `volatile` pointer hides the allocation size from it.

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

**macOS: `use_sigaltstack=0` and common symbols (task 13.c1).** The first CI run of the step
(macOS 26 runner, Xcode 26.6, Apple clang with the clang 21 ASan runtime) failed twice over:

1. `core_test`, `marks_test` and `select_test` died with `AddressSanitizer failed to
   deallocate 0x20000 (131072) bytes at address 0x…800 (error code: 22)`, `Failed to munmap`,
   `CHECK failed: sanitizer_common.cpp:81 "unable to unmmap"` (no stack); `view_test`, the one
   test that starts no Lean thread, passed (314 checks). Cause: every Lean runtime thread
   (`lean::lthread::imp::_main`, e.g. the task manager's workers) installs an alternate signal
   stack of `malloc(SIGSTKSZ)` bytes (`lean::stack_guard`; `SIGSTKSZ` is 128 KiB = `0x20000`
   on macOS, 16 KiB on Linux aarch64) and at the end disables it (`SS_DISABLE`) and frees it.
   With `use_sigaltstack=1` (the default) ASan's thread teardown (`AsanThread::Destroy` →
   `UnsetAlternateSignalStack`) calls `sigaltstack` and `munmap`s whatever stack it reports,
   assuming it is its own `mmap`. XNU keeps `ss_sp`/`ss_size` of a disabled stack, so ASan
   unmaps the runtime's block — `malloc`'d by ASan's allocator, not page-aligned (`…800`):
   `EINVAL` (22), and the failed unmap is fatal. Linux zeroes both fields on `SS_DISABLE`
   (ASan then unmaps nothing), which is why the Linux glue runs pass. Reproduced on Linux with
   a thread that leaves a `malloc`'d alternate stack installed (clang 19: the same message,
   `0x4000` bytes, error code 22; with `ASAN_OPTIONS=use_sigaltstack=0`: clean exit).
   **Fix:** `macos/tests/cflags.sh` appends `use_sigaltstack=0` to `ASAN_OPTIONS` (unless the
   caller sets `use_sigaltstack` explicitly). ASan then neither installs nor removes alternate
   stacks; the cost is that a stack overflow in our C is reported as a plain crash rather than
   by ASan (the Lean threads keep the runtime's own stack-overflow handler). Nothing else is
   given up.
2. `run_all.sh`'s duplicate-symbol check listed `____asan_globals_registered`: ASan's Mach-O
   instrumentation gives every object a hidden **common** symbol of that name (`nm` type `C`;
   the flag that makes the global registration run once per image), which the linker merges.
   The check now leaves common symbols out (and prints them); the normal build has none
   (`-fno-common` is clang's default). Checked on Linux with Mach-O objects from
   `clang -target arm64-apple-macos15 -fsanitize=address,undefined` and `llvm-nm`: the old
   filter reports exactly that symbol, the new one nothing, and a real duplicate function is
   still reported.

The sanitizer run of `run_all.sh` now starts by printing the macOS and SDK versions, the
compiler, the ASan runtime's path, the flags, `ASAN_OPTIONS`, `UBSAN_OPTIONS` and the Lean
version. Expected CI output: `run_all.sh: ASAN_OPTIONS=…:use_sigaltstack=0`, the four
`run*.sh … passed` lines, `common symbols not counted (merged by the linker):
____asan_globals_registered`, and `run_all.sh: ok (…) [sanitizers]`. Any report then is a real
ASan/UBSan finding in the glue or the tests (or the next platform quirk), not this one.

## 6. A failed assertion never reads stdin (task 13.62)

**Where the prompt comes from.** Not glibc: its `assert` prints and aborts. `lean.h` defines
its own `assert` when nothing defined one before (`#ifndef assert`) and `NDEBUG` is off: a call
to `lean_notify_assert(file, line, cond)` in the runtime (`libleanrt.a`, `debug.cpp.o`). In the
Lean 4.36.0 runtime (disassembled; the C++ source is not shipped) that function calls
`lean::notify_assertion_violation` (prints "LEAN ASSERTION VIOLATION", file, line, condition on
stderr) and then, unconditionally, `lean::invoke_debugger`, which loops on
`std::cin >> c` (whitespace skipped; libc++'s `cin` reads through stdio's `stdin`, so one call
pulls up to a buffer's worth of the pipe):

| Answer read | Effect |
|---|---|
| `C` / `c` | returns: execution **continues past the violated assertion** |
| `G` / `g` | `system("gdb -nw /proc/<pid>/exe <pid>")`, then continues; in the confined worker `system` cannot fork, "ERROR STARTING GDB" and abort |
| `A` / `a` | `exit(1)` (atexit handlers run) |
| `S` / `s`, end of input, read error | `abort()` |
| anything else | "INVALID COMMAND", prompt again, read the next byte |

There is no runtime option or environment variable to switch it off (4.36 has no
`enable_debug_dialog`; nothing is consulted before the read), and fd 0 cannot be closed or
replaced for it in the worker, whose requests are streamed over stdin for its whole life. The
prebuilt libraries (`libInit`, `libStd`, `libLean`, `libleancpp`, `libleanrt`, …) never
reference `lean_notify_assert` (release builds); the runtime's own internal checks only print
(`notify_assertion_violation`) and then panic. So the prompt is reachable only from objects
compiled with `lean.h`'s live `assert`.

**Which builds had it** (before the fix; objects referencing `lean_notify_assert`):

| Build | Interactive asserts | stdin |
|---|---|---|
| release `worker`, `worker-probe` | none by luck: Lake's `-DNDEBUG` for the generated C; `worker_sandbox.o` (no `NDEBUG`) had every assert of the inline functions it uses folded away at `-O2` — no source-level guarantee | the request pipe |
| release `viewer`, `viewer-dev` | `tk_shim.o` (1 object) | the terminal or launcher's |
| `inspect`, `tests`, `fuzz`, `extract` | none | — |
| assertions build (13.10) | every generated object (safe-pdf 169/172, jpeg2000 47/47) and our C, the `worker` included | the request pipe (worker) |
| sanitizer build (13.11) | `tk_shim.o` (`worker_sandbox.o`: none at `-O1`, again by luck) | the viewer's |
| macOS C API glue (`macos/safepdf_*.c`) | compiled without `NDEBUG`; each file includes `c/safepdf_assert.h` first (task 13.65), so its asserts abort | none (was: `/dev/null` from Finder, the terminal otherwise) |

**Reproducer** (`scripts/assert-abort-test.sh`, control step): the production worker linked with
`-Wl,--wrap=safepdf_worker_confine` and `scripts/assert-abort-probe.c`, which right after the
real confinement fails `lean_array_get_core`'s `assert(i < lean_array_size(o))`. Started like
the client starts it (`env -i`, cwd `/`) with 64 `C` bytes on its stdin pipe, the
`lean.h`-assert build printed the prompt, read **all 64 bytes**, continued ("CONTINUED past a
failed assertion") and then served the rest of the pipe (`CCCC` taken as a frame header,
oversized, exit 2).

**The fix: `c/safepdf_assert.h`.** Included before `lean.h` (or with `-include`), it defines
`assert` first, so `lean.h` keeps it: on failure it writes the same lines ("LEAN ASSERTION
VIOLATION", file, line, condition, "non-interactive abort") with `write(2)` and calls `abort()`
(SIGABRT; in the confined worker its handler adds "SIGABRT: the runtime aborted" and re-raises).
Nothing is read. With `NDEBUG` it expands to nothing, as before. Header-only (no extra object in
any link); it declares `write` itself when no C library headers are available, because the
toolchain's bundled clang (which compiles the generated C) ships none.

* **Our C** (`c/worker_sandbox.c`, `c/tk_shim.c`) includes it first, in every build (release,
  sanitizer, assertions). Release keeps these asserts live rather than compiling them out with
  `-DNDEBUG`: a check that aborts is safer than none, and they cost nothing measurable. The
  lakefile traces the header for these objects (`ourCTrace`).
* **The assertions build** force-includes it into every compile of the generated C: the
  lakefile's `-Kasserts=1` for this package (`-UNDEBUG -include <dir>/c/safepdf_assert.h`) and
  `scripts/asserts.sh`'s `CCC_OVERRIDE_OPTIONS` (`+-include…`) for the `jpeg2000` dependency.
  Its build check now requires objects of both packages to contain `safepdf_assert_fail` and
  none to reference `lean_notify_assert`.
* The release generated C is unchanged (`-DNDEBUG`, no asserts).

**The test** (`scripts/assert-abort-test.sh [--no-build] [--build-dir DIR]`, ~2 s after a
build; harness `scripts/assert-stdin-check.py`):

1. *scan*: no object in any executable's link list (`.lake/build/bin/*.rsp`) references
   `lean_notify_assert` — together with the prebuilt libraries never doing so, no path of the
   built executables reaches the prompt;
2. *abort*: the probe compiled like `c/worker_sandbox.c` (our C flags, the header) in the
   confined production worker, 64 `C` bytes on stdin, the pipe's write end kept open: the worker
   must die of SIGABRT, print the violation, never the prompt, and leave all 64 bytes unread;
3. *control*: the probe without the header must still continue (the hazard; a note, not a
   failure, if a later runtime stops prompting).

It runs as step 2b of `scripts/sanitize.sh` (CI job `sanitizers`; plus the reference check on
the instrumented objects) and as stage 1b of `scripts/asserts.sh` on the assertions build (CI
job `asserts`), whose rig (`assert-rig array|bytes`) also runs with 64 `C` bytes on stdin and
must abort with them unread. Not covered: a new C file that includes `lean.h` without the header
is caught by the scan once its object is in a link list; the macOS glue is outside the
Lake link lists, so `assert-abort-test.sh` (step 1b) compiles the four glue files on Linux and
scans them (and any `macos/build` objects) for `lean_notify_assert`; each includes the header
itself (`#include "../c/safepdf_assert.h"`, independent of build flags).

**Results** (Linux aarch64, 2026-12-05): release build — 257 objects in 8 link lists, 0
referencing `lean_notify_assert`, 3 with live asserts (our C); abort: SIGABRT, 64/64 bytes
unread; control: prompt, 64 bytes consumed, continued. Assertions build — objects with live
asserts safe-pdf 187/192, jpeg2000 47/47, interactive 0/192 and 0/47; 241 objects in its link
lists, 0 interactive; `assert-rig array` and `bytes` aborted (SIGABRT) with 64/64 bytes unread;
the confined assertions-built worker aborted likewise. `scripts/sanitize.sh` step 2b passes, the
instrumented `worker_sandbox.o`, `worker_sandbox_probe.o` and `tk_shim.o` reference no
`lean_notify_assert`.

## 7. A worker that misses its deadline (task 13.c7)

The CI job `sanitizers` (x86_64, Ubuntu 24.04, gcc 13.3, Tk 8.6) failed three times in the
smoke case `1n m9`, run `four`: after the XFDF import the page render got no answer within the
worker deadline (80 s at `SAFEPDF_TIME_SCALE=4`), and the client killed the worker with
`SIGKILL`, which leaves nothing behind. Not reproduced elsewhere: the full run on Debian
aarch64 (gcc 14, Tk 9.0), a full run in an `ubuntu:24.04` aarch64 container (gcc 13.3, Tk
8.6.14, `_FORTIFY_SOURCE=3`, only `fonts-urw-base35`: the CI's packages), the same limited to
two CPUs (`docker --cpus 2`), and 12 repeated `m9` runs on the four-page fixture in that
container, four at a time: the imported page answered in 5–6 ms every time. (In the container
`1s opensettings` fails, before and after this change, and passes in CI: an environment
difference of the container, not this case.)
There is no x86_64 emulation on the development machine (no binfmt; Docker `--platform
linux/amd64` fails with "exec format error"). So the sanitizer run now makes such a failure
explain itself:

* **Which request, and what the process was doing** (the viewer's stderr, so the smoke log and
  `logs/viewer.log`): smoke mode (`SessionConfig.logStops`) logs every worker stopped for the
  deadline — `safe-pdf worker client: worker PID missed the deadline: no answer within N ms to
  WHAT; it was running (/proc: name … state …, wchan …, threads …, syscall …); stopped: …; exit
  status …`. `WHAT` names the request (`render page 0 zoom 177/64 rotation 0`, request id,
  document id, priority, time queued, the session's spawns/timeouts/kills), or "the openDoc (B
  bytes) of document D in a newly spawned worker, for …" when the open of a fresh worker was
  overdue. `/proc/PID/stat`'s name tells a confined worker (`(worker)`) from a forked child
  that never reached `exec` (the viewer's name); `syscall` is readable only before the worker
  confines itself (it is then non-dumpable). A worker that had already exited while its output
  never ended would be a client-side fault, and the line says so.
* **Where the worker was stuck** (its sanitizer log): with `SAFEPDF_WORKER_ABORT_FIRST_MS`
  (set by `scripts/sanitize.sh`, default 10 000) the viewer's smoke mode
  (`SessionConfig.abortFirstMs`, `Client.stopOverdue`) sends the overdue worker `SIGABRT`
  (through `kill -ABRT`: Lean's `Child.kill` only sends `SIGKILL`), waits up to that long for
  it to end, then `SIGKILL`s it. The worker's `SIGABRT` handler (`c/worker_sandbox.c`, installed
  at confinement) calls the weak `safepdf_san_abort_hook`, defined only in the sanitizer
  build's generated `san_options.c`: it writes a marker line (`SIGABRT sent by another process
  (the client stopping an overdue request)` or `raised in this process (abort)`), the
  interrupted program counter, symbolized, and `__sanitizer_print_stack_trace()` of the
  **request thread** into `logs/san/worker.PID.log` (`.sym` resolves the Lean frames offline).
  The request thread is the one that called `confine`: Lean's `main` runs on its own thread
  (`lean_run_main` → `run_with_thread_stack`), and the kernel delivers a signal sent to the
  process to its first thread, which only waits in `pthread_join` — the hook forwards the
  signal there once (`tgkill`). ASan's slow unwinder crosses the signal frame. Release builds
  link no hook: the symbol is null and the handler is unchanged.
* `scripts/sanitize.sh` counts a log that holds only such stacks as a diagnostic ("worker
  stacks at SIGABRT"), prints its marker lines and the frames below the hook, and keeps it; it
  is not a sanitizer report (the step that hit the deadline fails by itself). The smoke's own
  stall cases (12.2c, 13.14a, 13.14b) end five workers this way in every run, which exercises
  the path: their stacks end in the stall hook's sleep (`TestHooks.beforeRequest` →
  `lean_dbg_sleep` → `nanosleep`; checked with gcc 14 on Debian and gcc 13 in the Ubuntu
  container), and the script fails (`stop-diagnostics`) when the smoke ran and none did.
* When the viewer step fails, the smoke's text state files (`m9.txt` and the others, not the
  photos) are kept in `logs/smoke/` (`SAFEPDF_SMOKE_SAVE_TXT`). `m9.txt` now also records
  `removed-page` (how long the four deletions' previews took and what the page shows: no
  pixels left could also mean no page) and `imported-sessions` (the import's time, whether a
  preview is shown, each session's spawns, timeouts, kills and document).

Everything lands in the uploaded artifact `sanitizers` (`${{ runner.temp }}/sanitize/logs/`,
unchanged: `logs/san/` was always inside it, but a killed worker wrote nothing, so empty logs
were deleted and the directory was not uploaded).
