#!/usr/bin/env bash
# Sanitizer build of the hand-written C around the core (task 13.11; docs/sanitizers.md).
# Run from anywhere:
#   scripts/sanitize.sh [--no-build] [--out DIR] [--no-viewer] [--no-glue] [--tests]
#
# Compiles c/worker_sandbox.c (twice: production and -DSAFEPDF_WORKER_PROBE) and c/tk_shim.c
# with -fsanitize=address,undefined into DIR (default .lake/sanitize), and re-links `worker`,
# `worker-probe`, `viewer`, `viewer-dev` and `viewer-test` there from the object files of the normal build
# (the `.rsp` link lists Lake leaves in .lake/build/bin), with the sanitizer runtime. Only our
# C objects are instrumented: the Lean-generated C, the Lean runtime and Tcl/Tk are not
# (docs/sanitizers.md says what that can and cannot see). The normal build is never changed:
# nothing is written under .lake/build. Then runs, logging each step to DIR/logs:
#   1. canary  scripts/sanitize-canary.c: proves ASan and UBSan are live in a binary linked
#              with the Lean runtime, and pins down the Lean-heap blind spot;
#   2. selftest the production `worker`, confined as the client starts it, with an injected
#              heap overflow (ASan) or bad shift (UBSan) right after confinement (linker
#              --wrap): each report must reach the log, symbolized;
#   2b. no-prompt  task 13.62: scripts/assert-abort-test.sh on the normal build (no linked
#              object references the runtime's interactive lean_notify_assert; a confined
#              worker whose assert fails with `C` bytes on stdin aborts and leaves them unread),
#              and the same reference check on the instrumented objects of our C;
#   3. confinement  scripts/worker-confinement-test.sh on the sanitized worker and probe;
#   4. tests   (only with --tests) every suite of `lake exe tests`, its workers sanitized;
#   5. viewer  scripts/viewer-smoke.sh on the sanitized viewer, viewer-dev and worker (skipped
#              with --no-viewer or without Tk's pkg-config file);
#   6. glue    the macOS C API glue on Linux (skipped with --no-glue): macos/safepdf_core.c,
#              safepdf_view.c, safepdf_marks.c and the C tests core_test, view_test, marks_test,
#              instrumented, over libsafepdfffi.a and a pthread stand-in for libdispatch
#              (macos/tests/linux/), talking to the sanitized worker. LeakSanitizer is on here
#              (no seccomp), with two suppressions: GMP limbs of Lean big numbers (only Lean-heap
#              objects point at them, and LSan does not scan the Lean heap) and the stand-in's
#              semaphores and queues (never freed by design; the tests do not release theirs).
#              select_test needs blocks (dispatch_apply with ^{}) and runs only on macOS.
# Steps 3-5 run the unmodified scripts in a shadow tree (DIR/tree: symlinks to the sources
# and a .lake/build/bin holding the sanitized executables), so they pick the sanitized
# binaries up by their usual paths.
#
# Every sanitized process writes its reports to DIR/logs/san/<exe>.<pid>.log: the file is
# opened before confinement (a constructor in a sanitizer-only object), because the client
# starts the worker with an empty environment (no ASAN_OPTIONS) and stderr discarded, and the
# confined worker cannot open files. The options are compiled in for the same reason:
# halt_on_error, exit code 86, no leak check (LeakSanitizer's stop-the-world needs ptrace
# and a non-thread clone, which the worker's seccomp filter refuses).
# Task 13.c7 (docs/sanitizers.md section 7): a worker that misses a deadline in the viewer smoke
# is stopped with SIGABRT first (SAFEPDF_WORKER_ABORT_FIRST_MS); a hook in the same object then
# writes the request thread's stack to its log. Logs holding only such stacks are listed as
# diagnostics, not reports; the viewer's stderr names the request that was outstanding.
# Exit status: 0 when every step passed and no sanitizer report was written, 1 otherwise,
# 2 on a usage or setup error.
#
# Linux only (the macOS glue's sanitizer mode is SAFEPDF_SANITIZE=1 macos/tests/run_all.sh).
# Needs a C compiler whose -fsanitize=address,undefined links (Debian/Ubuntu: gcc with
# libasan/libubsan, the default; or SAFEPDF_SANITIZE_CC=clang with compiler-rt).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"
cd "$repo"   # a relative --out DIR is relative to the repository

build=1
out="$repo/.lake/sanitize"
viewer=1
glue=1
tests=0
while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) build=0 ;;
    --out) shift; out="$1" ;;
    --no-viewer) viewer=0 ;;
    --no-glue) glue=0 ;;
    --tests) tests=1 ;;
    *) echo "usage: $0 [--no-build] [--out DIR] [--no-viewer] [--no-glue] [--tests]" >&2; exit 2 ;;
  esac
  shift
done

if [ "$(uname -s)" != Linux ]; then
  echo "sanitize.sh: Linux only (macOS: SAFEPDF_SANITIZE=1 macos/tests/run_all.sh)" >&2
  exit 2
fi
mkdir -p "$out"
out="$(cd "$out" && pwd)"
case "$out" in
  "$repo/.lake/build"|"$repo/.lake/build/"*) echo "sanitize.sh: --out must not be inside .lake/build" >&2; exit 2 ;;
esac

cc="${SAFEPDF_SANITIZE_CC:-cc}"
prefix="$(lean --print-prefix)"
obj="$out/obj"
bin="$out/tree/.lake/build/bin"
logs="$out/logs"
san_logs="$logs/san"
rm -rf "$obj" "$logs" "$out/tree" "$out/bin" "$out/glue"
mkdir -p "$obj" "$logs" "$san_logs" "$out/bin"

# -U_FORTIFY_SOURCE: Ubuntu's gcc predefines level 3 at -O1 and above (Debian's does not). Its
# checked string functions are not ASan's interceptors, and gcc's inline instrumentation of a
# fortified memset reports the start of the range ("unknown-crash"), not the first bad byte.
san=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer -g -O1
  -U_FORTIFY_SOURCE)
cflags=(-fPIC -Wall -Wextra -I "$prefix/include")

# 0. The compiler must build and run an instrumented program.
printf 'int main(void) { return 0; }\n' > "$obj/probe.c"
if ! "$cc" "${san[@]}" "$obj/probe.c" -o "$obj/probe" 2>"$obj/probe.log" || ! "$obj/probe"; then
  cat "$obj/probe.log" >&2
  echo "sanitize.sh: $cc cannot build with -fsanitize=address,undefined (Debian/Ubuntu: install gcc's libasan and libubsan, or set SAFEPDF_SANITIZE_CC=clang with compiler-rt)" >&2
  exit 2
fi
echo "sanitize.sh: compiler $("$cc" --version | head -n 1)"

have_tk=0
if [ "$viewer" = 1 ] && command -v pkg-config >/dev/null 2>&1 && pkg-config --exists tk; then
  have_tk=1
fi
exes=(worker worker-probe)
if [ "$have_tk" = 1 ]; then exes+=(viewer viewer-dev viewer-test); fi

# 1. The normal build (it writes the .rsp link lists the re-link below reads).
if [ "$build" = 1 ]; then
  lake build "${exes[@]}" inspect tests
  [ "$glue" = 0 ] || lake build macosFfi
fi
for e in "${exes[@]}"; do
  [ -f "$repo/.lake/build/bin/$e.rsp" ] || { echo "sanitize.sh: no .lake/build/bin/$e.rsp (run without --no-build)" >&2; exit 2; }
done

# 2. Our C objects, instrumented.
"$cc" "${san[@]}" "${cflags[@]}" -c c/worker_sandbox.c -o "$obj/worker_sandbox.o"
"$cc" "${san[@]}" "${cflags[@]}" -DSAFEPDF_WORKER_PROBE -c c/worker_sandbox.c -o "$obj/worker_sandbox_probe.o"
if [ "$have_tk" = 1 ]; then
  # shellcheck disable=SC2046
  "$cc" "${san[@]}" "${cflags[@]}" $(pkg-config --cflags tk) -c c/tk_shim.c -o "$obj/tk_shim.o"
fi

# The sanitizer-only object: compiled-in options and the report file (see the header).
cat > "$obj/san_options.c" <<'EOF'
/* Generated by scripts/sanitize.sh: linked only into the sanitizer build. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
static int safepdf_san_fd = -1; /* this process's report file (the constructor below) */
const char *__asan_default_options(void) {
  return "detect_leaks=0:halt_on_error=1:exitcode=86:print_summary=1:"
         "strict_string_checks=1:check_initialization_order=1";
}
const char *__ubsan_default_options(void) { return "print_stacktrace=1:halt_on_error=1:exitcode=86"; }
typedef void (*safepdf_set_fd_fn)(void *);
typedef void (*safepdf_sym_fn)(void *, const char *, char *, size_t);
/* Send one runtime's reports to fd and load its symbolizer and module list now: the confined
 * worker cannot open /proc/self/maps or its own executable later. */
static void safepdf_san_route(void *h, int fd) {
  safepdf_set_fd_fn set = (safepdf_set_fd_fn)dlsym(h, "__sanitizer_set_report_fd");
  safepdf_sym_fn sym = (safepdf_sym_fn)dlsym(h, "__sanitizer_symbolize_pc");
  if (set != NULL) set((void *)(intptr_t)fd);
  if (sym != NULL) {
    char buf[256];
    sym(__builtin_return_address(0), "%p %F %L", buf, sizeof buf);
  }
}
__attribute__((constructor)) static void safepdf_san_report_file(void) {
  char p[4096];
  snprintf(p, sizeof p, "%s/%s.%ld.log", SAFEPDF_SAN_LOG_DIR, SAFEPDF_SAN_EXE, (long)getpid());
  int fd = open(p, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0644);
  if (fd < 0) return;
  /* Above the low descriptors, which the programs may inherit or use. */
  int hi = fcntl(fd, F_DUPFD_CLOEXEC, 20);
  if (hi >= 0) { close(fd); fd = hi; }
  /* gcc links ASan and UBSan as two libraries, each with its own report file (clang: one
   * runtime, and the dlopen below finds nothing). Each gets its own descriptor: UBSan's
   * lazy initialisation at its first report resets the report path through the exported
   * (ASan's) __sanitizer_set_report_path, which closes ASan's descriptor. */
  safepdf_san_route(RTLD_DEFAULT, fd);
  void *ub = dlopen("libubsan.so.1", RTLD_LAZY | RTLD_NOLOAD);
  if (ub != NULL) {
    int fd2 = fcntl(fd, F_DUPFD_CLOEXEC, 20);
    if (fd2 >= 0) safepdf_san_route(ub, fd2);
  }
  safepdf_san_fd = fd;
}

/* Task 13.c7: where a worker was when it got SIGABRT. c/worker_sandbox.c's SIGABRT handler
 * (installed at confinement) calls this hook when it is linked (only here). The viewer's smoke
 * mode, under this script, stops a worker that missed its deadline with SIGABRT before it
 * kills it (SAFEPDF_WORKER_ABORT_FIRST_MS), so the log names the request's stuck frame. Writes
 * a marker line (who sent the signal), the interrupted program counter, and the stack of the
 * thread that serves the requests (`serving_tid`, the thread that confined the worker: Lean's
 * `main` thread, not the process's first thread, which the kernel prefers for a signal sent to
 * the process and which only waits for it); ASan's slow unwinder crosses the signal frame. A
 * signal that landed on another thread is forwarded once to the serving thread. A runtime
 * abort() (raised in the process itself) is logged the same way. */
#include <signal.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <ucontext.h>
void __sanitizer_print_stack_trace(void);
void __sanitizer_symbolize_pc(void *pc, const char *fmt, char *out, size_t n);
static void safepdf_san_put(const char *s) {
  if (safepdf_san_fd >= 0) { ssize_t w = write(safepdf_san_fd, s, strlen(s)); (void)w; }
}
static uintptr_t safepdf_san_pc(void *uctx) {
  if (uctx == NULL) return 0;
#if defined(__x86_64__)
  return (uintptr_t)((ucontext_t *)uctx)->uc_mcontext.gregs[REG_RIP];
#elif defined(__aarch64__)
  return (uintptr_t)((ucontext_t *)uctx)->uc_mcontext.pc;
#else
  return 0;
#endif
}
static void safepdf_san_head(siginfo_t *info, long serving, const char *note) {
  char b[768];
  long tid = (long)syscall(SYS_gettid), pid = (long)getpid();
  int code = info != NULL ? info->si_code : 0;
  long from = info != NULL ? (long)info->si_pid : 0;
  snprintf(b, sizeof b, "safe-pdf worker (sanitizer build): SIGABRT %s: si_code %d, sender pid %ld; "
           "on thread %ld of process %ld (request thread %ld)%s\n",
           code == SI_USER && from != pid ? "sent by another process (the client stopping an overdue request)"
                                          : "raised in this process (abort)",
           code, from, tid, pid, serving, note);
  safepdf_san_put(b);
}
static void safepdf_san_stack(void *uctx) {
  char b[768], sym[512];
  uintptr_t pc = safepdf_san_pc(uctx);
  snprintf(sym, sizeof sym, "?");
  if (pc != 0) __sanitizer_symbolize_pc((void *)pc, "%p %F %L", sym, sizeof sym);
  snprintf(b, sizeof b, "safe-pdf worker (sanitizer build): interrupted at %s\n"
           "safe-pdf worker (sanitizer build): stack of that thread (the first frames are this handler):\n", sym);
  safepdf_san_put(b);
  __sanitizer_print_stack_trace();
  safepdf_san_put("safe-pdf worker (sanitizer build): end of stack\n");
}
static volatile long safepdf_san_serving = 0;
static void safepdf_san_on_serving(int sig, siginfo_t *info, void *uctx) {
  safepdf_san_head(info, safepdf_san_serving, " (forwarded)");
  safepdf_san_stack(uctx);
  raise(sig); /* SA_RESETHAND: the default action now ends the process */
}
void safepdf_san_abort_hook(int sig, siginfo_t *info, void *uctx, long serving_tid);
void safepdf_san_abort_hook(int sig, siginfo_t *info, void *uctx, long serving_tid) {
  long tid = (long)syscall(SYS_gettid), pid = (long)getpid();
  if (serving_tid <= 0 || tid == serving_tid) {
    safepdf_san_head(info, serving_tid, "");
    safepdf_san_stack(uctx);
    return; /* the handler re-raises: the process ends */
  }
  safepdf_san_head(info, serving_tid, ": forwarding it to the request thread");
  safepdf_san_serving = serving_tid;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = safepdf_san_on_serving;
  sa.sa_flags = SA_SIGINFO | SA_RESETHAND;
  sigemptyset(&sa.sa_mask);
  if (sigaction(sig, &sa, NULL) != 0 || syscall(SYS_tgkill, pid, serving_tid, sig) != 0) {
    safepdf_san_put("safe-pdf worker (sanitizer build): forwarding failed; stack of this thread:\n");
    safepdf_san_stack(uctx);
    return;
  }
  struct timespec ts = { 5, 0 };
  nanosleep(&ts, NULL); /* the request thread ends the process meanwhile */
}
EOF
for e in "${exes[@]}"; do
  "$cc" "${san[@]}" -Wall -Wextra -DSAFEPDF_SAN_LOG_DIR="\"$san_logs\"" -DSAFEPDF_SAN_EXE="\"$e\"" \
    -c "$obj/san_options.c" -o "$obj/san_options_$e.o"
done

# 3. Re-link: the normal link list, our objects swapped for the instrumented ones, linked by
#    $cc through leanc (LEAN_CC: leanc then passes its portable flags only, no sysroot).
#    Lean's static libraries (libgmp.a, libuv.a, libc++.a, ...) are in $prefix/lib.
link() { # link EXE OUT EXTRA_OBJ... -- EXTRA_ARGS...
  local e="$1" dst="$2"; shift 2
  local objs=() extra=()
  while [ $# -gt 0 ] && [ "$1" != -- ]; do objs+=("$1"); shift; done
  [ $# -gt 0 ] && shift
  extra=("$@")
  local list="$obj/$e.objs"
  # One argument per line, quoted: keep the object files, drop our C objects and the flags.
  sed -n 's/^"\(.*\.o\(\.export\)\{0,1\}\)"$/\1/p' "$repo/.lake/build/bin/$e.rsp" \
    | grep -v -E '/\.lake/build/c/[^/]+\.o$' > "$list"
  [ -s "$list" ] || { echo "sanitize.sh: no objects in $e.rsp" >&2; exit 2; }
  local lean_objs=()
  mapfile -t lean_objs < "$list"
  LEAN_CC="$cc" leanc -o "$dst" "${lean_objs[@]}" "${objs[@]}" "${san[@]}" -L "$prefix/lib" "${extra[@]}"
}
tklibs=()
if [ "$have_tk" = 1 ]; then
  # shellcheck disable=SC2207
  tklibs=($(pkg-config --libs tk))
fi
mkdir -p "$bin"
link worker "$bin/worker" "$obj/worker_sandbox.o" "$obj/san_options_worker.o"
link worker-probe "$bin/worker-probe" "$obj/worker_sandbox_probe.o" "$obj/san_options_worker-probe.o"
if [ "$have_tk" = 1 ]; then
  link viewer "$bin/viewer" "$obj/tk_shim.o" "$obj/san_options_viewer.o" -- "${tklibs[@]}"
  link viewer-dev "$bin/viewer-dev" "$obj/tk_shim.o" "$obj/san_options_viewer-dev.o" -- "${tklibs[@]}"
  # Since the Phase 17 merge the smoke steps (and the 13.c7 diagnostics of a stopped worker)
  # live in the test executable `viewer-test`, which scripts/viewer-smoke.sh drives.
  link viewer-test "$bin/viewer-test" "$obj/tk_shim.o" "$obj/san_options_viewer-test.o" -- "${tklibs[@]}"
fi
# The self-test workers: the production worker plus, right after confinement, a heap overflow
# (asan) or an oversized shift (ubsan).
cat > "$obj/selftest_wrap.c" <<'EOF'
/* Generated by scripts/sanitize.sh: -Wl,--wrap=safepdf_worker_confine. */
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>
lean_obj_res __real_safepdf_worker_confine(void);
volatile size_t safepdf_selftest_n = 16;
volatile int safepdf_selftest_shift = 40;
volatile int safepdf_selftest_sink;
lean_obj_res __wrap_safepdf_worker_confine(void) {
  lean_obj_res r = __real_safepdf_worker_confine();
#ifdef SELFTEST_UBSAN
  safepdf_selftest_sink = 1 << safepdf_selftest_shift;
#else
  /* A one-byte store one past the end, through a pointer UBSan's object-size check cannot
   * follow (it would report first, as "insufficient space"), not an overlong memset: with
   * _FORTIFY_SOURCE gcc instruments that inline and ASan names the range start, whose shadow
   * is addressable ("unknown-crash"; Ubuntu gcc 13, task 13.c2). */
  char *volatile p = malloc(safepdf_selftest_n);
  memset(p, 0, safepdf_selftest_n);
  p[safepdf_selftest_n] = 1;
  safepdf_selftest_sink = p[0];
  free(p);
#endif
  return r;
}
EOF
for k in asan ubsan; do
  def=(); [ "$k" = ubsan ] && def=(-DSELFTEST_UBSAN)
  "$cc" "${san[@]}" "${cflags[@]}" "${def[@]}" -c "$obj/selftest_wrap.c" -o "$obj/selftest_wrap_$k.o"
  "$cc" "${san[@]}" -Wall -Wextra -DSAFEPDF_SAN_LOG_DIR="\"$san_logs\"" -DSAFEPDF_SAN_EXE="\"selftest-$k\"" \
    -c "$obj/san_options.c" -o "$obj/san_options_selftest_$k.o"
  link worker "$out/bin/worker-selftest-$k" "$obj/worker_sandbox.o" "$obj/selftest_wrap_$k.o" \
    "$obj/san_options_selftest_$k.o" -- -Wl,--wrap=safepdf_worker_confine
done
# The canary: plain options from the environment, reports on stderr.
"$cc" "${san[@]}" "${cflags[@]}" -c scripts/sanitize-canary.c -o "$obj/canary.o"
LEAN_CC="$cc" leanc -o "$out/bin/sanitize-canary" "$obj/canary.o" "${san[@]}" -L "$prefix/lib"

# The macOS glue and its C tests (step 6).
ffi="$repo/.lake/build/lib/libsafepdfffi.a"
if [ "$glue" = 1 ]; then
  [ -f "$ffi" ] || { echo "sanitize.sh: no $ffi (run without --no-build, or lake build macosFfi)" >&2; exit 2; }
  gobj="$obj/glue"
  mkdir -p "$gobj" "$out/glue"
  gflags=("${cflags[@]}" -I "$repo/macos/tests/linux" -I "$repo/macos")
  for f in macos/safepdf_core.c macos/safepdf_view.c macos/safepdf_marks.c macos/tests/core_test.c \
      macos/tests/view_test.c macos/tests/marks_test.c macos/tests/linux/dispatch_shim.c; do
    "$cc" "${san[@]}" "${gflags[@]}" -c "$f" -o "$gobj/$(basename "$f" .c).o"
  done
  for t in core view marks; do
    extra=()
    [ "$t" = core ] || extra=("$gobj/safepdf_$t.o")
    LEAN_CC="$cc" leanc -o "$out/glue/${t}_test" "$gobj/${t}_test.o" "${extra[@]}" "$gobj/safepdf_core.o" \
      "$gobj/dispatch_shim.o" "$ffi" "${san[@]}" -L "$prefix/lib"
  done
  printf 'leak:__gmp_default_allocate\nleak:dispatch_semaphore_create\nleak:dispatch_queue_create\n' \
    > "$out/glue/lsan.supp"
fi

# The shadow tree: the sources by symlink, the sanitized executables in .lake/build/bin, the
# uninstrumented ones that contain none of our C (inspect, extract, tests) by symlink.
for f in "$repo"/* "$repo"/.[!.]*; do
  case "$(basename "$f")" in .lake|.git|.claude) continue ;; esac
  [ -e "$f" ] && ln -s "$f" "$out/tree/$(basename "$f")"
done
for e in inspect extract tests; do
  [ -x "$repo/.lake/build/bin/$e" ] && ln -s "$repo/.lake/build/bin/$e" "$bin/$e"
done
echo "sanitize.sh: built $(cd "$bin" && ls -d worker worker-probe viewer viewer-dev viewer-test 2>/dev/null | tr '\n' ' ')in $bin"

failed=()
step() { # step NAME CMD...: runs CMD with its output in $logs/NAME.log
  local name="$1"; shift
  echo "== $name"
  if "$@" >"$logs/$name.log" 2>&1; then
    echo "   ok ($logs/$name.log)"
  else
    echo "   FAILED (exit $?; $logs/$name.log):"
    tail -n 15 "$logs/$name.log" | sed 's/^/   | /'
    failed+=("$name")
  fi
}

# Step 1: the canary. Each case: expected outcome (asan, ubsan, none, assert).
canary() {
  local c=(malloc-overflow:asan malloc-uaf:asan ubsan-shift:ubsan lean-sarray-over:none
    lean-big-over:none lean-uaf:none lean-assert:assert)
  local bad=0 kv name want got rc
  for kv in "${c[@]}"; do
    name="${kv%%:*}"; want="${kv#*:}"
    set +e
    ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1 \
      "$out/bin/sanitize-canary" "$name" </dev/null >"$logs/canary-$name.txt" 2>&1
    rc=$?
    set -e
    if grep -q 'ERROR: AddressSanitizer' "$logs/canary-$name.txt"; then got=asan
    elif grep -q 'runtime error:' "$logs/canary-$name.txt"; then got=ubsan
    elif grep -q 'LEAN ASSERTION VIOLATION' "$logs/canary-$name.txt"; then got=assert
    elif [ "$rc" = 0 ]; then got=none
    else got="exit-$rc"
    fi
    echo "canary $name: expected $want, got $got (exit $rc): $(grep -m 1 -o -E 'AddressSanitizer: [a-z-]+|runtime error: .*|completed without a report|LEAN ASSERTION VIOLATION' "$logs/canary-$name.txt" || true)"
    if [ "$got" != "$want" ]; then
      if [ "$want" = none ] && [ "$got" = asan ]; then
        echo "  note: the Lean heap is now visible to ASan; update docs/sanitizers.md"
      else
        bad=1
      fi
    fi
  done
  return $bad
}
step canary canary

# Frames the confined process could not symbolize ("(MODULE+0xOFFSET)": it cannot read its
# own executable any more; gcc's UBSan runtime loads its symbolizer lazily) are resolved
# offline with addr2line into FILE.sym (FILE itself is kept as written).
symbolize() {
  local f="$1" line mod off fn
  command -v addr2line >/dev/null 2>&1 || { cp "$f" "$f.sym"; return 0; }
  while IFS= read -r line; do
    if [[ "$line" =~ ^(\ *#[0-9]+\ 0x[0-9a-f]+)\ +\((/[^+]+)\+(0x[0-9a-f]+)\) ]]; then
      mod="${BASH_REMATCH[2]}"; off="${BASH_REMATCH[3]}"
      if [ -f "$mod" ]; then
        fn="$(addr2line -f -C -p -e "$mod" "$(printf '0x%x' $((off - 1)))" 2>/dev/null | head -n 1)"
        echo "${BASH_REMATCH[1]} in $fn ($mod+$off)"
        continue
      fi
    fi
    echo "$line"
  done < "$f" > "$f.sym"
}

# Step 2: a report from inside the confined worker (started as the client starts it) reaches
# its log file, symbolized, for both runtimes.
selftest() {
  local k rc log bad=0 want
  for k in asan ubsan; do
    set +e
    (cd / && env -i "$out/bin/worker-selftest-$k" </dev/null >/dev/null 2>&1)
    rc=$?
    set -e
    log="$(ls "$san_logs"/selftest-$k.*.log 2>/dev/null | head -n 1)"
    echo "== worker-selftest-$k: exit $rc; log ${log:-none}"
    if [ -n "$log" ]; then symbolize "$log"; cat "$log.sym"; fi
    if [ "$k" = asan ]; then want='AddressSanitizer: heap-buffer-overflow'; else want='runtime error: shift exponent'; fi
    if [ "$rc" = 86 ] && [ -n "$log" ] && grep -q "$want" "$log" \
        && grep -q '__wrap_safepdf_worker_confine' "$log.sym"; then
      echo "worker-selftest-$k: ok (report reached the log, symbolized)"
    else
      echo "worker-selftest-$k: FAIL (expected exit 86 and a symbolized '$want' report; got exit $rc, $(
        [ -n "$log" ] && grep -m 1 -o -E 'AddressSanitizer: [a-z-]+|runtime error: .*' "$log" || echo 'no report'))"
      bad=1
    fi
    [ -n "$log" ] && mv "$log" "$log.sym" "$logs/"
  done
  return $bad
}
step selftest selftest

# Step 2b: a failed assert never reads stdin (task 13.62; docs/sanitizers.md section 6).
no_prompt() {
  local o bad=0
  "$here/assert-abort-test.sh" --no-build --out "$out/assert-abort" || bad=1
  for o in "$obj/worker_sandbox.o" "$obj/worker_sandbox_probe.o" "$obj/tk_shim.o"; do
    [ -f "$o" ] || continue
    if nm "$o" | grep -q '[[:space:]]U lean_notify_assert$'; then
      echo "instrumented object references lean_notify_assert: $o"; bad=1
    else
      echo "instrumented object: no lean_notify_assert reference: $(basename "$o")"
    fi
  done
  return $bad
}
step no-prompt no_prompt

# Steps 3-5 in the shadow tree. The instrumented worker and viewer run several times slower
# (and a CI runner may be loaded): SAFEPDF_TIME_SCALE (default 4 here; the release runs use 1)
# multiplies the suites' wall-clock bounds and the viewer smoke's worker deadlines, elapsed
# bounds, step bounds and run timeouts (task 13.c5; scripts/viewer-smoke.sh says which).
export SAFEPDF_TIME_SCALE="${SAFEPDF_TIME_SCALE:-4}"
echo "== time scale $SAFEPDF_TIME_SCALE (SAFEPDF_TIME_SCALE)"
# Task 13.c7: the viewer's smoke mode stops a worker that missed its deadline with SIGABRT
# first and waits this long before SIGKILL, so the worker's log names where it was stuck (the
# hook in san_options.c above); each such stop is also logged on the viewer's stderr (the
# request outstanding, the worker's pid and /proc state). The viewer smoke's state files are
# kept in $logs/smoke when that step fails (SAFEPDF_SMOKE_SAVE_TXT).
export SAFEPDF_WORKER_ABORT_FIRST_MS="${SAFEPDF_WORKER_ABORT_FIRST_MS:-10000}"
step confinement "$out/tree/scripts/worker-confinement-test.sh" --no-build
if [ "$tests" = 1 ]; then
  step tests env -C "$out/tree" "$bin/tests"
fi
if [ "$have_tk" = 1 ]; then
  rm -rf "$out/smoke-txt"
  export SAFEPDF_SMOKE_SAVE_TXT="$out/smoke-txt"
  step viewer "$out/tree/scripts/viewer-smoke.sh" --no-build
  unset SAFEPDF_SMOKE_SAVE_TXT
  case " ${failed[*]-} " in
    *" viewer "*) [ -d "$out/smoke-txt" ] && mv "$out/smoke-txt" "$logs/smoke" \
                    && echo "   the smoke's state files: $logs/smoke" ;;
  esac
  rm -rf "$out/smoke-txt"
else
  if [ "$viewer" = 0 ]; then why="--no-viewer"; else why="no Tk pkg-config file"; fi
  echo "== viewer: skipped ($why)"
fi

if [ "$glue" = 1 ]; then
  glue_run() { # glue_run TEST ARGS...
    ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:strict_string_checks=1:check_initialization_order=1 \
    LSAN_OPTIONS="suppressions=$out/glue/lsan.supp:print_suppressions=0" \
    UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$out/glue/$@" </dev/null
  }
  gold="$repo/Tests/golden"
  mkdir -p "$out/glue/marks-out"
  step glue-core glue_run core_test "$bin/worker" "$gold"
  step glue-view glue_run view_test
  step glue-marks glue_run marks_test "$gold/text/latin.pdf" "$gold/text/enc-aes-128.pdf" \
    "$gold/text/enc-rc4-128.pdf" "$out/glue/marks-out" "$bin/worker"
else
  echo "== glue: skipped (--no-glue)"
fi

# Reports. Empty files are processes that ran clean. Task 13.c7: a worker log holding only
# SIGABRT stacks written by the hook (a deadline stop by the viewer, or a runtime abort, e.g.
# the memory fence tests) is a diagnostic, not a sanitizer report: listed with the stuck frames,
# kept in the logs, never a failure by itself (the step that hit the deadline fails on its own).
echo "== sanitized processes: $(find "$san_logs" -type f -name '*.log' | sed 's|.*/||; s|\.[0-9]*\.log$||' \
  | sort | uniq -c | awk '{printf "%s%s %s", sep, $2, $1; sep=", "}')"
find "$san_logs" -type f -empty -delete
reports=(); stops=()
for f in "$san_logs"/*.log; do
  [ -e "$f" ] || continue
  if ! grep -q -E 'ERROR: [A-Za-z]+Sanitizer|runtime error:|SUMMARY: ' "$f" \
      && grep -q '^safe-pdf worker (sanitizer build): SIGABRT' "$f"; then
    stops+=("$f")
  else
    reports+=("$f")
  fi
done
echo "== worker stacks at SIGABRT (deadline stops, runtime aborts): ${#stops[@]}"
stalled=0
for f in "${stops[@]}"; do
  symbolize "$f"
  # The smoke's deliberate stalls (cases 12.2c, 13.14a, 13.14b) sleep in the stall hook: one
  # line each. Any other stack is printed: the marker lines and the frames below the hook (its
  # own 3-4 frames left out), module paths and build ids shortened.
  # Since Phase 17 the hook is an `App` program whose `Op.sleep` runs in the interpreter
  # (`Shell.Run.runPrim` → `lean_dbg_sleep`), so `TestHooks.beforeRequest` is no longer a frame;
  # in the worker process that sleep is the stall hook's only one.
  if grep -q 'Worker_TestHooks_beforeRequest' "$f.sym" \
     || { grep -q 'lean_dbg_sleep' "$f.sym" && grep -q 'Shell_Run_runPrim' "$f.sym" \
          && grep -q 'Shell_Worker_main' "$f.sym"; }; then
    stalled=$((stalled + 1))
    echo "   $(basename "$f"): the smoke's stall hook (TestHooks.beforeRequest's Op.sleep, sleeping), as intended"
    continue
  fi
  echo "   $f(.sym):"
  awk '/^safe-pdf worker \(sanitizer build\): (SIGABRT|interrupted)/ { print "   | " $0; n = 0; next }
       /^ *#[0-9]+ / { n++; if (n > 3 && n <= 24) print "   | " $0 }' "$f.sym" \
    | sed -E 's/ \(BuildId: [0-9a-f]+\)//; s| \(/[^ )]*/([^/ )]+\+0x[0-9a-f]+)\)| (\1)|'
done
# The stall cases always end workers this way: none at all means the SIGABRT path is broken
# and a real deadline failure would again leave no stack.
if [ "$have_tk" = 1 ] && [ "$stalled" = 0 ]; then
  echo "   no stack from the smoke's stall cases: the SIGABRT diagnostics did not work"
  failed+=(stop-diagnostics)
fi
echo "== sanitizer reports: ${#reports[@]}"
if [ "${#reports[@]}" != 0 ]; then
  for f in "${reports[@]}"; do
    symbolize "$f"
    echo "   $f(.sym): $(grep -m 1 -E 'SUMMARY: |runtime error:' "$f" || head -n 1 "$f")"
  done
  failed+=(reports)
fi
if [ "${#failed[@]}" = 0 ]; then
  echo "sanitize.sh: PASS (logs in $logs)"
else
  echo "sanitize.sh: FAIL: ${failed[*]} (logs in $logs)"
  exit 1
fi
