#!/usr/bin/env bash
# A failed assertion must end the process, never read its answer from stdin (task 13.62;
# docs/sanitizers.md section 6). Run from anywhere:
#   scripts/assert-abort-test.sh [--no-build] [--build-dir DIR] [--out DIR] [--cc CC]
#
# The Lean runtime's lean_notify_assert (what lean.h's own `assert` calls when NDEBUG is off)
# prints "(C)ontinue, (A)bort/exit, (S)top/trap" and reads the answer from stdin; in the worker
# stdin is the request pipe. c/safepdf_assert.h replaces that `assert` with a non-interactive
# abort; this script checks the binaries:
#   1. scan     no object file in the link list (`.rsp`) of any executable in DIR/bin
#               (default: .lake/build, i.e. worker, worker-probe, viewer, viewer-dev, inspect,
#               tests, fuzz, ... whichever were built) references lean_notify_assert. The
#               toolchain's prebuilt libraries never do (checked once by hand, 13.62: libInit,
#               libStd, libLean, libleanrt, libleancpp, ... have no reference; only the
#               runtime's debug.cpp.o defines it), so then no path of these executables can
#               reach the prompt. Objects with live asserts (`safepdf_assert_fail`) are counted.
#   2. abort    a test-only worker: the production `worker`'s link list plus
#               scripts/assert-abort-probe.c compiled like c/worker_sandbox.c (our C flags,
#               c/safepdf_assert.h), linked with -Wl,--wrap=safepdf_worker_confine. Right
#               after the real confinement a lean.h assert fails. Started as the client starts
#               the worker (empty environment, cwd /) with 64 `C` bytes waiting on its stdin
#               pipe, it must die of SIGABRT with the violation message and all 64 bytes unread
#               (scripts/assert-stdin-check.py).
#   3. control  the same probe compiled WITHOUT c/safepdf_assert.h (lean.h's assert): must read
#               a `C` and continue past the assertion — the hazard the fix removes. If it does
#               not (a later toolchain without the prompt), a note is printed; not a failure.
#   1b. glue    (task 13.65) the macOS glue objects macos/safepdf_*.c (built here on Linux; also any
#               under macos/build) do not reference lean_notify_assert either.
# With --build-dir DIR the same checks run on another build (scripts/asserts.sh passes the
# assertions build, where every generated C object has live asserts).
# Steps 2-3 need Linux (GNU-style --wrap; the worker's seccomp confinement); elsewhere they are
# skipped with a message. Exit status 0 when every check passed, 1 otherwise, 2 on a usage
# or setup error. Output and logs: --out DIR (default .lake/assert-abort; never .lake/build).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"

build=1
bdir="$repo/.lake/build"
out="$repo/.lake/assert-abort"
cc="${CC:-cc}"
while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) build=0 ;;
    --build-dir) shift; bdir="${1:?--build-dir needs a directory}" ;;
    --out) shift; out="${1:?--out needs a directory}" ;;
    --cc) shift; cc="${1:?--cc needs a compiler}" ;;
    -h|--help) sed -n '2,34p' "$0"; exit 0 ;;
    *) echo "usage: $0 [--no-build] [--build-dir DIR] [--out DIR] [--cc CC]" >&2; exit 2 ;;
  esac
  shift
done

if [ "$build" = 1 ]; then
  (cd "$repo" && lake build worker worker-probe)
fi
bdir="$(cd "$bdir" && pwd)"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
case "$out" in
  "$bdir"|"$bdir/"*) echo "assert-abort-test: --out must not be inside the build directory" >&2; exit 2 ;;
esac
logs="$out/logs"
rm -rf "$logs" "$out/obj" "$out/bin"
mkdir -p "$logs" "$out/obj" "$out/bin"
prefix="$(lean --print-prefix)"
[ -f "$bdir/bin/worker.rsp" ] || { echo "assert-abort-test: no $bdir/bin/worker.rsp (build worker first)" >&2; exit 2; }

failed=()

# ------------------------------------------------------------------------------------ 1. scan
# Undefined reference to lean_notify_assert in an object (nm when available; else the symbol
# name in the object's string table, which also matches a definition — none of ours defines it).
refs_notify() {
  if command -v nm >/dev/null 2>&1; then
    nm "$1" 2>/dev/null | grep -q '[[:space:]]U _\{0,1\}lean_notify_assert$'
  else
    grep -qa 'lean_notify_assert' "$1"
  fi
}
echo "== scan: objects of every link list in $bdir/bin"
declare -A seen=()
nobj=0; nbad=0; nlive=0; exes=()
for rsp in "$bdir"/bin/*.rsp; do
  e="$(basename "$rsp" .rsp)"; exes+=("$e")
  while IFS= read -r o; do
    [ -n "${seen[$o]:-}" ] && continue
    seen[$o]=1
    nobj=$((nobj + 1))
    if refs_notify "$o"; then
      nbad=$((nbad + 1)); echo "   references lean_notify_assert: $o ($e)"
    fi
    if grep -qa 'safepdf_assert_fail' "$o"; then nlive=$((nlive + 1)); fi
  done < <(sed -n 's/^"\(.*\.o\(\.export\|\.noexport\)\{0,1\}\)"$/\1/p' "$rsp")
done
echo "   executables: ${exes[*]}"
echo "   $nobj objects, $nbad referencing lean_notify_assert, $nlive with live non-interactive asserts"
if [ "$nobj" = 0 ]; then failed+=(scan-empty); fi
if [ "$nbad" != 0 ]; then failed+=(scan); fi

# ------------------------------------------------------------------------- 1b. glue objects
# The macOS C API glue (macos/safepdf_*.c, task 13.65) is outside Lake's link lists: each file
# includes c/safepdf_assert.h itself, before lean.h. Scan (a) the glue objects built here with
# the system compiler against 13.11's libdispatch stand-in (Linux), (b) objects of an existing
# macOS build (macos/build/safepdf_*.o, macos/build/sanitize/*.o) wherever present.
glue_scan() { # glue_scan OBJECT...
  local o
  for o in "$@"; do
    gobjs=$((gobjs + 1))
    if refs_notify "$o"; then gbad=$((gbad + 1)); echo "   references lean_notify_assert: $o"; fi
  done
}
gobjs=0; gbad=0
if [ "$(uname -s)" = Linux ]; then
  echo "== glue: macos/safepdf_*.c compiled here, scanned for lean_notify_assert"
  mkdir -p "$out/obj/glue"
  for m in core view marks select; do
    if "$cc" -fPIC -O2 -Wall -Wextra -fstack-protector-strong -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2 \
        -Wformat -Wformat-security -I "$prefix/include" -I "$repo/macos/tests/linux" -I "$repo/macos" \
        -c "$repo/macos/safepdf_$m.c" -o "$out/obj/glue/safepdf_$m.o" 2> "$logs/glue-$m.log"; then
      glue_scan "$out/obj/glue/safepdf_$m.o"
    else
      echo "   safepdf_$m.c does not build with $cc here (see $logs/glue-$m.log)"
      [ "$m" = select ] || failed+=("glue-build-$m")
    fi
  done
fi
for o in "$repo"/macos/build/safepdf_*.o "$repo"/macos/build/sanitize/safepdf_*.o; do
  [ -f "$o" ] && glue_scan "$o"
done
echo "   $gobjs glue objects, $gbad referencing lean_notify_assert"
if [ "$gbad" != 0 ]; then failed+=(glue-scan); fi

# ----------------------------------------------------------------------------- 2./3. worker
if [ "$(uname -s)" != Linux ]; then
  echo "== abort / control: skipped (Linux only: -Wl,--wrap and the seccomp worker)"
else
  # Our C flags (lakefile.lean ourCFlags) and Lean's include directory.
  cflags=(-fPIC -O2 -Wall -Wextra -fstack-protector-strong -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2
    -Wformat -Wformat-security -I "$prefix/include")
  "$cc" "${cflags[@]}" -include "$repo/c/safepdf_assert.h" -c "$here/assert-abort-probe.c" \
    -o "$out/obj/probe-fixed.o"
  "$cc" "${cflags[@]}" -DSAFEPDF_PLAIN_LEAN_ASSERT -c "$here/assert-abort-probe.c" \
    -o "$out/obj/probe-plain.o"
  refs_notify "$out/obj/probe-fixed.o" && { echo "assert-abort-test: the fixed probe still references lean_notify_assert" >&2; failed+=(probe-fixed); }
  refs_notify "$out/obj/probe-plain.o" || echo "   note: the control probe does not reference lean_notify_assert"
  for v in fixed plain; do
    # The production worker's own link list and flags (toolchain clang, sysroot), plus the probe.
    (cd "$bdir/.." && leanc -o "$out/bin/worker-assert-$v" "@$bdir/bin/worker.rsp" \
      "$out/obj/probe-$v.o" -Wl,--wrap=safepdf_worker_confine) > "$logs/link-$v.log" 2>&1 \
      || { cat "$logs/link-$v.log"; echo "assert-abort-test: link of worker-assert-$v failed" >&2; exit 2; }
  done
  echo "== abort: confined worker, failed assert, 64 'C' bytes on stdin"
  if python3 -I "$here/assert-stdin-check.py" --expect abort --empty-env --cwd / \
      --log "$logs/abort.log" -- "$out/bin/worker-assert-fixed"; then :; else failed+=(abort); fi
  echo "== control: the same without c/safepdf_assert.h (lean.h's interactive assert)"
  if python3 -I "$here/assert-stdin-check.py" --expect continue --empty-env --cwd / \
      --log "$logs/control.log" -- "$out/bin/worker-assert-plain"; then
    echo "   (the hazard: the runtime read its answer from the request pipe and continued)"
  else
    echo "   note: the control did not continue; the runtime may no longer prompt ($logs/control.log)"
  fi
fi

if [ "${#failed[@]}" = 0 ]; then
  echo "assert-abort-test: PASS (logs in $logs)"
else
  echo "assert-abort-test: FAIL: ${failed[*]} (logs in $logs)"
  exit 1
fi
