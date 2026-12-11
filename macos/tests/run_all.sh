#!/usr/bin/env bash
# Task 11.3a5: every C API v2 check in one go, headless (no window, no AppKit).
#   macos/tests/run_all.sh
#   SAFEPDF_SANITIZE=1 macos/tests/run_all.sh   (task 13.11: every C program and the glue built
#     with ASan + UBSan into separate directories, macos/tests/cflags.sh, docs/sanitizers.md;
#     the suites inherit the variable)
# (a) compiles all_headers.c (all four headers) with -Wall -Wextra -Werror,
# (b) runs run.sh, run_view.sh, run_marks.sh and run_select.sh in turn,
# (c) lists the global symbols the four safepdf_*.o objects define (nm -g -U; common symbols
#     excluded, the linker merges them) and fails on a duplicate, since the app links all four
#     together.
# In sanitizer mode it first prints the OS, SDK, compiler, ASan runtime, flags and options.
# Exits non-zero on any failure and prints one summary line.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
macos="$(dirname "$here")"
repo="$(dirname "$macos")"
# shellcheck source=cflags.sh
. "$here/cflags.sh"
out="$macos/build/all-headers$san_tag"
failed=()

if [ "$(uname)" != Darwin ]; then
  echo "run_all.sh: macOS only" >&2
  exit 1
fi
mkdir -p "$out"
prefix="$(cd "$repo" && lean --print-prefix)"

# Sanitizer mode: what this run uses, so that a failure in CI can be read without guessing
# (task 13.c1). Cheap: no build, no process under ASan.
if [ -n "$san_tag" ]; then
  echo "run_all.sh: sanitizer run on $(sw_vers -productVersion 2>/dev/null || echo '?') $(uname -m)," \
    "SDK $(xcrun --show-sdk-version 2>/dev/null || echo '?')"
  echo "run_all.sh:   compiler: $(clang --version | head -n 1)"
  echo "run_all.sh:   ASan runtime: $(clang -print-file-name=libclang_rt.asan_osx_dynamic.dylib 2>/dev/null || echo '?')"
  echo "run_all.sh:   flags: ${san[*]}"
  echo "run_all.sh:   ASAN_OPTIONS=$ASAN_OPTIONS"
  echo "run_all.sh:   UBSAN_OPTIONS=$UBSAN_OPTIONS"
  echo "run_all.sh:   Lean: $(cd "$repo" && lean --version)"
fi

# (a) the combined header test
if clang -O2 -Wall -Wextra -Werror ${harden[@]+"${harden[@]}"} ${san[@]+"${san[@]}"} -I "$prefix/include" -I "$macos" \
     -c "$here/all_headers.c" -o "$out/all_headers.o"; then
  echo "run_all.sh: all_headers.c compiled"
else
  failed+=(all_headers)
fi

# (b) the four suites
for s in run.sh run_view.sh run_marks.sh run_select.sh; do
  if "$here/$s"; then
    echo "run_all.sh: $s passed"
  else
    echo "run_all.sh: $s FAILED" >&2
    failed+=("$s")
  fi
done

# (c) duplicate global symbols across the four objects (the ones the suites above built)
core_obj="$macos/build/safepdf_core.o"
[ -z "$san_tag" ] || core_obj="$macos/build/sanitize/safepdf_core.o"
objs=(
  "$core_obj"
  "$macos/build/tests$san_tag/safepdf_view.o"
  "$macos/build/marks-test$san_tag/safepdf_marks.o"
  "$macos/build/select-test$san_tag/safepdf_select.o"
)
# Common symbols (nm type C) are tentative definitions the linker merges, never a duplicate
# definition: ASan's instrumentation gives every object one, ____asan_globals_registered
# (a hidden common flag of the Mach-O global registration), so they are left out (task 13.c1).
# The normal build has none (clang defaults to -fno-common).
syms="$out/symbols.txt"
commons="$out/commons.txt"
: > "$syms"
: > "$commons"
missing=0
for o in "${objs[@]}"; do
  if [ -f "$o" ]; then
    nm -g -U "$o" | awk 'NF >= 3 && $2 != "C" {print $3}' | sort -u >> "$syms"
    nm -g -U "$o" | awk 'NF >= 3 && $2 == "C" {print $3}' >> "$commons"
  else
    echo "run_all.sh: missing object $o" >&2
    missing=1
  fi
done
dups="$(sort "$syms" | uniq -d)"
if [ "$missing" != 0 ]; then
  failed+=(symbols-missing)
elif [ -n "$dups" ]; then
  echo "run_all.sh: duplicate global symbols:" >&2
  echo "$dups" >&2
  failed+=(duplicate-symbols)
else
  echo "run_all.sh: no duplicate global symbols ($(wc -l < "$syms" | tr -d ' ') defined in 4 objects)"
fi
if [ -s "$commons" ]; then
  echo "run_all.sh: common symbols not counted (merged by the linker): $(sort -u "$commons" | tr '\n' ' ')"
fi

if [ "${#failed[@]}" = 0 ]; then
  echo "run_all.sh: ok (all_headers, run.sh, run_view.sh, run_marks.sh, run_select.sh, symbols)${san_tag:+ [sanitizers]}"
else
  echo "run_all.sh: FAILED: ${failed[*]}"
  exit 1
fi
