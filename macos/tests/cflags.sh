# Sourced (not run) by macos/build.sh and macos/tests/run*.sh (task 13.11; docs/sanitizers.md):
# the extra compile flags of the C API glue (macos/safepdf_*.c) and of the C test programs.
#
#   harden   hardening of the normal build: stack canaries, _FORTIFY_SOURCE=2 (needs -O1+;
#            -U first since the compiler may predefine it) and format-string warnings.
#   san      empty, or with SAFEPDF_SANITIZE=1 the sanitizer flags (AddressSanitizer and
#            UndefinedBehaviorSanitizer, halt on the first report). Added to compile AND link
#            lines. In that mode `harden` is empty: FORTIFY's checked functions (__memcpy_chk,
#            ...) are not ASan's interceptors, so they would hide overflows from it.
#   san_tag  "" or "-sanitize": the sanitizer build writes to its own directories
#            (macos/build/sanitize, macos/build/tests-sanitize, ...), never over the normal one.
#
# Only our objects are instrumented; the Lean runtime and the code Lean generates are not:
# docs/sanitizers.md says what that can and cannot catch. The tests start the normal
# (uninstrumented) document worker; c/worker_sandbox.c is covered by scripts/sanitize.sh.
# shellcheck shell=bash
harden=(-fstack-protector-strong -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2 -Wformat -Wformat-security)
san=()
san_tag=""
if [ "${SAFEPDF_SANITIZE:-0}" = 1 ]; then
  harden=()
  san=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer -g -O1)
  san_tag="-sanitize"
  # LeakSanitizer stays off: it is not supported by Apple's toolchain on arm64, and the Lean
  # heap is invisible to it anyway (docs/sanitizers.md).
  export ASAN_OPTIONS="${ASAN_OPTIONS:-halt_on_error=1:detect_leaks=0:strict_string_checks=1:check_initialization_order=1}"
  # use_sigaltstack=0 is required, so it is appended to any ASAN_OPTIONS given (task 13.c1;
  # docs/sanitizers.md §5): every Lean runtime thread installs its own alternate signal stack
  # from malloc (lean::stack_guard, SIGSTKSZ = 128 KiB on macOS) and disables it before
  # freeing it, but XNU keeps ss_sp/ss_size of a disabled stack, and ASan's thread teardown
  # munmaps whatever sigaltstack reports — a malloc'd, not page-aligned block: munmap fails
  # with EINVAL and ASan dies ("failed to deallocate 0x20000 ... (error code: 22)", CHECK
  # failed: sanitizer_common.cpp:81). Linux zeroes them, so the Linux runs do not need it.
  case ":$ASAN_OPTIONS:" in
    *:use_sigaltstack=*) ;;
    *) ASAN_OPTIONS="$ASAN_OPTIONS:use_sigaltstack=0" ;;
  esac
  export UBSAN_OPTIONS="${UBSAN_OPTIONS:-print_stacktrace=1:halt_on_error=1}"
fi
