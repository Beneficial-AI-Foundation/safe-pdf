/*
 * safepdf_assert.h — a failed `assert` ends the process; it never asks (task 13.62,
 * docs/sanitizers.md §6).
 *
 * `lean.h` defines `assert` only when nothing defined it before (`#ifndef assert`), as a call
 * to the Lean runtime's `lean_notify_assert`. That function prints "LEAN ASSERTION VIOLATION",
 * then "(C)ontinue, (A)bort/exit, (S)top/trap" and reads the answer from **stdin**
 * (`std::cin >> c`, skipping whitespace and looping over other characters): `C`/`c` returns
 * and execution continues past the violated assertion, `G`/`g` runs
 * `system("gdb -nw /proc/<pid>/exe <pid>")` and then continues, `A`/`a` calls `exit(1)`, `S`/`s`
 * or end of input aborts. In the worker stdin is the request pipe, whose bytes come from the
 * client and the document, so the answer would come from them.
 *
 * Including this header **before** `<lean/lean.h>` (or passing it with `-include`) makes
 * `assert` this file's macro instead: on failure it writes the same first lines
 * ("LEAN ASSERTION VIOLATION", file, line, condition) to stderr with write(2) and calls
 * abort(). Nothing is read. With `NDEBUG` (Lake's release flags for the generated C) `assert`
 * expands to nothing, as before. Used by `c/worker_sandbox.c`, `c/tk_shim.c`, and by the
 * assertions build (task 13.10: `lakefile.lean` `-Kasserts=1` and `scripts/asserts.sh` pass
 * it with `-include` to every compile of the generated C, the `jpeg2000` dependency's
 * included). `scripts/assert-abort-test.sh` checks that no linked object still references
 * `lean_notify_assert` and that an assertion failing with `C` bytes waiting on stdin aborts
 * with the bytes unread.
 *
 * Header-only (a static function per translation unit) so that it needs no extra object in
 * any link. Plain C; no Lean types.
 */
#ifndef SAFEPDF_ASSERT_H
#define SAFEPDF_ASSERT_H

#ifdef assert
#undef assert
#endif

#ifdef NDEBUG
#define assert(expr) ((void)0)
#else
/* The toolchain's bundled clang (leanc, which compiles the generated C) ships no C library
 * headers: only `write` is declared by hand there (ssize_t and long agree on every 64-bit
 * target the project builds for); abort is the builtin. With a full C library (the system
 * compiler for our C files) the real declaration is used. */
#if defined(__has_include)
#if __has_include(<unistd.h>)
#include <unistd.h>
#define SAFEPDF_ASSERT_HAVE_UNISTD 1
#endif
#endif
#ifndef SAFEPDF_ASSERT_HAVE_UNISTD
extern long write(int fd, const void *buf, __SIZE_TYPE__ n);
#endif

/* Write a NUL-terminated string to stderr (write(2): allowed in the confined worker; no
 * stdio lock, no allocation). */
static inline void safepdf_assert_say(const char *s) {
  __SIZE_TYPE__ n = 0;
  while (s[n] != 0) n++;
  while (n > 0) {
    long w = (long)write(2, s, n);
    if (w <= 0) return;
    s += w;
    n -= (__SIZE_TYPE__)w;
  }
}

/* The failure path: the message, then abort() (SIGABRT; the worker's handler leaves its own
 * line and re-raises). noinline + cold keep it out of the hot paths; the symbol name
 * `safepdf_assert_fail` in an object file shows that its asserts are live. */
__attribute__((noreturn, noinline, cold, unused)) static void
safepdf_assert_fail(const char *file, int line, const char *cond) {
  char num[24];
  int i = (int)sizeof num - 1;
  unsigned v = line < 0 ? 0u : (unsigned)line;
  num[i] = 0;
  do { num[--i] = (char)('0' + v % 10u); v /= 10u; } while (v != 0 && i > 0);
  safepdf_assert_say("LEAN ASSERTION VIOLATION\nFile: ");
  safepdf_assert_say(file);
  safepdf_assert_say("\nLine: ");
  safepdf_assert_say(num + i);
  safepdf_assert_say("\n");
  safepdf_assert_say(cond);
  safepdf_assert_say("\nnon-interactive abort (safepdf_assert.h)\n");
  __builtin_abort();
}

#define assert(expr) \
  ((__builtin_expect(!!(expr), 1)) ? (void)0 : safepdf_assert_fail(__FILE__, __LINE__, #expr))
#endif

#endif /* SAFEPDF_ASSERT_H */
