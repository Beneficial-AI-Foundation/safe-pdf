/*
 * assert-abort-probe.c — test-only (task 13.62; scripts/assert-abort-test.sh,
 * docs/sanitizers.md §6). Never part of a release build.
 *
 * Linked into a copy of the production `worker` with -Wl,--wrap=safepdf_worker_confine:
 * after the real confinement succeeded, and before the worker reads its first request, a
 * `lean.h` inline function fails its assert (`lean_array_get_core` one past the end of an
 * empty array; the index is volatile so the compiler cannot fold the check). The test feeds
 * `C` bytes on stdin and expects SIGABRT with every byte still in the pipe.
 *
 * Compiled twice by the test:
 *   - with -include c/safepdf_assert.h (as c/worker_sandbox.c is): must abort without
 *     reading stdin;
 *   - with -DSAFEPDF_PLAIN_LEAN_ASSERT and without the header (lean.h's own assert, i.e.
 *     the runtime's lean_notify_assert): the control, which shows the hazard the fix
 *     removes — it reads a `C` from stdin and continues.
 * If execution gets past the assert, the probe says so on stderr and returns the real
 * confinement result, so the worker goes on serving.
 */
#include <lean/lean.h>
#include <stddef.h>
#include <string.h>
#include <unistd.h>

lean_obj_res __real_safepdf_worker_confine(void);

volatile size_t safepdf_assert_probe_index = 1;
volatile void *safepdf_assert_probe_sink;

static void probe_say(const char *s) {
  ssize_t w = write(2, s, strlen(s));
  (void)w;
}

lean_obj_res __wrap_safepdf_worker_confine(void) {
  lean_obj_res r = __real_safepdf_worker_confine();
  if (!lean_io_result_is_ok(r)) return r;
  probe_say("assert-abort-probe: confined; failing an assert now\n");
  lean_object *a = lean_mk_empty_array();
  /* assert(i < lean_array_size(o)) in lean.h. Past the assert (the control only) the slot
   * one past the end is read from the allocator's block but never dereferenced. */
  safepdf_assert_probe_sink = (void *)lean_array_get_core(a, safepdf_assert_probe_index);
  probe_say("assert-abort-probe: CONTINUED past a failed assertion\n");
  lean_dec(a);
  return r;
}
