/*
 * sanitize-canary.c — the spike of task 13.11 (docs/sanitizers.md), built and run by
 * scripts/sanitize.sh with -fsanitize=address,undefined and linked against the uninstrumented
 * Lean runtime, exactly like c/tk_shim.c and c/worker_sandbox.c in the sanitizer build.
 *
 *   sanitize-canary CASE      runs one case; the script checks each outcome:
 *
 *   malloc-overflow   memset one byte past a malloc'd block    ASan must report (proves ASan is on)
 *   malloc-uaf        read of a freed malloc'd block           ASan must report
 *   ubsan-shift       1 << 40 on an int in our C               UBSan must report
 *   lean-sarray-over  one byte past a small Lean ByteArray     invisible (Lean heap: mimalloc)
 *   lean-big-over     one byte past a 1 MiB Lean ByteArray     invisible
 *   lean-uaf          read of a freed Lean constructor         invisible
 *   lean-assert       lean_array_set_core out of range         lean.h's assert fires (no NDEBUG)
 *
 * The "invisible" cases are the blind spot this file pins down: Lean objects come from the
 * runtime's own mimalloc heap (`lean_alloc_small_object_core`, `mi_malloc`), which ASan does
 * not know about (no redzones, no quarantine, shadow left addressable). If a later toolchain
 * makes one of them visible, the script says so instead of failing.
 */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Declared by the generated C of every Lean executable, not by lean.h. */
void lean_initialize_runtime_module(void);

static volatile size_t sink;

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic ignored "-Wuse-after-free" /* the use after free is the point */
#endif

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: %s CASE\n", argv[0]);
    return 2;
  }
  const char *c = argv[1];
  lean_initialize_runtime_module();
  volatile size_t one = 1;
  if (strcmp(c, "malloc-overflow") == 0) {
    /* Through memset (ASan's interceptor): a direct store is caught first by UBSan's
     * object-size check, which knows malloc's size (__builtin_dynamic_object_size). */
    char *p = malloc(16);
    memset(p, 0, 17 * one);
    sink = (size_t)p[0];
    free(p);
  } else if (strcmp(c, "malloc-uaf") == 0) {
    char *p = malloc(16);
    p[0] = 7;
    free(p);
    sink = (size_t)p[0 * one];
  } else if (strcmp(c, "ubsan-shift") == 0) {
    volatile int s = 40;
    int v = 1 << s;
    sink = (size_t)v;
  } else if (strcmp(c, "lean-sarray-over") == 0) {
    lean_object *a = lean_alloc_sarray(1, 16, 16);
    uint8_t *d = lean_sarray_cptr(a);
    d[16 * one] = 0xAB; /* past m_data[16], inside mimalloc's 48-byte size class */
    sink = d[16 * one];
    lean_dec_ref(a);
  } else if (strcmp(c, "lean-big-over") == 0) {
    size_t n = (size_t)1 << 20;
    lean_object *a = lean_alloc_sarray(1, n, n);
    uint8_t *d = lean_sarray_cptr(a);
    d[n * one] = 0xAB;
    sink = d[n * one];
    lean_dec_ref(a);
  } else if (strcmp(c, "lean-uaf") == 0) {
    lean_object *o = lean_alloc_ctor(0, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(o, 0, 42);
    lean_dec_ref(o); /* freed back to mimalloc */
    sink = (size_t)lean_ctor_get_uint64(o, 0 * one);
  } else if (strcmp(c, "lean-assert") == 0) {
    lean_object *a = lean_alloc_array(0, 2);
    lean_array_set_core(a, 0 * one, lean_box(0)); /* size is 0: out of range */
    sink = (size_t)lean_array_size(a);
  } else {
    fprintf(stderr, "unknown case %s\n", c);
    return 2;
  }
  printf("canary %s: completed without a report\n", c);
  return 0;
}
