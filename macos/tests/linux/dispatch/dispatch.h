/*
 * dispatch.h — Linux stand-in for the few libdispatch names the C API glue (macos/safepdf_*.c)
 * and its C tests use (task 13.11, docs/sanitizers.md). Test-only: it lets scripts/sanitize.sh
 * build and run core_test, view_test and marks_test on Linux under ASan/UBSan. The real
 * libdispatch is used on macOS (the `macos` CI job runs the same tests there, also under the
 * sanitizers). Implemented with pthreads in dispatch_shim.c. No blocks (`^`), so select_test
 * (dispatch_apply with a block) is not built against it.
 */
#ifndef SAFEPDF_LINUX_DISPATCH_H
#define SAFEPDF_LINUX_DISPATCH_H
#include <stdint.h>

typedef struct dispatch_queue_s *dispatch_queue_t;
typedef struct dispatch_semaphore_s *dispatch_semaphore_t;
typedef void *dispatch_queue_attr_t;
typedef void (*dispatch_function_t)(void *);
typedef uint64_t dispatch_time_t;

#define DISPATCH_QUEUE_SERIAL ((dispatch_queue_attr_t)0)
#define DISPATCH_TIME_NOW ((dispatch_time_t)0)
#define DISPATCH_TIME_FOREVER (~(dispatch_time_t)0)
#define QOS_CLASS_USER_INITIATED 0x19
#define QOS_CLASS_DEFAULT 0x15
#define QOS_CLASS_UTILITY 0x11

/* A serial queue (one job at a time, in order) on its own thread. */
dispatch_queue_t dispatch_queue_create(const char *label, dispatch_queue_attr_t attr);
/* The concurrent queue: every job on a new thread. */
dispatch_queue_t dispatch_get_global_queue(intptr_t identifier, uintptr_t flags);
void dispatch_async_f(dispatch_queue_t queue, void *context, dispatch_function_t work);
/* Reference counts are kept but objects are never freed (test processes are short-lived). */
void dispatch_retain(void *object);
void dispatch_release(void *object);

dispatch_semaphore_t dispatch_semaphore_create(intptr_t value);
intptr_t dispatch_semaphore_signal(dispatch_semaphore_t dsema);
/* 0 when the semaphore was taken, non-zero on timeout. */
intptr_t dispatch_semaphore_wait(dispatch_semaphore_t dsema, dispatch_time_t timeout);
/* CLOCK_MONOTONIC nanoseconds: `when` (DISPATCH_TIME_NOW: now) + delta. */
dispatch_time_t dispatch_time(dispatch_time_t when, int64_t delta);

#endif
