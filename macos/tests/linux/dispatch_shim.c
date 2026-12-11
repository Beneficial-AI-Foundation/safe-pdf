/*
 * dispatch_shim.c — pthread implementation of macos/tests/linux/dispatch/dispatch.h (task
 * 13.11; test-only, Linux). Serial queues drain on one detached thread started on demand; the
 * global queue runs each job on a new detached thread; semaphores are a mutex, a condition
 * variable on CLOCK_MONOTONIC and a count. Failure to allocate or to start a thread aborts:
 * a test harness has no better answer.
 */
#include "dispatch/dispatch.h"

#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

struct job {
  dispatch_function_t work;
  void *context;
  struct job *next;
};

struct dispatch_queue_s {
  atomic_long refs;
  int concurrent;
  pthread_mutex_t mu;
  struct job *head, *tail;
  int draining;
};

struct dispatch_semaphore_s {
  atomic_long refs;
  pthread_mutex_t mu;
  pthread_cond_t cv;
  intptr_t value;
};

static void *xcalloc(size_t n) {
  void *p = calloc(1, n);
  if (p == NULL) {
    fprintf(stderr, "dispatch_shim: out of memory\n");
    abort();
  }
  return p;
}

static void start_detached(void *(*fn)(void *), void *arg) {
  pthread_attr_t a;
  pthread_t t;
  if (pthread_attr_init(&a) != 0 || pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED) != 0 ||
      pthread_create(&t, &a, fn, arg) != 0) {
    fprintf(stderr, "dispatch_shim: cannot start a thread\n");
    abort();
  }
  pthread_attr_destroy(&a);
}

dispatch_queue_t dispatch_queue_create(const char *label, dispatch_queue_attr_t attr) {
  (void)label;
  (void)attr;
  dispatch_queue_t q = xcalloc(sizeof *q);
  atomic_init(&q->refs, 1);
  pthread_mutex_init(&q->mu, NULL);
  return q;
}

static struct dispatch_queue_s global_queue = { .refs = 1, .concurrent = 1, .mu = PTHREAD_MUTEX_INITIALIZER };

dispatch_queue_t dispatch_get_global_queue(intptr_t identifier, uintptr_t flags) {
  (void)identifier;
  (void)flags;
  return &global_queue;
}

static void *run_one(void *arg) {
  struct job *j = arg;
  j->work(j->context);
  free(j);
  return NULL;
}

static void *drain(void *arg) {
  dispatch_queue_t q = arg;
  for (;;) {
    pthread_mutex_lock(&q->mu);
    struct job *j = q->head;
    if (j == NULL) {
      q->draining = 0;
      pthread_mutex_unlock(&q->mu);
      return NULL;
    }
    q->head = j->next;
    if (q->head == NULL) q->tail = NULL;
    pthread_mutex_unlock(&q->mu);
    j->work(j->context);
    free(j);
  }
}

void dispatch_async_f(dispatch_queue_t q, void *context, dispatch_function_t work) {
  struct job *j = xcalloc(sizeof *j);
  j->work = work;
  j->context = context;
  if (q->concurrent) {
    start_detached(run_one, j);
    return;
  }
  pthread_mutex_lock(&q->mu);
  if (q->tail != NULL) q->tail->next = j; else q->head = j;
  q->tail = j;
  int start = !q->draining;
  q->draining = 1;
  pthread_mutex_unlock(&q->mu);
  if (start) start_detached(drain, q);
}

/* Both object kinds start with the count. */
void dispatch_retain(void *object) {
  atomic_fetch_add((atomic_long *)object, 1);
}

void dispatch_release(void *object) {
  if (atomic_fetch_sub((atomic_long *)object, 1) <= 0) {
    fprintf(stderr, "dispatch_shim: over-release of %p\n", object);
    abort();
  }
}

dispatch_semaphore_t dispatch_semaphore_create(intptr_t value) {
  if (value < 0) return NULL;
  dispatch_semaphore_t s = xcalloc(sizeof *s);
  atomic_init(&s->refs, 1);
  pthread_mutex_init(&s->mu, NULL);
  pthread_condattr_t ca;
  pthread_condattr_init(&ca);
  pthread_condattr_setclock(&ca, CLOCK_MONOTONIC);
  pthread_cond_init(&s->cv, &ca);
  pthread_condattr_destroy(&ca);
  s->value = value;
  return s;
}

intptr_t dispatch_semaphore_signal(dispatch_semaphore_t s) {
  pthread_mutex_lock(&s->mu);
  s->value++;
  pthread_cond_signal(&s->cv);
  pthread_mutex_unlock(&s->mu);
  return 0;
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

dispatch_time_t dispatch_time(dispatch_time_t when, int64_t delta) {
  if (when == DISPATCH_TIME_FOREVER) return when;
  uint64_t base = when == DISPATCH_TIME_NOW ? now_ns() : when;
  if (delta < 0) return (uint64_t)-delta > base ? 1 : base - (uint64_t)-delta;
  if ((uint64_t)delta >= DISPATCH_TIME_FOREVER - base) return DISPATCH_TIME_FOREVER - 1;
  return base + (uint64_t)delta;
}

intptr_t dispatch_semaphore_wait(dispatch_semaphore_t s, dispatch_time_t timeout) {
  pthread_mutex_lock(&s->mu);
  int rc = 0;
  while (s->value == 0 && rc == 0) {
    if (timeout == DISPATCH_TIME_NOW) {
      rc = ETIMEDOUT;
    } else if (timeout == DISPATCH_TIME_FOREVER) {
      rc = pthread_cond_wait(&s->cv, &s->mu);
    } else {
      struct timespec ts = { (time_t)(timeout / 1000000000u), (long)(timeout % 1000000000u) };
      rc = pthread_cond_timedwait(&s->cv, &s->mu, &ts);
      if (rc != 0 && rc != ETIMEDOUT) rc = 0; /* spurious error: retry */
    }
  }
  intptr_t r = 0;
  if (s->value > 0) s->value--; else r = 1;
  pthread_mutex_unlock(&s->mu);
  return r;
}
