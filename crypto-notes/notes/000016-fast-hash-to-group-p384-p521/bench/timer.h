/* Core cycles without a cycle counter: a constant-rate clock, scaled by chains of dependent additions that run just
 * before and after each sample.  Items take turns, and move among the processors that they are given.  The program
 * reads only its own times. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__)
#define TURNS 200 /* of 80 additions in chain() */
#else
#define TURNS 2000 /* the clock may tick at 24 MHz */
#endif
#define CHAIN (80.0 * TURNS) /* cycles of chain() */
#define SAMPLE (4 * CHAIN)   /* cycles of a sample, at least */
#define GROUPS 24            /* samples of an item in a turn */

#if defined(__x86_64__)
static inline uint64_t now(void) {
  uint32_t lo, hi;
  __asm__ volatile("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi) : : "memory");
  return (uint64_t)hi << 32 | lo;
}
/* Register operands: some cores fold immediates. */
static __attribute__((noinline)) void chain(void) {
  uint64_t a = 1, b = 3, n = TURNS;
  __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
/* 60000 cycles by other means: dependent multiplications of three cycles. */
static void control(unsigned i) {
  uint64_t a = 3 + i, n = 500;
  __asm__ volatile(".p2align 6; 1: .rept 40; imul %0, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : : "cc");
}
/* Slow independent chains, 160 instructions apart.  They overlap less while a second thread shares the core. */
static __attribute__((noinline)) void window(void) {
  static const double x = 1.2345e200;
  double t;
  uint64_t n = 10;
  __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b"
                   : "+r"(n), "=&x"(t) : "m"(x) : "cc");
}
static void set_modes(void) {
  static const unsigned all_flags = 0x1fbf;
  __asm__ volatile("ldmxcsr %0" : : "m"(all_flags));
}
#elif defined(__aarch64__)
#include "dit.h"
static inline uint64_t now(void) {
  uint64_t t;
  __asm__ volatile("isb\nmrs %0, cntvct_el0\nisb" : "=r"(t) : : "memory");
  return t;
}
static __attribute__((noinline)) void chain(void) {
  uint64_t a = 1, b = 3, n = TURNS;
  __asm__ volatile(".p2align 6\n1:\n.rept 80\nadd %0, %0, %2\n.endr\nsubs %1, %1, 1\nb.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
static void control(unsigned i) {
  uint64_t a = i, b = 5, n = 500;
  __asm__ volatile(".p2align 6\n1:\n.rept 120\neor %0, %0, %2\n.endr\nsubs %1, %1, 1\nb.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
static void window(void) {} /* one thread a core */
static void set_modes(void) { dit_on(dit_features()); }
#endif

#if defined(__APPLE__)
#include <pthread/qos.h>
static void pin(int cpu) { (void)cpu, pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0); }
#else
#include <sched.h>
static void pin(int cpu) {
  cpu_set_t s;
  CPU_ZERO(&s);
  CPU_SET(cpu, &s);
  sched_setaffinity(0, sizeof s, &s);
}
#endif

struct item {
  const char *name, *form;
  void (*run)(unsigned i); /* on input number i */
  const void *arg;         /* copied to 'current' before the item runs */
  double per;              /* operations in one run */
  unsigned calls, n;
  double *cycles;
};
static const void *current;

static int less(const void *a, const void *b) { return (*(const double *)a > *(const double *)b) - (*(const double *)a < *(const double *)b); }
static double quantile(double *v, unsigned n, double q) {
  qsort(v, n, sizeof *v, less);
  return v[(unsigned)(q * (n - 1))];
}
static double overhead; /* of reading the clock */
static double ticks(void (*f)(void)) {
  uint64_t t = now();
  f();
  return now() - t - overhead;
}
static void idle(void) {}
static double sample(const struct item *it) {
  unsigned first = rand();
  uint64_t t = now();
  for (unsigned i = 0; i < it->calls; i++) it->run(first + i);
  t = now() - t;
#ifdef __AVX__
  __asm__ volatile("vzeroupper"); /* as the guard would; the probes are slow without it */
#endif
  return t - overhead;
}
static double crowding(void) {
  double before = ticks(chain), w = ticks(window), after = ticks(chain);
  return w / (before < after ? before : after) * CHAIN;
}

/* Keeps the samples that had the core alone and a steady clock. */
static __attribute__((noinline)) void turn(struct item *it, double alone) {
  volatile char *shift = __builtin_alloca(16 * (rand() % 256) + 16); /* another place of the stack each time */
  shift[0] = 0;
  current = it->arg;
  for (double warm = 0, c = ticks(chain); warm < 12e6 / CHAIN * c;) warm += sample(it); /* until the clock has settled */
  for (int i = 0; i < GROUPS; i++) {
    double before = ticks(chain), w = ticks(window), t = sample(it), v = ticks(window), after = ticks(chain);
    double c = before < after ? before : after;
    if ((w > v ? w : v) / c * CHAIN <= alone && before + after < 2.02 * c) it->cycles[it->n++] = t / c * CHAIN / it->calls / it->per;
  }
}

/* Prints name,form,samples,lower quartile,median for each item.  cpus is a list such as 2,3,8.  The cycles of window()
 * on a core of its own are measured, or given as WINDOW where the machine is never quiet. */
static void measure(struct item *items, unsigned count, unsigned rounds, const char *cpus) {
  int cpu[64], ncpu = 0;
  for (char *p = (char *)cpus; *p && ncpu < 64; p += *p == ',') cpu[ncpu++] = strtol(p, &p, 10);
  static double v[4000];
  for (int i = 0; i < 4000; i++) v[i] = ticks(idle);
  overhead = quantile(v, 4000, 0.5);
  for (int i = 0; i < 4000; i++) pin(cpu[i / 100 % ncpu]), v[i] = crowding();
  double alone = getenv("WINDOW") ? atof(getenv("WINDOW")) : quantile(v, 4000, 0.02);
  if (TURNS != 200) alone = 1e6; /* no probe */
  printf("window,step,0,%.0f,%.0f\n", alone, quantile(v, 4000, 0.5));
  alone *= 1.08;

  for (struct item *it = items; it < items + count; it++) {
    current = it->arg, it->calls = 4, sample(it);
    it->calls = 1 + SAMPLE / (sample(it) / 4 * CHAIN / ticks(chain));
    it->cycles = malloc(sizeof(double) * 5 * rounds * GROUPS);
  }
  for (unsigned round = 0; round < 5 * rounds; round++) { /* the later rounds are for items with few samples */
    unsigned start = rand(), step = rand() % 2 ? 1 : count - 1; /* other neighbours in time */
    for (unsigned i = 0; i < count; i++) {
      struct item *it = items + (start % count + i * step) % count;
      if (round >= rounds && 2 * it->n >= rounds * GROUPS) continue;
      for (int tries = 0; tries < 200; tries++) {
        pin(cpu[rand() % ncpu]);
        if (crowding() <= alone) break;
      }
      turn(it, alone);
    }
  }
  for (struct item *it = items; it < items + count; it++)
    if (it->n) printf("%s,%s,%u,%.1f,%.1f\n", it->name, it->form, it->n, quantile(it->cycles, it->n, 0.25), quantile(it->cycles, it->n, 0.5));
}
