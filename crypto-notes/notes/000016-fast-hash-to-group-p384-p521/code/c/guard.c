/* What surrounds a call on secrets: the processor's modes before, and the clearing of registers and stack after.
 * The reasons are in note 000002, writeup/13-constant-time.md.  Disabling speculative store bypass is left to the process. */
#include "derive.h"

#if !defined(__OPTIMIZE__) && !defined(FE_CHECK)
#error "unoptimised code uses more stack than is cleared"
#endif
#define DEPTH (GUARD_DEPTH + GUARD_SIGNAL)
#define CLEARS __attribute__((noinline, zero_call_used_regs("all")))

#if defined(__x86_64__)
/* Vector multiplications take a time that does not depend on their operands only with all flags of MXCSR set. */
typedef unsigned mode;
static inline mode enter(void) {
  static const unsigned all_flags = 0x1fbf;
  mode saved;
  __asm__ volatile("stmxcsr %0; ldmxcsr %1; lfence" : "=m"(saved) : "m"(all_flags) : "memory");
  return saved;
}
static inline void leave(mode saved) { __asm__ volatile("lfence; ldmxcsr %0" : : "m"(saved) : "memory"); }

/* The compiler clears the registers that its target has; the assembly of a backend may use more. */
static CLEARS void clear_registers(void) {
#if defined(BACKEND_IFMA)
  __asm__ volatile(".irp n,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vpxord %%xmm\\n, %%xmm\\n, %%xmm\\n; .endr\n\t"
                   ".irp n,0,1,2,3,4,5,6,7; kxorq %%k\\n, %%k\\n, %%k\\n; .endr" : : : "memory");
#endif
#if !defined(BACKEND_PORTABLE)
  __asm__ volatile("vzeroall" : : : "memory", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
                   "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
#endif
  __asm__ volatile("xorl %%eax, %%eax" : : : "rax", "cc", "memory");
}

#elif defined(__aarch64__)
#include "dit.h"
typedef unsigned mode;
static inline mode enter(void) {
  static unsigned cpu; /* 0 until asked; every thread stores the same value */
  unsigned c = __atomic_load_n(&cpu, __ATOMIC_RELAXED);
  if (!c) __atomic_store_n(&cpu, c = dit_features(), __ATOMIC_RELAXED);
  return dit_on(c);
}
static inline void leave(mode saved) { dit_off(saved); }
static CLEARS void clear_registers(void) { __asm__ volatile("cmp xzr, xzr" : : : "cc", "memory"); }

#else
#error "x86-64 or AArch64"
#endif

/* Reads the stack downwards in steps below a page, so that no frame steps over a guard page. */
static __attribute__((noinline, no_sanitize_address)) void probe_stack(void) {
  const volatile uint8_t *top = __builtin_frame_address(0);
  for (size_t i = 0; i <= DEPTH + 2048; i += 2048) (void)top[-(ptrdiff_t)i];
}

static CLEARS void clear_stack(void) {
  uint64_t pad[DEPTH / 8];
  for (size_t i = DEPTH / 8; i > 0; i -= 8) {
    for (size_t j = 1; j <= 8; j++) pad[i - j] = 0;
    __asm__ volatile("" : : "r"(pad) : "memory");
  }
}

void guarded(map_fn *run, void *out, const uint8_t *in) {
  probe_stack();
  mode saved = enter();
  run(out, in);
  clear_registers(); /* first, so that a signal during the next step saves nothing below it */
  clear_stack();
  leave(saved);
}
