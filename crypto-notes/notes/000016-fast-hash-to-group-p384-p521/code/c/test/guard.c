/* What guarded() promises: the mode is set during the call and restored after it, registers and every map's stack are cleared,
 * and no guard page is skipped.
 * Each call runs on a stack of its own that is painted first. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#include "../derive.h"
#ifdef __aarch64__
#include <elf.h>
#include <signal.h>
#include <sys/auxv.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
/* The library asks this function, so a test can report other features than the processor has. */
unsigned long __getauxval(unsigned long);
static unsigned long *reported, asked;
unsigned long getauxval(unsigned long type) { return reported && type == AT_HWCAP ? asked++, *reported : __getauxval(type); }
#define HAS(bits) ((__getauxval(AT_HWCAP) & (bits)) == (bits))
#endif

#define PAINT 0x5c
static uint8_t stack[1 << 17] __attribute__((aligned(64))), in[264];
static uint64_t out[54], during;
static ucontext_t home, away;
static map_fn *map;
static int with_guard;

static uint64_t mode(void) {
#if defined(__x86_64__)
  return __builtin_ia32_stmxcsr();
#else
  uint64_t v = 0;
  if (HAS(HWCAP_DIT)) __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(v));
  return v;
#endif
}
static void look(void *o, const uint8_t *i) { (void)o, (void)i, during = mode(); }

/* A map that leaves a mark in every register that it may change, and a call that stores them afterwards. */
#define MARK 0x5a5a5a5a5a5a5a5a
static uint64_t regs[32 + 32 * 8 + 8];
#if defined(__x86_64__)
#define GENERAL "rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11"
#define LOW "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15"
#define ALL LOW ",16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31"
#if defined(BACKEND_IFMA)
#define FILL ".irp n," ALL "; vpbroadcastq %%rax, %%zmm\\n; .endr; .irp n,0,1,2,3,4,5,6,7; kmovq %%rax, %%k\\n; .endr"
#define KEEP ".irp n," ALL "; vmovdqu64 %%zmm\\n, 256+64*\\n(%%rbx); .endr; .irp n,0,1,2,3,4,5,6,7; kmovq %%k\\n, 2304+8*\\n(%%rbx); .endr"
#elif defined(BACKEND_ADX)
#define FILL "vmovq %%rax, %%xmm0; .irp n," LOW "; vpbroadcastq %%xmm0, %%ymm\\n; .endr"
#define KEEP ".irp n," LOW "; vmovdqu %%ymm\\n, 256+64*\\n(%%rbx); .endr"
#else
#define FILL ".irp n," LOW "; movq %%rax, %%xmm\\n; punpcklqdq %%xmm\\n, %%xmm\\n; .endr"
#define KEEP ".irp n," LOW "; movdqu %%xmm\\n, 256+64*\\n(%%rbx); .endr"
#endif
static __attribute__((naked)) void mark(__attribute__((unused)) void *o, __attribute__((unused)) const uint8_t *i) {
  __asm__("endbr64; .irp r," GENERAL "; movabsq %0, %%\\r; .endr; " FILL "; ret" : : "i"(MARK));
}
static void call(void (*f)(map_fn *, void *, const uint8_t *), map_fn *run) {
  void *o = out, *i = in;
  __asm__ volatile("movq %%rsp, %%r12; subq $128, %%rsp; andq $-16, %%rsp; call *%%rax; movq %%r12, %%rsp\n\t"
                   ".set at, 0; .irp r," GENERAL "; movq %%\\r, at(%%rbx); .set at, at + 8; .endr; " KEEP
                   : "+a"(f), "+D"(run), "+S"(o), "+d"(i) : "b"(regs) : "rcx", "r8", "r9", "r10", "r11", "r12", "memory", "cc", "xmm0", "xmm1",
                     "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}
#else
#define GENERAL "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18"
#define VECTOR "0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31"
void mark(void *o, const uint8_t *i);
__asm__(".text; .p2align 2; mark: hint 34; movz x0, 0x5a5a; orr x0, x0, x0, lsl 16; orr x0, x0, x0, lsl 32\n"
        ".irp n," GENERAL "\nmov x\\n, x0\n.endr\n.irp n," VECTOR "\ndup v\\n\\().2d, x0\n.endr\nret");
static void call(void (*f)(map_fn *, void *, const uint8_t *), map_fn *map) {
  register map_fn *run __asm__("x0") = map;
  register void *o __asm__("x1") = out, *i __asm__("x2") = in;
  register uint64_t *to __asm__("x19") = regs;
  __asm__ volatile("blr %4\n.irp n," GENERAL "\nstr x\\n, [x19, 8*\\n]\n.endr\n.irp n," VECTOR "\nstr q\\n, [x19, 256+64*\\n]\n.endr"
                   : "+r"(run), "+r"(o), "+r"(i) : "r"(to), "r"(f) : "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
                     "x15", "x16", "x17", "x18", "x30", "memory", "cc", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11",
                     "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
}
#endif
static void unguarded(map_fn *run, void *o, const uint8_t *i) { run(o, i); }
static int marks(void (*f)(map_fn *, void *, const uint8_t *)) {
  int n = 0;
  call(f, mark);
  for (size_t i = 0; i < sizeof regs / 8; i++) n += regs[i] == MARK;
  return n;
}

/* Whether the registers after a map depend on its input. */
static int remembers(map_fn *run) {
  static uint64_t first[sizeof regs / 8];
  memset(in, 0x31, sizeof in);
  call(guarded, run);
  memcpy(first, regs, sizeof regs);
  memset(in, 0x77, sizeof in);
  call(guarded, run);
  return memcmp(first, regs, sizeof regs) != 0;
}

static void body(void) {
  if (with_guard) guarded(map, out, in);
  else map(out, in);
}
/* The distance from the top of the stack to the lowest byte that the call wrote, and to the lowest that it left nonzero. */
static void depths(size_t *written, size_t *left) {
  memset(stack, PAINT, sizeof stack);
  getcontext(&away);
  away.uc_stack.ss_sp = stack, away.uc_stack.ss_size = sizeof stack, away.uc_link = &home;
  makecontext(&away, body, 0);
  swapcontext(&home, &away);
  size_t i = 0;
  while (stack[i] == PAINT) i++;
  *written = sizeof stack - i;
  while (stack[i] == 0) i++;
  *left = sizeof stack - i;
}

/* Whether a call on a short stack writes below the page that guards it, before it ends there. */
static int jumps(void) {
  long page = sysconf(_SC_PAGESIZE);
  uint8_t *below = mmap(0, 65536 + page + 32768, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0), *guard = below + 65536;
  int written = 0;
  mprotect(guard, page, PROT_NONE);
  memset(below, PAINT, 65536);
  for (size_t left = 256; left < 32768; left += left < 12288 ? 384 : 2048) {
    if (!fork()) {
      getcontext(&away);
      away.uc_stack.ss_sp = guard + page, away.uc_stack.ss_size = left, away.uc_link = &home;
      makecontext(&away, body, 0);
      swapcontext(&home, &away);
      _exit(0);
    }
    wait(0);
  }
  for (size_t i = 0; i < 65536; i++) written |= below[i] != PAINT;
  munmap(below, 65536 + page + 32768);
  return written;
}

#ifdef __aarch64__
/* Whether a call, followed step by step, reads (r), sets (s) and writes back (w) the bit, passes the barriers sb (b) or
 * dsb (d) and isb (i) and clears the flags (c) in this order around the map (m), where the system reports these features. */
static void nothing(void *o, const uint8_t *i) { (void)o, (void)i; }
static int passes(const char *order, unsigned long features) {
  char seen[16] = "";
  size_t n = 0;
  int status;
  pid_t child = fork();
  if (!child) {
    reported = &features;
    if (ptrace(PTRACE_TRACEME, 0, 0, 0)) _exit(1);
    raise(SIGSTOP);
    guarded(nothing, out, in);
    guarded(nothing, out, in);
    _exit(asked != 1);
  }
  for (int signal = 0; waitpid(child, &status, 0) == child && WIFSTOPPED(status); ptrace(PTRACE_SINGLESTEP, child, 0, signal)) {
    struct user_regs_struct at;
    ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &(struct iovec){&at, sizeof at});
    uint32_t op = (uint32_t)ptrace(PTRACE_PEEKTEXT, child, at.pc, 0);
    char c = at.pc == (uintptr_t)nothing ? 'm' : op >> 5 == 0xd53b42a0 >> 5 ? 'r' : op == 0xd503415f ? 's' : op >> 5 == 0xd51b42a0 >> 5 ? 'w'
           : op == 0xd50330ff ? 'b' : op == 0xd503379f ? 'd' : op == 0xd5033fdf ? 'i' : op == 0xeb1f03ff ? 'c' : 0;
    if (c && n + 1 < sizeof seen) seen[n++] = c;
    signal = WSTOPSIG(status) == SIGTRAP || WSTOPSIG(status) == SIGSTOP ? 0 : WSTOPSIG(status);
  }
  return !strcmp(seen, order) && WIFEXITED(status) && !WEXITSTATUS(status);
}
#endif

int main(void) {
  int wrong = 0, cases = 0;
#ifdef __aarch64__
  /* Two calls each, before this process has asked, with all other features absent and present. */
  static const struct { const char *order; unsigned long features; } systems[] = {
      {"dimcdimc", 0}, {"bmcbmc", HWCAP_SB}, {"rsdimcwrsdimcw", HWCAP_DIT}, {"rsbmcwrsbmcw", HWCAP_DIT | HWCAP_SB}};
  for (int i = 0; i < 8; i++) {
    unsigned long features = systems[i / 2].features, others = i % 2 ? ~(unsigned long)(HWCAP_DIT | HWCAP_SB) : 0;
    if (!HAS(features)) fprintf(stderr, "skip %s: no DIT or SB\n", systems[i / 2].order);
    else if (cases++, !passes(systems[i / 2].order, features | others)) wrong++, printf("not traced in the order %s\n", systems[i / 2].order);
  }
#endif
  size_t deepest = 0, cleared, left, used;
  memset(in, 0x77, sizeof in);
  setrlimit(RLIMIT_CORE, &(struct rlimit){0, 0});
  for (int curve = 0; curve < 2; curve++)
    for (const struct map *m = curve ? p521_maps : p384_maps; m->name; m++, cases++) {
      map = m->run;
      with_guard = 0, depths(&used, &left);
      with_guard = 1, depths(&cleared, &left);
      if (remembers(map)) wrong++, printf("registers depend on the input: %s\n", m->name);
      if (jumps()) wrong++, printf("guard page skipped: %s\n", m->name);
      if (used > deepest) deepest = used;
      if (used > GUARD_DEPTH || cleared < GUARD_DEPTH + GUARD_SIGNAL || left > 256) wrong++, printf("not cleared: %s %zu %zu %zu\n", m->name, used, cleared, left);
    }
  uint64_t before = mode();
  guarded(look, out, in);
#if defined(__x86_64__)
  if (during != 0x1fbf || before == 0x1fbf) wrong++, puts("MXCSR not set");
#else
  if (HAS(HWCAP_DIT)) {
    if (!during || before) wrong++, puts("DIT not set");
    __asm__ volatile("msr s3_3_c4_c2_5, %0" : : "r"(during) : "memory");
    guarded(look, out, in);
    if (!during || !mode()) wrong++, puts("DIT not left set");
    __asm__ volatile("msr s3_3_c4_c2_5, xzr" : : : "memory");
  }
#endif
  if (marks(unguarded) < 40 || marks(guarded)) wrong++, puts("registers not cleared");
  if (mode() != before) wrong++, puts("mode not restored");
  printf("%d cases, %d wrong; deepest stack %zu bytes\n", cases, wrong, deepest);
  return wrong != 0;
}
