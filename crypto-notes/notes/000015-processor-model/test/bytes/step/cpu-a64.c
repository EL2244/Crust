/* This processor. The state is set by the return from a signal. The next fetch finds a breakpoint or no code. */
#define _GNU_SOURCE
#define NREG 32
#include <signal.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <asm/sigcontext.h>
#include "front.h"
static struct state *S; static volatile int sig; static mcontext_t back;
static struct fpsimd_context *fp(mcontext_t *c) { return (void *)c->__reserved; }
static void start(int n, siginfo_t *i, void *v) {
  mcontext_t *c = &((ucontext_t *)v)->uc_mcontext; back = *c;
  memcpy(c->regs, S->r, 248); c->sp = S->r[31]; c->pc = S->ip; c->pstate = S->flags << 28; memcpy(fp(c)->vregs, S->v, 512);
}
static void stop(int n, siginfo_t *i, void *v) {
  mcontext_t *c = &((ucontext_t *)v)->uc_mcontext; sig = c->pc == CODE ? n : 0;
  memcpy(S->r, c->regs, 248); S->r[31] = c->sp; S->ip = c->pc; S->flags = c->pstate >> 28 & 15; memcpy(S->v, fp(c)->vregs, 512);
  memcpy(c->regs, back.regs, 248); c->sp = back.sp; c->pc = back.pc; c->pstate = back.pstate; memcpy(fp(c)->vregs, fp(&back)->vregs, 512);
}
static int step(struct state *s) { S = s; __builtin___clear_cache((char *)CODE, (char *)CODE + 4096); raise(SIGUSR1); return sig; }
int main(void) {
  u8 *m = mmap((void *)DATA, 0x3000, 3, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mprotect((void *)CODE, 0x1000, 7)) return fputs("this needs pages of 4 kB\n", stderr), 1;
  stack_t st = {malloc(1 << 16), 0, 1 << 16}; sigaltstack(&st, 0);
  struct sigaction a = {0}; a.sa_flags = SA_SIGINFO | SA_ONSTACK; a.sa_sigaction = start; sigaction(SIGUSR1, &a, 0);
  a.sa_sigaction = stop; int ss[] = {SIGTRAP, SIGSEGV, SIGILL, SIGBUS}; for (int k = 0; k < 4; k++) sigaction(ss[k], &a, 0);
  front(m);
}
