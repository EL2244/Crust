/* This processor. The state is set by the return from a signal, with the trap flag on. */
#define _GNU_SOURCE
#define NREG 16
#include <signal.h>
#include <sys/mman.h>
#include <ucontext.h>
#include "front.h"
static const int ix[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI, REG_RDI, REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15};
static struct state *S; static volatile int sig; static gregset_t back; static u128 backv[16];
static void start(int n, siginfo_t *i, void *v) {
  mcontext_t *c = &((ucontext_t *)v)->uc_mcontext; memcpy(back, c->gregs, sizeof back); memcpy(backv, c->fpregs->_xmm, 256);
  for (int k = 0; k < 16; k++) { c->gregs[ix[k]] = S->r[k]; memcpy(&c->fpregs->_xmm[k], &S->v[k], 16); }
  ((u64 *)c->fpregs)[64] |= 2; /* the vector registers are in use */
  c->gregs[REG_RIP] = S->ip; c->gregs[REG_EFL] = S->flags | 0x302;
}
static void stop(int n, siginfo_t *i, void *v) {
  mcontext_t *c = &((ucontext_t *)v)->uc_mcontext; sig = n;
  for (int k = 0; k < 16; k++) { S->r[k] = c->gregs[ix[k]]; memcpy(&S->v[k], &c->fpregs->_xmm[k], 16); }
  S->ip = c->gregs[REG_RIP]; S->flags = c->gregs[REG_EFL] & 0xcd5; memcpy(c->gregs, back, sizeof back); memcpy(c->fpregs->_xmm, backv, 256);
}
static int step(struct state *s) { S = s; raise(SIGUSR1); return sig == SIGTRAP ? 0 : sig; }
int main(void) {
  u8 *m = mmap((void *)DATA, 0x3000, 7, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  stack_t st = {malloc(1 << 16), 0, 1 << 16}; sigaltstack(&st, 0);
  struct sigaction a = {0}; a.sa_flags = SA_SIGINFO | SA_ONSTACK; a.sa_sigaction = start; sigaction(SIGUSR1, &a, 0);
  a.sa_sigaction = stop; int ss[] = {SIGTRAP, SIGSEGV, SIGFPE, SIGILL, SIGBUS}; for (int k = 0; k < 5; k++) sigaction(ss[k], &a, 0);
  front(m);
}
