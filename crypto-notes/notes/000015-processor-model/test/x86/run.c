/* run N [SEED]: executes every stub of gen.py on N states and writes the states before and after.
   Record: 8 words (form, outcome, stub, next, T, buffer, rip after, 1 with AVX-512
   plus 256 times the floating-point flags raised), then twice 288 words of
   registers (numbered as Loc) and the 1024 bytes of the buffer.
   Outcome: 0 done, 1 fault, 2 the processor lacks the instruction.
   The states of a form depend on the seed and its number only. */
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <xmmintrin.h>
typedef uint64_t u64;
extern struct { u64 stub, next, t; int64_t base, index, scale, jreg, fp, ret, imm, disp, div; } forms[];
extern u64 nforms, wide, sbefore[288], safter[288], fin, fout, taken;
extern unsigned char buf[1024];
void run_stub(u64);
static u64 s;
/* SplitMix64 */
static u64 rnd(void) { u64 z = s += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static u64 pool[4];
static u64 edge(void) { u64 r = rnd(), b = 1ull << (r & 63); switch (r >> 6 & 7) {
  case 0: return 0; case 1: return ~0ull; case 2: return b; case 3: return b - 1; case 4: return -b; case 5: return ~b;
  case 6: return b + 1; default: return 1ull << (r & 32 ? 63 : 31); } }
static u64 dbl(void) { u64 r = rnd(), m = rnd() >> 12; int k = r & 63; if (k < 52) m = m >> k << k;
  return (r >> 63 << 63) | (u64)(1000 + (r >> 8) % 120) << 52 | m; }
static u64 special(void) { static const u64 t[] = {0, 0x7ff0000000000000, 0x7ff8000000000001, 0x7ff0000000000002, 1,
  0x000fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff, 0x3ff0000000000000, 0x3fe0000000000000, 0x3ff8000000000000,
  0x4330000000000000, 0x1ff0000000000001, 0x2000000000000000, 0x5ff0000000000000, 0x3fd0000000000000};
  u64 r = rnd(); return t[r & 15] | r >> 63 << 63; }
static u64 bytes(void) { static const unsigned char t[] = {0, 1, 0x7f, 0x80, 0xff, 0xfe, 0x40, 0x0f}; u64 v = 0, r = rnd();
  for (int i = 0; i < 8; i++) v = v << 8 | t[r >> 3 * i & 7]; return v; }
static u64 ends(int w) { u64 v = 0, top = 1ull << (w - 1); /* elements of w bits at the ends of their ranges */
  for (int i = 0; i < 64; i += w) v |= ((u64[]){top, top - 1, -1ull, 0}[rnd() & 3] & (2 * top - 1)) << i;
  return v; }
static u64 word(int mode) { switch (mode) {
  case 0: return rnd(); case 1: return edge(); case 2: return rnd() & 127; case 3: return dbl(); case 4: return special();
  case 5: return bytes(); case 6: return pool[rnd() & 3]; case 7: return rnd() >> (rnd() & 63);
  case 8: return rnd() & 1 ? dbl() : special();
  case 12: return ends(16); case 13: return ends(32); case 14: return ends(rnd() & 1 ? 64 : 8);
  case 11: return rnd() & (u64[]){~0ull, ~0ull, 63, 0x1f0000001f, 0xf000f000f000f}[rnd() % 5]; /* shift counts among data */ default: return word(rnd() % 9); } }
static sigjmp_buf jb;
static void on(int sig) { siglongjmp(jb, sig == SIGTRAP ? SIGILL : sig); }
int main(int c, char **v) {
  u64 n = strtoull(v[1], 0, 0), seed = c > 2 ? strtoull(v[2], 0, 0) : 1;
  static char alt[65536]; stack_t st = {alt, 0, sizeof alt}; sigaltstack(&st, 0);
  struct sigaction a = {0}; a.sa_handler = on; a.sa_flags = SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &a, 0); sigaction(SIGILL, &a, 0); sigaction(SIGBUS, &a, 0); sigaction(SIGFPE, &a, 0); sigaction(SIGTRAP, &a, 0);
  mprotect(buf + 1024, 4096, PROT_NONE); /* accesses near the end of the buffer show their size */
  for (u64 f = 0; f < nforms; f++) for (u64 t = 0; t < n; t++) {
    static u64 b0[128]; int mode = t % 15;
    if (!t) { s = seed << 32 ^ f; s = rnd(); }
    if (forms[f].fp) mode = (int[]){3, 3, 3, 8, 8, 4, 0, 6, 9, 3, 8, 7}[mode % 12];
    for (int i = 0; i < 4; i++) pool[i] = word(forms[f].fp ? 8 : 9);
    pool[3] = forms[f].fp ? pool[2] ^ 1ull << 63 : pool[3];
    if (!forms[f].fp && forms[f].imm) for (int i = 0; i < 3; i++) pool[i] = forms[f].imm + i - 1;
    if (!forms[f].fp && forms[f].imm && (mode == 10 || mode == 11)) mode = 6;
    for (int i = 0; i < 288; i++) sbefore[i] = word(mode);
    for (int i = 24; i < 32; i++) if (rnd() & 1) sbefore[i] = rnd() | (rnd() & 3 ? 0 : 0xffff);
    for (int i = 0; i < 128; i++) b0[i] = word(mode);
    for (int i = 16; i < 24; i++) sbefore[i] = i < 20 ? rnd() & 1 : 0;
    sbefore[20] = forms[f].fp ? 0x1f80 : 0x1f80 | (rnd() & 0xe07f);
    if (forms[f].div && t % 4) sbefore[2] = t % 4 == 1 ? 0 : sbefore[2] >> (rnd() & 63); /* quotients that fit */
    u64 p = (u64)buf + 384 + (rnd() & 3 ? rnd() % 4 * 64 : rnd() & 1 ? rnd() % 32 * 8 : rnd() % 256);
    sbefore[4] = (u64)buf + 256 + rnd() % 64 * 8;
    if (forms[f].base >= 0) { sbefore[forms[f].base] = p; if (forms[f].index >= 0) sbefore[forms[f].index] = rnd() & 3 ? 0 : rnd() % 8; }
    else if (forms[f].index >= 0) sbefore[forms[f].index] = p / forms[f].scale;
    if (t % 4 == 3 && forms[f].base >= 0 && forms[f].base != 4) {
      sbefore[forms[f].base] = (u64)buf + 1024 - forms[f].disp - (1 << rnd() % 7) + (rnd() & 1);
      if (forms[f].index >= 0) sbefore[forms[f].index] = 0; }
    if (forms[f].base == 7 && forms[f].index == 1 && !forms[f].disp) sbefore[1] = 1 + rnd() % 8; /* rep stosq: a count of 0 has no meaning in the model */
    if (forms[f].jreg >= 0) sbefore[forms[f].jreg] = forms[f].t;
    if (forms[f].ret) b0[(sbefore[4] - (u64)buf) / 8] = forms[f].t;
    fin = 2 | sbefore[16] | sbefore[17] << 6 | sbefore[18] << 7 | sbefore[19] << 11;
    memcpy(buf, b0, 1024);
    int sig = sigsetjmp(jb, 0);
    if (!sig) run_stub(forms[f].stub); else _mm_setcsr(0x1f80);
    safter[16] = fout & 1; safter[17] = fout >> 6 & 1; safter[18] = fout >> 7 & 1; safter[19] = fout >> 11 & 1;
    u64 raised = 0; /* floating point: the flags that were raised; the record shows MXCSR = 0x1fbf */
    if (forms[f].fp) { raised = sig ? 0 : safter[20] & 63; sbefore[20] = safter[20] = 0x1fbf; }
    u64 h[8] = {f, sig == SIGILL ? 2 : !!sig, forms[f].stub, forms[f].next, forms[f].t, (u64)buf, taken ? forms[f].t : forms[f].next, wide | raised << 8};
    fwrite(h, 8, 8, stdout); fwrite(sbefore, 8, 288, stdout); fwrite(b0, 8, 128, stdout); fwrite(safter, 8, 288, stdout); fwrite(buf, 8, 128, stdout);
    if (sig == SIGILL) break;
  }
  return 0;
}
