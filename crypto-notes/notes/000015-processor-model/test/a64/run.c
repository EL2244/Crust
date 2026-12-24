/* run N [SEED]: executes every stub of gen.py on N states and writes the states before and after.
   Record: 8 words (form, outcome, stub, next, T, buffer, address after, 0), then twice 288 words of registers
   (numbered as Loc, see gen.py) and the 1024 bytes of the buffer.  Outcome: 0 done, 1 fault, 2 the processor
   lacks the instruction. */
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
typedef uint64_t u64;
extern struct { u64 stub, next, t; int64_t base, index, disp, ret, fp, scratch, imm; } forms[];
extern u64 nforms, sbefore[288], safter[288], taken, hasdit, vlbits;
extern unsigned char buf[1024];
void run_stub(u64);
#define X(n) (32 + 8 * (n) + 7)
#define SPL (32 + 8 * 31 + 5)
#define FPSR (32 + 8 * 31 + 7)
#define DIT (32 + 8 * 31 + 6)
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
static u64 bytes(void) { static const unsigned char t[] = {0, 1, 0x7f, 0x80, 0xff, 0xfe, 0x40, 0x0f, 0x10, 0x1f, 0x20, 0x3f}; u64 v = 0, r = rnd();
  for (int i = 0; i < 8; i++) v = v << 8 | t[(r >> 4 * i & 15) % 12]; return v; }
static u64 lanes(void) { int w = rnd() & 1 ? 16 : 32; u64 v = 0, top = 1ull << (w - 1); /* elements at the ends of their ranges */
  for (int i = 0; i < 64; i += w) { u64 r = rnd(), t[] = {top, top, top + 1, top - 1, 0, 1, -1ull, top >> 1}; v |= (t[r & 7] & (2 * top - 1)) << i; }
  return v; }
static u64 word(int mode) { switch (mode) {
  case 0: return rnd(); case 1: return edge(); case 2: return rnd() & 127; case 3: return dbl(); case 4: return special();
  case 5: return bytes(); case 6: return pool[rnd() & 3]; case 7: return rnd() >> (rnd() & 63);
  case 8: return rnd() & 1 ? dbl() : special();
  case 9: return rnd() & 1 ? (u64)(uint32_t)rnd() : (u64)(int64_t)(int32_t)rnd();
  case 11: return lanes();
  default: return word(rnd() % 10); } }
static sigjmp_buf jb;
static void on(int sig) { siglongjmp(jb, sig); }
int main(int c, char **v) {
  u64 n = strtoull(v[1], 0, 0); s = c > 2 ? strtoull(v[2], 0, 0) : 1;
#ifdef HWCAP_DIT
  hasdit = (getauxval(AT_HWCAP) & HWCAP_DIT) != 0;
#endif
  static char alt[65536]; stack_t st = {alt, 0, sizeof alt}; sigaltstack(&st, 0);
  struct sigaction a = {0}; a.sa_handler = on; a.sa_flags = SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &a, 0); sigaction(SIGILL, &a, 0); sigaction(SIGBUS, &a, 0); sigaction(SIGFPE, &a, 0);
  mprotect(buf + 1024, 4096, PROT_NONE);
  for (u64 f = 0; f < nforms; f++) for (u64 t = 0; t < n; t++) {
    static u64 b0[128]; int mode = t % 12;
    if (forms[f].fp) mode = (int[]){3, 3, 3, 8, 8, 4, 0, 6, 3, 3, 8, 7}[mode];
    for (int i = 0; i < 4; i++) pool[i] = word(forms[f].fp ? 8 : 10);
    if (forms[f].imm && t % 24 < 12) for (int i = 0; i < 3; i++) pool[i] = forms[f].imm + i - 1;
    for (int i = 0; i < 288; i++) sbefore[i] = word(mode);
    for (int i = 0; i < 128; i++) b0[i] = word(mode);
    for (int i = 16; i < 20; i++) sbefore[i] = rnd() & 1;
    sbefore[20] = forms[f].fp ? 0 : (rnd() & 3) ? 0 : rnd() & 0x03c00000;
    sbefore[FPSR] = rnd() & 0x9f;
    sbefore[DIT] = hasdit & rnd();
    if (vlbits) for (int n = 0; n < 16; n++) sbefore[32 + 8 * n + 4] = rnd() & ((1ull << (vlbits / 8)) - 1) & (rnd() & 1 ? ~0ull : 0x0101010101010101ull);
    u64 p = (u64)buf + 384 + (rnd() & 3 ? rnd() % 4 * 64 : rnd() & 1 ? rnd() % 32 * 8 : rnd() % 256);
    sbefore[SPL] = (u64)buf + 256 + rnd() % 16 * 16 + (t % 8 == 7 ? 8 : 0);
    if (forms[f].base >= 0 && forms[f].base < 31) {
      sbefore[X(forms[f].base)] = p;
      if (forms[f].index >= 0) sbefore[X(forms[f].index)] = rnd() & 3 ? 0 : rnd() % 8;
      if (t % 4 == 3) { sbefore[X(forms[f].base)] = (u64)buf + 1024 - forms[f].disp - (1 << rnd() % 7) + (rnd() & 1);
        if (forms[f].index >= 0) sbefore[X(forms[f].index)] = 0; } }
    if (forms[f].base == 32) sbefore[SPL] = (u64)buf + 256 + rnd() % 16 * 16 + (t % 8 == 7 ? 8 : 0);
    if (forms[f].base == 32 && forms[f].index >= 0) sbefore[X(forms[f].index)] = rnd() % 64;
    /* a large offset: the base lies so that the access falls in the buffer */
    if (forms[f].disp > 128 || forms[f].disp < -128) {
      if (forms[f].base >= 0 && forms[f].base < 31) sbefore[X(forms[f].base)] = (u64)buf + 448 - forms[f].disp + rnd() % 8 * 8;
      if (forms[f].base == 32) sbefore[SPL] = ((u64)buf + 448 - forms[f].disp + rnd() % 4 * 16) / 16 * 16 + (t % 8 == 7 ? 8 : 0);
    }
    if (forms[f].ret >= 0) sbefore[X(forms[f].ret)] = forms[f].t;
    sbefore[X(forms[f].scratch)] = (u64)sbefore;
    for (int i = 0; i < 288; i++) safter[i] = sbefore[i];
    memcpy(buf, b0, 1024);
    int sig = sigsetjmp(jb, 0);
    if (!sig) run_stub(forms[f].stub);
    else for (int i = 0; i < 288; i++) safter[i] = sbefore[i];
    safter[X(forms[f].scratch)] = (u64)sbefore;
    u64 h[8] = {f, sig == SIGILL ? 2 : !!sig, forms[f].stub, forms[f].next, forms[f].t, (u64)buf, taken ? forms[f].t : forms[f].next, 0};
    fwrite(h, 8, 8, stdout); fwrite(sbefore, 8, 288, stdout); fwrite(b0, 8, 128, stdout); fwrite(safter, 8, 288, stdout); fwrite(buf, 8, 128, stdout);
    if (sig == SIGILL) break;
  }
  return 0;
}
