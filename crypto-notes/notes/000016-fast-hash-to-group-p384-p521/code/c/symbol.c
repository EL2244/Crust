/* The Legendre symbol from half-delta divsteps, after note 000002, chapter 7. lean/Spec/Symbol.lean
 * is its model on words.
 *
 * A step maps (c, f, g), f odd, to (-c, g, (g - f)/2) if g is odd and c >= 0, and otherwise to
 * (c + 1, f, (g + (g mod 2) f)/2). From (0, p, x) it reaches f = +-1 within 883 steps on P-384 and
 * 1199 on P-521. Each step changes the symbol (g/|f|) by a sign: minus to the power of
 *
 *   f_1 + f_2 + [bit 1 of f rises from 0 to 1] + [the sign bit of f rises from 0 to 1],
 *
 * where the term f_1 + f_2, which is even at both ends of the run, is taken before the step. A pass
 * is two groups of 30 steps on single words and one update of the long numbers. */
#include "symbol.h"
#include "words.h"

INLINE uint64_t sar(uint64_t x, int k) { return (uint64_t)((int64_t)x >> k); }
INLINE u128 smul(uint64_t x, uint64_t y) { return (u128)((__int128)(int64_t)x * (int64_t)y); }

/* The registers of the steps. a is (f - 1)/2, so bits 1 and 2 of f are its bits 0 and 1. t sums a,
 * and s sums a | a' = a ^ (a' & ~a), both by exclusive or. */
typedef struct { uint64_t a, g, c, s, t; } regs;

#if defined(__x86_64__) && !defined(SYMBOL_PORTABLE)
INLINE void step(regs *w) {
  uint64_t z, p, i, o;
  __asm__("mov    %[c], %[z]\n\t"
          "lea    1(%[c]), %[i]\n\t"
          "xor    %[a], %[t]\n\t"
          "sar    $63, %[z]\n\t"     /* z = -1 if c < 0, else 0 */
          "mov    %[a], %[p]\n\t"
          "xor    %[z], %[p]\n\t"    /* p = a, or -a - 1 if c < 0 */
          "neg    %[c]\n\t"
          "sar    %[g]\n\t"          /* carry: g was odd */
          "mov    %[a], %[o]\n\t"
          "cmovnc %[zero], %[p]\n\t"
          "sbb    $0, %[z]\n\t"      /* carry: g was odd and c >= 0 */
          "cmovnc %[i], %[c]\n\t"
          "cmovc  %[g], %[a]\n\t"
          "sub    %[p], %[g]\n\t"
          "or     %[a], %[o]\n\t"
          "xor    %[o], %[s]"
          : [a] "+&r"(w->a), [g] "+&r"(w->g), [c] "+&r"(w->c), [s] "+&r"(w->s), [t] "+&r"(w->t),
            [z] "=&r"(z), [p] "=&r"(p), [i] "=&r"(i), [o] "=&r"(o)
          : [zero] "r"((uint64_t)0)
          : "cc");
}
#elif defined(__aarch64__) && !defined(SYMBOL_PORTABLE)
INLINE void step(regs *w) {
  uint64_t n, h, p, i;
  __asm__("tst    %[g], 1\n\t"                  /* ne: g is odd */
          "eor    %[p], %[a], %[c], asr 63\n\t" /* p = a, or -a - 1 if c < 0 */
          "csel   %[p], %[p], xzr, ne\n\t"
          "asr    %[h], %[g], 1\n\t"
          "add    %[i], %[c], 1\n\t"
          "ccmp   %[c], 0, 8, ne\n\t"           /* ge: g is odd and c >= 0 */
          "csel   %[n], %[h], %[a], ge\n\t"
          "eor    %[t], %[t], %[a]\n\t"
          "sub    %[g], %[h], %[p]\n\t"
          "csneg  %[c], %[i], %[c], lt\n\t"
          "orr    %[i], %[a], %[n]\n\t"
          "eor    %[s], %[s], %[i]"
          : [g] "+&r"(w->g), [c] "+&r"(w->c), [s] "+&r"(w->s), [t] "+&r"(w->t),
            [n] "=&r"(n), [h] "=&r"(h), [p] "=&r"(p), [i] "=&r"(i)
          : [a] "r"(w->a)
          : "cc");
  w->a = n;
}
#else
INLINE void step(regs *w) {
  uint64_t z = hide(sar(w->c, 63)), odd = hide(-(w->g & 1)), keep = z | hide((w->g & 1) - 1);
  uint64_t h = sar(w->g, 1), a = h ^ ((w->a ^ h) & keep);
  w->g = h - ((w->a ^ z) & odd);
  w->c = -(w->c ^ keep);
  w->t ^= w->a;
  w->s ^= w->a | a;
  w->a = a;
}
#endif

#ifdef SYMBOL_LANES
/* With AVX-512VL, two runs step in the halves of vectors. */
typedef uint64_t lanes __attribute__((vector_size(16)));
#define BOTH(x) {w[0].x, w[1].x}
INLINE void steps2(regs w[2]) {
  lanes a = BOTH(a), g = BOTH(g), c = BOTH(c), s = BOTH(s), t = BOTH(t), z, o, b;
  _Pragma("GCC unroll 30") for (int i = 0; i < 30; i++, a = b)
    __asm__("vpandq     %[one], %[g], %[o]\n\t"
            "vpsraq     $63, %[c], %[z]\n\t"          /* z = -1 if c < 0, else 0 */
            "vpsubq     %[o], %[zero], %[o]\n\t"      /* o = -1 if g is odd */
            "vpsraq     $1, %[g], %[g]\n\t"
            "vpandn     %[o], %[z], %[b]\n\t"         /* b = -1 if f and g change places */
            "vpternlogq $0x60, %[a], %[z], %[o]\n\t"  /* o &= a ^ z */
            "vpxorq     %[b], %[c], %[c]\n\t"
            "vpternlogq $0xca, %[a], %[g], %[b]\n\t"  /* b = b ? g : a */
            "vpsubq     %[o], %[g], %[g]\n\t"
            "vpsubq     %[ones], %[c], %[c]\n\t"
            "vpxorq     %[a], %[t], %[t]\n\t"
            "vpternlogq $0x1e, %[a], %[b], %[s]"      /* s ^= a | b */
            : [g] "+&x"(g), [c] "+&x"(c), [s] "+&x"(s), [t] "+&x"(t), [z] "=&x"(z), [o] "=&x"(o), [b] "=&x"(b)
            : [a] "x"(a), [zero] "x"((lanes){0, 0}), [one] "x"((lanes){1, 1}), [ones] "x"(~(lanes){0, 0}));
  for (int j = 0; j < 2; j++) w[j] = (regs){a[j], g[j], c[j], s[j], t[j]};
}
#endif

/* 2^k f' = u f + v g and 2^k g' = q f + r g after k steps, in signed words. */
typedef struct { uint64_t u, v, q, r; } matrix;

#define LOW31 (((uint64_t)1 << 31) - 1)
#define LOW60 (((uint64_t)1 << 60) - 1)

/* A group reads 31 bits of f and g, which decide 30 steps and the bits that s and t sum. The marker
 * 2^62 beside g comes out as 2^32 (v, r), and on the way the sign of a is the sign of v. The column
 * (u, q) follows by a division modulo 2^32. */
typedef struct { uint64_t inv, ratio; } divisor; /* 1/f and g/f for the 31 bits, modulo 2^32 */

INLINE divisor begin(regs *w, uint64_t f, uint64_t g) {
  f &= LOW31, g &= LOW31;
  w->a = f >> 1;
  w->g = g + ((uint64_t)1 << 62);
  uint64_t inv = 3 * f ^ 2; /* 1/f modulo 2^5, then 2^10, 2^20 and 2^40 */
  for (int i = 0; i < 3; i++) inv *= 2 - f * inv;
  return (divisor){inv, g * inv};
}

INLINE matrix end(const regs *w, divisor d) {
  matrix m;
  m.v = sar(w->a + ((uint64_t)1 << 30), 31);
  m.r = sar(w->g + ((uint64_t)1 << 31), 32);
  m.u = sar(((2 * w->a + 1) * (d.inv << 30) - m.v * d.ratio) << 32, 32);
  m.q = sar((w->g * (d.inv << 30) - m.r * d.ratio) << 32, 32);
  return m;
}

/* The sign bit of turn corrects the count of rises when it passes from one vector to another that
 * the same steps act on (Hamburg): a and b are the signs of the one before and after, c is the sign
 * of the other after. */
INLINE uint64_t turn(uint64_t a, uint64_t b, uint64_t c) { return (b ^ c) & (b ^ a); }

/* fold is x ^ *p. On x86-64 the load is part of the instruction, not a plain mov (note 000002,
 * chapter 13). */
INLINE uint64_t fold(uint64_t x, const uint64_t *p) {
#ifdef __x86_64__
  __asm__("xor %1, %0" : "+r"(x) : "m"(*p) : "cc");
  return x;
#else
  return x ^ *p;
#endif
}

/* Long numbers are in radix 2^60: all limbs but the last lie in [0, 2^60), the last is signed. Limbs
 * are often small, so they are stored with every other bit flipped and pass for no address. */
#define VEIL 0x5555555555555555
#define GET(limb) fold(VEIL, &(limb))
#define PUT(limb, x) ((limb) = (x) ^ VEIL)
enum { LIMBS = 9 };

typedef struct {
  int64_t words, bits, limbs, passes;
  uint64_t inv;          /* -1/p modulo 2^60 */
  uint64_t p[LIMBS];     /* in limbs */
} field;

static const field P384 = {6, 384, 7, 15, 0x100000001,
    {0xffffffff, 0xffffff000000000, 0xffffffffffffeff, LOW60, LOW60, LOW60, 0xffffff}};
static const field P521 = {9, 521, 9, 20, 1,
    {LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, LOW60, 0x1ffffffffff}};

/* update sets a = (u a + v b + j p)/2^60 and b = (q a + r b + k p)/2^60 on n limbs, with the j and k
 * in [0, 2^60) that make the divisions exact, or without them if F is null. */
INLINE void update(uint64_t *a, uint64_t *b, matrix m, int64_t n, const field *F) {
  hold(n);
  uint64_t a0 = GET(a[0]), b0 = GET(b[0]), j = 0, k = 0;
  u128 x = smul(m.u, a0) + smul(m.v, b0), y = smul(m.q, a0) + smul(m.r, b0);
  if (F) {
    j = (uint64_t)x * F->inv & LOW60, k = (uint64_t)y * F->inv & LOW60;
    x += (u128)j * F->p[0], y += (u128)k * F->p[0];
  }
  UNROLL for (int i = 1; i < LIMBS; i++) {
    take(n);
    if (i == n) break;
    uint64_t ai = GET(a[i]), bi = GET(b[i]);
    x = (u128)((__int128)x >> 60) + smul(m.u, ai) + smul(m.v, bi);
    y = (u128)((__int128)y >> 60) + smul(m.q, ai) + smul(m.r, bi);
    if (F) x += (u128)j * F->p[i], y += (u128)k * F->p[i];
    PUT(a[i - 1], (uint64_t)x & LOW60), PUT(b[i - 1], (uint64_t)y & LOW60);
  }
  take(n);
  PUT(a[n - 1], (uint64_t)(x >> 60)), PUT(b[n - 1], (uint64_t)(y >> 60));
}

/* One run: the registers, the corrections (in the sign bit of turns) and the long numbers. In an
 * inversion 64 f = d x and 64 g = e x modulo p. */
typedef struct {
  regs w;
  uint64_t turns, f[LIMBS], g[LIMBS], d[LIMBS], e[LIMBS];
} run;

INLINE void start(run *z, const uint64_t *x, const field *F) {
  z->w = (regs){0, 0, 0, 0, 0}, z->turns = 0;
  UNROLL for (int i = 0; i < F->limbs; i++) {
    int j = 60 * i / 64, k = 60 * i % 64;
    uint64_t high = j + 1 < F->words ? fold(0, &x[j + 1]) << 1 << (63 - k) : 0;
    PUT(z->f[i], F->p[i]), PUT(z->g[i], (fold(0, &x[j]) >> k | high) & LOW60);
  }
}

#ifndef TRACE /* for the comparison with the model */
#define TRACE(z, pass, n)
#endif

/* passes advances k = 1 or 2 independent runs side by side. Counts wait in vector registers (words.h). */
INLINE void passes(run *z, int k, int invert, const field *F) {
  int64_t n = F->limbs;
  for (int64_t pass = 1; pass <= F->passes; pass++) {
    hold(n);
    hold(pass);
    uint64_t f[2], g[2];
    divisor d[2];
    matrix a[2];
    regs w[2];
#define EACH UNROLL for (int j = 0; j < k; j++)
#ifdef SYMBOL_LANES
#define STEPS \
  if (k == 2) steps2(w); \
  else _Pragma("GCC unroll 30") for (int i = 0; i < 30; i++) step(w)
#else
#define STEPS /* 30 steps of each run, from 30 copies of the step: 60 overflow the decoded-instruction cache */ \
  _Pragma("GCC unroll 1") for (int64_t h = 0; h < k; h++) { \
    hold(h); \
    _Pragma("GCC unroll 30") for (int i = 0; i < 30 / k; i++) EACH step(&w[j]); \
    take(h); \
  }
#endif
    EACH {
      f[j] = GET(z[j].f[0]) + (GET(z[j].f[1]) << 60);
      g[j] = GET(z[j].g[0]) + (GET(z[j].g[1]) << 60);
      w[j] = z[j].w;
      d[j] = begin(&w[j], f[j], g[j]);
    }
    STEPS;
    EACH {
      a[j] = end(&w[j], d[j]);
      d[j] = begin(&w[j], (a[j].u * f[j] + a[j].v * g[j]) >> 30, (a[j].q * f[j] + a[j].r * g[j]) >> 30);
    }
    STEPS;
    EACH {
      matrix b = end(&w[j], d[j]);
      matrix c = {b.u * a[j].u + b.v * a[j].q, b.u * a[j].v + b.v * a[j].r,
                  b.q * a[j].u + b.r * a[j].q, b.q * a[j].v + b.r * a[j].r};
      take(n);
      uint64_t before = GET(z[j].f[n - 1]);
      update(z[j].f, z[j].g, c, n, 0);
      if (invert) update(z[j].d, z[j].e, c, F->limbs, F);
      take(n);
      uint64_t after = GET(z[j].f[n - 1]);
      z[j].turns ^= turn(a[j].v, c.v, b.v) ^ turn(before, after, c.v);
      z[j].w = w[j];
    }
    /* After m steps |f|, |g| < 2^b if 129 bits + 19 <= 56 m + 73 b. A limb goes once b = 60 (n - 1)
     * will do. */
    take(n);
    take(pass);
    if (n > 2 && 129 * F->bits + 19 <= 56 * 60 * pass + 73 * 60 * (n - 1)) {
      n--;
      EACH PUT(z[j].f[n - 1], GET(z[j].f[n - 1]) + (GET(z[j].f[n]) << 60));
      EACH PUT(z[j].g[n - 1], GET(z[j].g[n - 1]) + (GET(z[j].g[n]) << 60));
    }
    TRACE(z, pass, n);
  }
}

/* The mask for an even sum. */
INLINE uint64_t symbol(const run *z) {
  uint64_t sum = z->w.s ^ z->w.t >> 1 ^ (z->w.s ^ z->w.t ^ z->turns) >> 63;
  return hide((sum & 1) - 1);
}

INLINE uint64_t is_square(const uint64_t *x, const field *F) {
  run z;
  start(&z, x, F);
  passes(&z, 1, 0, F);
  return symbol(&z);
}

INLINE void is_square2(uint64_t out[2], const uint64_t *x, const uint64_t *y, const field *F) {
  run z[2];
  hold(out);
  start(&z[0], x, F);
  start(&z[1], y, F);
  passes(z, 2, 0, F);
  take(out);
  out[0] = symbol(&z[0]), out[1] = symbol(&z[1]);
}

INLINE uint64_t invert_is_square(uint64_t *inv, const uint64_t *x, const field *F) {
  run z;
  hold(inv);
  start(&z, x, F);
  for (int i = 0; i < LIMBS; i++) PUT(z.d[i], 0), PUT(z.e[i], i ? 0 : 64);
  passes(&z, 1, 1, F);
  /* f = +-1 and |d| < 32 p, so (f d + 32 p)/64 modulo p comes out in [0, 2p). */
  matrix last = {(1 - (GET(z.f[0]) & 2)) << 54, (uint64_t)1 << 59, 0, 0};
  for (int i = 0; i < LIMBS; i++) PUT(z.e[i], F->p[i]);
  update(z.d, z.e, last, F->limbs, F);
  /* e = d - p, kept unless it is negative */
  uint64_t borrow = 0;
  UNROLL for (int i = 0; i < F->limbs; i++) {
    uint64_t t = GET(z.d[i]) - F->p[i] + borrow;
    PUT(z.e[i], t & LOW60), borrow = sar(t, 63);
  }
  borrow = hide(borrow);
  UNROLL for (int i = 0; i < F->limbs; i++) z.d[i] = fold(fold(fold(0, &z.d[i]), &z.e[i]) & borrow, &z.e[i]);
  take(inv);
  UNROLL for (int i = 0; i < F->words; i++) {
    int j = 64 * i / 60, k = 64 * i % 60;
    uint64_t high = j + 1 < F->limbs ? GET(z.d[j + 1]) << (60 - k) : 0;
    inv[i] = GET(z.d[j]) >> k | high;
  }
  return symbol(&z);
}

uint64_t p384_is_square(const uint64_t *x) { return is_square(x, &P384); }
uint64_t p521_is_square(const uint64_t *x) { return is_square(x, &P521); }
void p384_is_square2(uint64_t out[2], const uint64_t *x, const uint64_t *y) { is_square2(out, x, y, &P384); }
void p521_is_square2(uint64_t out[2], const uint64_t *x, const uint64_t *y) { is_square2(out, x, y, &P521); }
uint64_t p384_invert_is_square(uint64_t *inv, const uint64_t *x) { return invert_is_square(inv, x, &P384); }
uint64_t p521_invert_is_square(uint64_t *inv, const uint64_t *x) { return invert_is_square(inv, x, &P521); }
