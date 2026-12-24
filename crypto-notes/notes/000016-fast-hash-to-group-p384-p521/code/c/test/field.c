/* The field layer at the ends of its ranges: the routines of field/ against arithmetic bit by bit, and what is built on
 * them against their products. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../powers.h"

static long checks, wrong;
static void same(const char *what, const uint64_t *a, const uint64_t *b) {
  uint64_t x[W], y[W];
  lib_to_words(x, a);
  lib_to_words(y, b);
  checks++;
  if (memcmp(x, y, sizeof x) && wrong++ < 10) printf("wrong: %s\n", what);
}
static void within(const char *what, const uint64_t *a, uint64_t m) {
  uint64_t x[W];
  int ok = 1;
  lib_to_words(x, a);
  for (int i = 0; i < W; i++) ok &= CURVE == 384 ? a[i] == x[i] : a[i] <= m * (((uint64_t)1 << (i < 8 ? 58 : 57)) + 65536);
  checks++;
  if (!ok && wrong++ < 10) printf("too large: %s\n", what);
}

static uint64_t word(void) {
  static uint64_t s = 1;
  s ^= s << 13, s ^= s >> 7, s ^= s << 17;
  return s;
}
/* An element of magnitude m whose limbs are often at an end of their range. */
static void sample(fe r, uint64_t m) {
  for (int i = 0; i < W; i++) {
    uint64_t top = CURVE == 384 ? ~(uint64_t)0 : m * (((uint64_t)1 << (i < 8 ? 58 : 57)) + 65536), kind = word() % 4;
    r->v[i] = kind == 0 ? top - word() % 2 : kind == 1 ? word() % 2 : CURVE == 384 ? word() : word() % top;
  }
  if (CURVE == 384) lib_tighten(r->v, r->v);
  GIVE(r, (int)m);
}

/* Whether f(r, a, n) keeps the registers that a callee has to keep. */
typedef void routine(void);
static void keeps(const char *what, routine *f, uint64_t *r, const uint64_t *a, uint64_t n) {
  uint64_t bad;
#if defined(__x86_64__)
#define SAVED "rbx,rbp,r12,r13,r14,r15"
  __asm__ volatile("movq %%rsp, %%rcx; subq $128, %%rsp; andq $-16, %%rsp; pushq %%rcx; pushq %%rbp\n\t"
                   ".set v, 0x1122334455667701; .irp r," SAVED "; movabsq $v, %%\\r; .set v, v + 1; .endr\n\t"
                   "call *%%rax; xorl %%eax, %%eax\n\t"
                   ".set v, 0x1122334455667701; .irp r," SAVED "; movabsq $v, %%rcx; xorq %%\\r, %%rcx; orq %%rcx, %%rax; .set v, v + 1; .endr\n\t"
                   "popq %%rbp; popq %%rsp"
                   : "=a"(bad), "+D"(r), "+S"(a), "+d"(n) : "0"(f) : "rbx", "rcx", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
                     "memory", "cc", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11",
                     "xmm12", "xmm13", "xmm14", "xmm15");
#else
#define SAVED "19,20,21,22,23,24,25,26,27,28"
  register uint64_t x0 __asm__("x0") = (uint64_t)r, x1 __asm__("x1") = (uint64_t)a, x2 __asm__("x2") = n, x3 __asm__("x3") = (uint64_t)f;
  __asm__ volatile(".irp n," SAVED "\nmov x\\n, -\\n\n.endr\nblr x3\nmov x0, 0\n"
                   ".irp n," SAVED "\nadd x1, x\\n, \\n\norr x0, x0, x1\n.endr"
                   : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3) : : "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
                     "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x30", "memory", "cc", "v0", "v1",
                     "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19",
                     "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
  bad = x0;
#endif
  checks++;
  if (bad) printf("wrong: registers after %s\n", what), exit(1); /* its callers may not return */
}

/* Numbers below p in W + 1 words, by doubling and adding. */
typedef uint64_t slow[W + 1];
#if CURVE == 384
#define RADIX 64
static const slow P = {0xffffffff, 0xffffffff00000000, -2, -1, -1, -1};
#else
#define RADIX 58
static const slow P = {-1, -1, -1, -1, -1, -1, -1, -1, 511};
#endif
static void slow_add(slow r, const slow a, const slow b) {
  slow d;
  u128 c = 0, borrow = 0;
  for (int i = 0; i <= W; i++) {
    r[i] = (uint64_t)(c += (u128)a[i] + b[i]), c >>= 64;
    d[i] = (uint64_t)(borrow = (u128)r[i] - P[i] - borrow), borrow = borrow >> 64 & 1;
  }
  if (!borrow) memcpy(r, d, sizeof d);
}
static void slow_read(slow r, const uint64_t *a, int radix) {
  memset(r, 0, sizeof(slow));
  for (int i = W - 1; i >= 0; i--) {
    for (int j = 0; j < radix; j++) slow_add(r, r, r);
    slow_add(r, r, (slow){a[i]});
  }
}
static void slow_mul(slow r, const slow a, const slow b) {
  memset(r, 0, sizeof(slow));
  for (int i = 64 * W - 1; i >= 0; i--) {
    slow_add(r, r, r);
    if (b[i / 64] >> i % 64 & 1) slow_add(r, r, a);
  }
}
/* Whether r has magnitude m and the value v. */
static void gives(const char *what, const uint64_t *r, uint64_t m, const slow v) {
  slow x;
  slow_read(x, r, RADIX);
  checks++;
  if ((memcmp(x, v, sizeof x) || r[W] != 1 || (CURVE == 384 && memcmp(r, v, 8 * W))) && wrong++ < 10) printf("wrong: %s\n", what);
  within(what, r, m);
}
/* A loose element: at the ends of the limbs, or next to a multiple of p. */
static void loose(uint64_t *r) {
  fe a;
  uint64_t kind = word() % 3, k = word() % 9;
  sample(a, 8);
  for (int i = 0; i < W; i++) {
#if CURVE == 384
    r[i] = kind == 0 ? a->v[i] : kind == 1 ? P[i] : k < 6 && word() % 2 ? P[word() % 3] : -(word() % 2);
#else
    r[i] = kind == 0 ? a->v[i] : k * (((uint64_t)1 << (i < 8 ? 58 : 57)) - 1);
#endif
  }
  if (word() % 8 == 0) memset(r, 0, 8 * W), r[word() % W] = (uint64_t)1 << word() % 57; /* or a single bit */
  else if (kind == 1) r[word() % 4 ? 0 : word() % W] += word() % 3 - (CURVE == 384 || k);
}

static void routines(void) {
  uint64_t a[W], b[W], r[W + 1] = {[W] = 1};
  uint8_t in[L], out[L + 1] = {[L] = 1};
  slow x, y, z;
  fe s, t;
  loose(a);
  loose(b);
  slow_read(x, a, RADIX);
  if (word() % 4 == 0 && !lib_is_zero(a)) { /* b = c / a and a root of +-c, for results c next to 0 or p */
    slow_read(y, b, RADIX);
    lib_invert_is_square(z, x), z[W] = 0;
    lib_tighten(s->v, b);
    GIVE(s, 1);
    slow_mul(r, y, z), r[W] = 1;
    lib_from_words(b, r);
    pow_p1d4(t, s);
    keeps("sqr", (routine *)lib_sqr, r, t->v, 0);
    slow_read(y, t->v, RADIX);
    slow_mul(z, y, y);
    gives("sqr of a root", r, 1, z);
  }
  slow_read(y, b, RADIX);
  keeps("mul", (routine *)lib_mul, r, a, (uint64_t)b);
  slow_mul(z, x, y);
  gives("mul", r, 1, z);
  keeps("sqr", (routine *)lib_sqr, r, a, 0);
  slow_mul(z, x, x);
  gives("sqr", r, 1, z);
  memcpy(r, a, 8 * W); /* apart or in place */
  keeps("tighten", (routine *)lib_tighten, r, word() % 2 ? r : a, 0);
  gives("tighten", r, 1, x);
  memcpy(r, a, 8 * W);
  keeps("to_words", (routine *)lib_to_words, r, word() % 2 ? r : a, 0);
  checks += 2;
  if ((memcmp(r, x, 8 * W) || r[W] != 1) && wrong++ < 10) printf("wrong: to_words\n");
  if (lib_is_zero(a) != -(uint64_t)!memcmp(x, (slow){0}, sizeof x) && wrong++ < 10) printf("wrong: is_zero\n");
  r[W - 1] |= CURVE == 521 ? word() << 9 : 0; /* bits that from_words drops */
  memcpy(z, r, 8 * W), z[W] = 2;
  keeps("from_words", (routine *)lib_from_words, r, word() % 2 ? r : z, 0);
  gives("from_words", r, 1, x);

  uint64_t i = 1 + word() % 61, place = word() % 3; /* the result apart, on the first operand, on the second */
  sample(s, i);
  sample(t, 63 - i);
  if (word() % 2) lib_tighten(s->v, a), lib_tighten(t->v, b);
  slow_read(x, s->v, RADIX);
  slow_read(y, t->v, RADIX);
  memcpy(r, place == 1 ? s->v : t->v, 8 * W);
  keeps("add", (routine *)lib_add, r, place == 1 ? r : s->v, (uint64_t)(place == 2 ? r : t->v));
  slow_add(z, x, y);
  gives("add", r, 63, z);
  sample(t, 1);
  if (word() % 4 == 0) lib_tighten(t->v, a);
  slow_read(y, t->v, RADIX);
  memcpy(r, place == 1 ? s->v : t->v, 8 * W);
  keeps("sub", (routine *)lib_sub, r, place == 1 ? r : s->v, (uint64_t)(place == 2 ? r : t->v));
  within("sub", r, i + 2);
  slow_read(z, r, RADIX);
  slow_add(z, z, y);
  checks++;
  if ((memcmp(z, x, sizeof z) || r[W] != 1) && wrong++ < 10) printf("wrong: sub\n");

  uint64_t keep = -(word() % 2), bad = 0;
  for (int j = 0; j < L; j++) in[j] = (uint8_t)word();
  keeps("words_from_bytes", (routine *)lib_words_from_bytes, r, (const uint64_t *)(void *)in, 0);
  for (int j = 0; j < 8 * W; j++) bad |= (uint8_t)(r[j / 8] >> j % 8 * 8) != (j < L ? in[L - 1 - j] : 0);
  for (int j = 0; j < L; j++) { /* other bytes, so that nothing is left from the call before */
    in[L - 1 - j] = (uint8_t)word();
    r[j / 8] = (r[j / 8] & ~((uint64_t)255 << j % 8 * 8)) | (uint64_t)in[L - 1 - j] << j % 8 * 8;
  }
  keeps("words_to_bytes", (routine *)lib_words_to_bytes, (uint64_t *)(void *)out, r, keep);
  for (int j = 0; j < L; j++) bad |= out[j] != (in[j] & keep);
  checks++;
  if ((bad || r[W] != 1 || out[L] != 1) && wrong++ < 10) printf("wrong: bytes\n");
}

int main(void) {
  for (int turn = 0; turn < 6000; turn++) routines();
#if CURVE == 384
  { /* A carry takes the top word of a b[0] from 2^63 - 1 to 2^63, which sets the overflow flag. */
    slow a = {-1, -1, -1, -1, -1, -2}, b = {((uint64_t)1 << 63) + 1}, x, r = {[W] = 1}, z;
    slow_read(x, a, RADIX);
    slow_mul(z, x, b);
    lib_mul(r, a, b);
    gives("mul after an overflow", r, 1, z);
  }
#endif
  for (int turn = 0; turn < 20000; turn++) {
    fe a, b, r, s, t, u, k = FE(0);
    fe2 x, y, z;
    sample(a, 8);
    sample(b, 8);
    k->v[0] = turn % 3 ? word() % 4097 : 4096;
    fe_mul_small(r, a, k->v[0]);
    fe_mul(s, a, k);
    same("mul_small", r->v, s->v);
    within("mul_small", r->v, 1);
#if CURVE == 384
    /* A multiple just below a multiple of 2^384, so that its six low words are p or more. */
    k->v[0] = 2 + word() % 4095;
    uint64_t rest = word() % (k->v[0] - 1);
    for (int i = W - 1; i >= 0; i--) {
      u128 part = (u128)rest << 64 | ~(uint64_t)0;
      t->v[i] = (uint64_t)(part / k->v[0]), rest = (uint64_t)(part % k->v[0]);
    }
    GIVE(t, 1);
    fe_mul_small(r, t, k->v[0]);
    fe_mul(s, t, k);
    same("mul_small above p", r->v, s->v);
    within("mul_small above p", r->v, 1);
#endif

    fe_add(t, a, b); /* magnitude 16, then 32 */
    fe_add(u, t, t);
    fe_carry(r, u);
    fe_mul_small(s, a, 2);
    fe_mul_small(t, b, 2);
    fe_add(s, s, t);
    same("carry", r->v, s->v);
    sample(u, 63);
    fe_carry(r, u);
    within("carry", r->v, 1);

    uint64_t n = 1 + turn % 9;
    fe_carry(t, a);
    fe_sqrn(r, t, n);
    within("sqrn", r->v, 3);
    for (uint64_t i = 0; i < n; i++) fe_sqr(s, t), fe_carry(t, s);
    same("sqrn", r->v, t->v);

    uint64_t ends[2][W + 1] = {{[W] = 1}, {[W] = 1}};
    memset(x, 0xff, sizeof x); /* padding has to be set */
    fe2_load(x, a, b);
#if defined(BACKEND_IFMA) && CURVE == 521
    if ((x->v[22] | x->v[23]) && wrong++ < 10) printf("wrong: padding\n");
#endif
    pair_store(ends[0], ends[1], x->v);
    if ((ends[0][W] != 1 || ends[1][W] != 1) && wrong++ < 10) printf("wrong: a write past the end\n");
    fe2_store(r, s, x);
    same("load", r->v, a->v);
    same("load", s->v, b->v);
    keeps("run_sqr", (routine *)run_sqr, u->v, t->v, n);
    keeps("pair_run_sqr", (routine *)pair_run_sqr, y->v, x->v, n);
    fe2_sqrn(y, x, n);
    fe2_store(r, s, y);
    same("pair, squares", r->v, t->v);
    fe_carry(u, b);
    fe_sqrn(t, u, n);
    same("pair, squares", s->v, t->v);
    within("pair, squares", r->v, 3);
    within("pair, squares", s->v, 3);
    fe2_mul(z, y, x);
    fe_mul(t, r, a);
    fe_mul(u, s, b);
    fe2_store(r, s, z);
    same("pair, product", r->v, t->v);
    same("pair, product", s->v, u->v);
    within("pair, product", r->v, 3);
#if defined(BACKEND_IFMA) && CURVE == 384
    /* Full limbs: 2^384 - 1. */
    for (int i = 0; i < 16; i++) x->v[i] = ((uint64_t)1 << 48) - 1;
    fe2_store(r, s, x);
    memset(t->v, 0xff, 8 * W);
    lib_tighten(t->v, t->v);
    same("store above p", r->v, t->v);
    within("store above p", r->v, 1);
#endif
#ifdef BACKEND_IFMA
    /* The largest excess that the kernels allow on every limb: x + e (1 + 2^EDGE(1) + …). */
    uint64_t e = CURVE == 384 ? (uint64_t)1 << 42 : 1 << 14;
    fe2_load(x, a, b);
    fe2_load(y, ZERO, ZERO);
    for (int i = 0; i < (CURVE == 384 ? 16 : 22); i++) x->v[i] += e, y->v[i] += e;
    fe2_store(r, s, x);
    fe2_store(t, u, y);
    within("store", r->v, 3);
    fe_carry(a, a);
    fe_add(t, t, a);
    same("store", r->v, t->v);
    fe_carry(b, b);
    fe_add(u, u, b);
    same("store", s->v, u->v);
#else
    sample(r, 1);
    sample(s, 1);
    memcpy(x->v, r->v, 8 * W);
    memcpy(x->v + W, s->v, 8 * W);
#endif
    /* The kernels on limbs at their bounds: x holds r and s. */
    fe2_sqrn(y, x, 1);
    fe2_mul(z, x, x);
    fe_sqr(t, r);
    fe_sqr(u, s);
    fe2_store(r, s, y);
    same("squares at the bounds", r->v, t->v);
    same("squares at the bounds", s->v, u->v);
    fe2_store(r, s, z);
    same("product at the bounds", r->v, t->v);
    same("product at the bounds", s->v, u->v);
  }
  printf("%ld cases, %ld wrong\n", checks, wrong);
  return wrong != 0;
}
