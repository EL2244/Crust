/* Runs of squarings, for one element and for two side by side: the one place where the backends differ.
 * Every map and every exponent goes through these routines.  Counts are public. */
#include "library.h"
#include "words.h"

#define h2g(f) JOIN(h2g, CURVE, f)

/* ---- one element ---- */
#if defined(__x86_64__) && !defined(BACKEND_PORTABLE) && CURVE == 384
void h2g384_sqrn_x86(uint64_t r[W], const uint64_t a[W], uint64_t n);
void run_sqr(uint64_t r[W], const uint64_t a[W], uint64_t n) { h2g384_sqrn_x86(r, a, n); }

#elif defined(__x86_64__) && !defined(BACKEND_PORTABLE)
void h2g521_sqr2n_x86(uint64_t r[W], const uint64_t a[W], uint64_t n);
void run_sqr(uint64_t r[W], const uint64_t a[W], uint64_t n) {
  uint64_t t[W];
  if (n == 1) {
    lib_sqr(r, a);
  } else if (n & 1) {
    lib_sqr(t, a);
    h2g521_sqr2n_x86(r, t, n / 2);
  } else {
    h2g521_sqr2n_x86(r, a, n / 2);
  }
}

#elif defined(BACKEND_A64) && CURVE == 521
void h2g521_sqrn_a64(uint64_t r[W], const uint64_t a[W], uint64_t n);
void run_sqr(uint64_t r[W], const uint64_t a[W], uint64_t n) { h2g521_sqrn_a64(r, a, n); }

#else
void run_sqr(uint64_t r[W], const uint64_t a[W], uint64_t n) {
  uint64_t t[W];
  uint64_t twice = (n - 1) >> 1;
  if ((n & 1) != 0) {
    lib_sqr(r, a);
  } else {
    lib_sqr(t, a);
    lib_sqr(r, t);
  }
  for (size_t i = 0; i < 512 && i < twice; i++) {
    lib_sqr(t, r);
    lib_sqr(r, t);
  }
}
#endif

/* ---- two elements ---- */
#if !defined(BACKEND_IFMA)
/* One after the other in memory; the squarings take turns, so that the processor overlaps them. */
void pair_load(uint64_t r[PAIR], const uint64_t a[W], const uint64_t b[W]) {
  lib_tighten(r, a);
  lib_tighten(r + W, b);
}
void pair_store(uint64_t a[W], uint64_t b[W], const uint64_t x[PAIR]) {
  UNROLL for (size_t i = 0; i < W; i++) { a[i] = ld(x, i); }
  UNROLL for (size_t i = 0; i < W; i++) { b[i] = ld(x, i + W); }
}
void pair_mul(uint64_t r[PAIR], const uint64_t x[PAIR], const uint64_t y[PAIR]) {
  lib_mul(r, x, y);
  lib_mul(r + W, x + W, y + W);
}
#if defined(BACKEND_ADX)
void h2g(_sqrn2_x86)(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n);
void pair_run_sqr(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n) { h2g(_sqrn2_x86)(r, x, n); }

#elif defined(BACKEND_A64) && CURVE == 521
/* The loop for one element, twice: on Neoverse V2 faster than single squarings in turns. */
void pair_run_sqr(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n) {
  run_sqr(r, x, n);
  run_sqr(r + W, x + W, n);
}

#else
void pair_run_sqr(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n) {
  uint64_t t[PAIR];
  uint64_t twice = (n - 1) >> 1;
  if ((n & 1) != 0) {
    lib_sqr(r, x);
    lib_sqr(r + W, x + W);
  } else {
    lib_sqr(t, x);
    lib_sqr(t + W, x + W);
    lib_sqr(r, t);
    lib_sqr(r + W, t + W);
  }
  for (size_t i = 0; i < 512 && i < twice; i++) {
    lib_sqr(t, r);
    lib_sqr(t + W, r + W);
    lib_sqr(r, t);
    lib_sqr(r + W, t + W);
  }
}
#endif

#else
/* In the lanes of vector registers, by 52-bit multiply-adds.  Limb i begins at bit EDGE(i); that of element e is word
 * PLACE(i, e).  The kernels give limbs with a small excess over their width. */
void h2g(_mul2_ifma)(uint64_t r[PAIR], const uint64_t x[PAIR], const uint64_t y[PAIR]);
void h2g(_sqrn2_ifma)(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n);
void pair_mul(uint64_t r[PAIR], const uint64_t x[PAIR], const uint64_t y[PAIR]) { h2g(_mul2_ifma)(r, x, y); }
void pair_run_sqr(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n) { h2g(_sqrn2_ifma)(r, x, n); }

#if CURVE == 384
#define LIMBS 8
#define EDGE(i) (48 * (i))
#define PLACE(i, e) (4 * ((i) / 2) + 2 * (e) + (i) % 2)
#else
#define LIMBS 11
#define EDGE(i) ((521 * (i) + 10) / 11)
#define PLACE(i, e) (8 * (((i) + 8) % 11 % 3) + 2 * (((i) + 8) % 11 / 3) + (e))
#endif

INLINE void load_lane(uint64_t r[PAIR], const uint64_t a[W], size_t e) {
  uint64_t w[W + 1];
  lib_to_words(w, a);
  w[W] = 0;
  UNROLL for (size_t i = 0; i < LIMBS; i++) {
    u128 two = (u128)ld(w, EDGE(i) / 64 + 1) << 64 | ld(w, EDGE(i) / 64);
    r[PLACE(i, e)] = (uint64_t)(two >> EDGE(i) % 64) & (((uint64_t)1 << (EDGE(i + 1) - EDGE(i))) - 1);
  }
}
void pair_load(uint64_t r[PAIR], const uint64_t a[W], const uint64_t b[W]) {
#if CURVE == 521
  r[22] = r[23] = 0; /* padding */
#endif
  load_lane(r, a, 0);
  load_lane(r, b, 1);
}

#if CURVE == 384
/* The limbs add up to less than 2^385; the top bit folds by 2^384 = 2^128 + 2^96 - 2^32 + 1. */
INLINE void store_lane(uint64_t a[W], const uint64_t x[PAIR], size_t e) {
  uint64_t fold[W] = {0};
  u128 sum = 0;
  UNROLL for (size_t i = 0; i < LIMBS; i++) {
    sum += (u128)ld(x, PLACE(i, e)) << EDGE(i) % 64;
    if (i % 4) {
      a[EDGE(i + 1) / 64 - 1] = (uint64_t)sum;
      sum >>= 64;
    }
  }
  uint64_t top = hide(0 - (uint64_t)sum);
  fold[0] = top & 0xffffffff00000001;
  fold[1] = top & 0xffffffff;
  fold[2] = top & 1;
  lib_tighten(a, a);
  lib_add(a, a, fold);
}
#else
/* Each limb falls into at most two limbs of 58 bits, and each of those receives at most three pieces. */
INLINE void store_lane(uint64_t a[W], const uint64_t x[PAIR], size_t e) {
  uint64_t t[W + 1] = {0}; /* t[W] stays 0 */
  UNROLL for (size_t i = 0; i < LIMBS; i++) {
    uint64_t limb = ld(x, PLACE(i, e));
    t[EDGE(i) / 58] += limb << EDGE(i) % 58 & (((uint64_t)1 << 58) - 1);
    t[EDGE(i) / 58 + 1] += limb >> (58 - EDGE(i) % 58);
  }
  UNROLL for (size_t i = 0; i < W; i++) a[i] = t[i];
}
#endif
void pair_store(uint64_t a[W], uint64_t b[W], const uint64_t x[PAIR]) {
  __asm__ volatile("vzeroupper");
  hold(b);
  store_lane(a, x, 0);
  take(b);
  store_lane(b, x, 1);
}
#endif
