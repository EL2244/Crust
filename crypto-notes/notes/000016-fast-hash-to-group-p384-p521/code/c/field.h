/* The field operations that the maps are written in.  All arithmetic of the maps goes through this file.
 *
 * An element is W words in the format of field/routines.h.  On P-384 every value is canonical.  On P-521 a value
 * has a magnitude m: limb i is at most m (2^58 + 2^16), limb 8 at most m (2^57 + 2^16).  NEED states what an operation
 * takes and GIVE what it gives; as the maps are straight-line, one run built with -DFE_CHECK checks these for all inputs.
 * A mask is 0 or all ones.  r may be an argument, except where APART says otherwise. */
#ifndef FIELD_H
#define FIELD_H
#include "library.h"
#include "words.h"

typedef uint64_t mask;
#ifdef FE_CHECK
#include <assert.h>
#ifndef __clang__ /* gcc 13 takes an element for its first member */
#pragma GCC diagnostic ignored "-Wstringop-overread"
#pragma GCC diagnostic ignored "-Wstringop-overflow"
#endif
typedef struct { uint64_t v[W]; int m, constant; } fe[1];
#define FE(...) {{{__VA_ARGS__}, 1, 1}}
extern long fe_count[128]; /* by the letters of test/count.c */
#define COUNT(c, n) (fe_count[c] += (n))
#define STEP static __attribute__((unused))
#define NEED(a, k) assert((a)->m >= 1 && (a)->m <= (k))
#define GIVE(r, k) ((r)->m = (k), (r)->constant = 0)
#define CHOSEN(r, u, v) ((r)->m = (u)->m > (v)->m ? (u)->m : (v)->m, (r)->constant = (u)->constant && (v)->constant)
#define NONZERO(a) assert(!lib_is_zero((a)->v))
#define APART(r, a) assert((const void *)(r) != (const void *)(a))
#else
typedef struct { uint64_t v[W]; } fe[1];
#define FE(...) {{{__VA_ARGS__}}}
#define NEED(a, k)
#define GIVE(r, k)
#define COUNT(c, n)
#define STEP INLINE /* a part of a map; inlined, so that no address passes through memory */
#define CHOSEN(r, u, v)
#define NONZERO(a)
#define APART(r, a)
#endif
typedef struct { uint64_t v[PAIR]; } __attribute__((aligned(64))) fe2[1]; /* two elements side by side */
#include "constants.h"

INLINE mask mask_not(mask a) { return hide(~a); }
INLINE mask mask_and(mask a, mask b) { return hide(a & b); }
INLINE mask mask_or(mask a, mask b) { return hide(a | b); }
INLINE mask mask_xor(mask a, mask b) { return hide(a ^ b); }
INLINE mask mask_select(mask u, mask v, mask c) { return hide(choose(c, v, u)); } /* v if c, else u */

INLINE void fe_mul(fe r, const fe a, const fe b) {
  NEED(a, 8); NEED(b, 8); APART(r, a); APART(r, b);
  COUNT(a->constant || b->constant ? 'C' : 'M', 1);
  lib_mul(here(r->v), here(a->v), here(b->v));
  GIVE(r, 1);
}
INLINE void fe_sqr(fe r, const fe a) {
  NEED(a, 8); APART(r, a);
  COUNT('S', 1);
  lib_sqr(here(r->v), here(a->v));
  GIVE(r, 1);
}
INLINE void fe_sqrn(fe r, const fe a, uint64_t n) { /* a^(2^n) */
  NEED(a, 1); APART(r, a);
  COUNT('s', n);
  run_sqr(here(r->v), here(a->v), n);
  GIVE(r, 3);
}
INLINE void fe_chain_mul(fe r, const fe a, const fe b) { /* a product inside a power, counted apart */
  COUNT('m', 1); COUNT('M', -1);
  fe_mul(r, a, b);
}
INLINE void fe_add(fe r, const fe a, const fe b) {
  NEED(a, 31); NEED(b, 31);
  COUNT('a', 1);
  lib_add(here(r->v), here(a->v), here(b->v));
  GIVE(r, a->m + b->m);
}
INLINE void fe_sub(fe r, const fe a, const fe b) {
  NEED(a, 31); NEED(b, 1);
  COUNT('a', 1);
  lib_sub(here(r->v), here(a->v), here(b->v));
  GIVE(r, a->m + 2);
}
INLINE void fe_neg(fe r, const fe a) {
  NEED(a, 1);
  COUNT('a', 1);
  lib_sub(here(r->v), here(ZERO->v), here(a->v));
  GIVE(r, 2);
}
INLINE void fe_cmov(fe r, const fe u, const fe v, mask c) { /* v if c, else u */
  NEED(u, 63); NEED(v, 63);
  UNROLL for (size_t i = 0; i < W; i++) { r->v[i] = choose(c, ld(here(v->v), i), ld(here(u->v), i)); }
  CHOSEN(r, u, v);
}
INLINE void fe_cneg(fe r, const fe a, mask c) { /* -a if c, else a */
  fe n;
  fe_neg(n, a);
  fe_cmov(r, a, n, c);
}

#if CURVE == 384
INLINE void fe_carry(fe r, const fe a) {
  NEED(a, 63);
  UNROLL for (size_t i = 0; i < W; i++) { r->v[i] = ld(here(a->v), i); }
  GIVE(r, 1);
}
/* k a for k < 2^16; the seventh word folds by 2^384 = 2^128 + 2^96 - 2^32 + 1. */
INLINE void fe_mul_small(fe r, const fe a, uint64_t k) {
  NEED(a, 8); COUNT('k', 1);
  uint64_t fold[W] = {0};
  uint64_t top = 0;
  UNROLL for (size_t i = 0; i < W; i++) {
    u128 t = mulw(ld(here(a->v), i), k) + top;
    r->v[i] = (uint64_t)t;
    top = (uint64_t)(t >> 64);
  }
  u128 low = ((u128)top << 96) - ((u128)top << 32) + top;
  fold[0] = (uint64_t)low;
  fold[1] = (uint64_t)(low >> 64);
  fold[2] = top;
  lib_tighten(here(r->v), here(r->v));
  lib_add(here(r->v), here(r->v), here(fold));
  GIVE(r, 1);
}
#else
#define LOW58 0x3ffffffffffffff
#define LOW57 0x1ffffffffffffff
/* The same value with magnitude 1. */
INLINE void fe_carry(fe r, const fe a) {
  NEED(a, 63);
  uint64_t top = ld(here(a->v), 8);
  uint64_t c = top >> 57;
  UNROLL for (size_t i = 0; i < 8; i++) {
    uint64_t x = ld(here(a->v), i);
    r->v[i] = (x & LOW58) + c;
    c = x >> 58;
  }
  r->v[8] = (top & LOW57) + c;
  GIVE(r, 1);
}
/* k a for k <= 2^12. */
INLINE void fe_mul_small(fe r, const fe a, uint64_t k) {
  NEED(a, 8); COUNT('k', 1);
  u128 top = mulw(ld(here(a->v), 8), k);
  uint64_t c = (uint64_t)(top >> 57);
  UNROLL for (size_t i = 0; i < 8; i++) {
    u128 x = mulw(ld(here(a->v), i), k);
    r->v[i] = ((uint64_t)x & LOW58) + c;
    c = (uint64_t)(x >> 58);
  }
  r->v[8] = ((uint64_t)top & LOW57) + c;
  GIVE(r, 1);
}
#endif

INLINE mask fe_is_zero(const fe a) {
  NEED(a, 8);
  mask m = lib_is_zero(here(a->v));
  return hide(m);
}
INLINE mask fe_equal(const fe a, const fe b) {
  fe d;
  fe_sub(d, a, b);
  mask m = fe_is_zero(d);
  return m;
}
INLINE mask fe_is_odd(const fe a) { /* of the representative in [0, p) */
  NEED(a, 8);
  uint64_t w[W];
  lib_to_words(here(w), here(a->v));
  return hide(0 - (ld(here(w), 0) & 1));
}

/* The symbol and the inverse, of a != 0. */
INLINE mask fe_is_square(const fe a) {
  NEED(a, 8); NONZERO(a); COUNT('L', 1);
  uint64_t w[W];
  lib_to_words(here(w), here(a->v));
  mask m = lib_is_square(here(w));
  return hide(m);
}
INLINE void fe_is_square2(mask m[2], const fe a, const fe b) {
  NEED(a, 8); NEED(b, 8); NONZERO(a); NONZERO(b); COUNT('L', 2);
  uint64_t w[W];
  uint64_t x[W];
  lib_to_words(here(w), here(a->v));
  lib_to_words(here(x), here(b->v));
  lib_is_square2(here(m), here(w), here(x));
}
INLINE void fe_inv(fe r, const fe a) {
  NEED(a, 8); NONZERO(a); COUNT('I', 1);
  uint64_t w[W];
  uint64_t i[W];
  lib_to_words(here(w), here(a->v));
  lib_invert_is_square(here(i), here(w));
  lib_from_words(here(r->v), here(i));
  GIVE(r, 1);
}
INLINE mask fe_inv_is_square(fe r, const fe a) {
  NEED(a, 8); NONZERO(a); COUNT('G', 1);
  uint64_t w[W];
  uint64_t i[W];
  lib_to_words(here(w), here(a->v));
  mask m = lib_invert_is_square(here(i), here(w));
  lib_from_words(here(r->v), here(i));
  GIVE(r, 1);
  return hide(m);
}

/* L big-endian bytes: reduced modulo p (P-384), or without their top 7 bits (P-521). */
INLINE void fe_from_bytes(fe r, const uint8_t in[L]) {
  uint64_t w[W];
  lib_words_from_bytes(here(w), here(in));
#if CURVE == 384
  lib_tighten(here(r->v), here(w));
#else
  lib_from_words(here(r->v), here(w));
#endif
  GIVE(r, 1);
}
/* WIDE big-endian bytes modulo p, as RFC 9380's hash_to_field reads them.  The first L bytes hold the high part,
 * which a shift frees of the bytes that it shares with the last L. */
INLINE void fe_from_wide(fe r, const uint8_t in[WIDE]) {
  fe lo;
  fe hi;
  uint64_t w[W];
  lib_words_from_bytes(here(w), here(in));
  fe_from_bytes(lo, in + (WIDE - L));
#if CURVE == 384
  fe t = FE(0);
  UNROLL for (size_t i = 0; i < 3; i++) { t->v[i] = ld(here(w), i + 3); }
  fe_mul(hi, t, TWO384);
  fe_add(r, lo, hi);
#else
  uint64_t t[W] = {0};
  UNROLL for (size_t i = 0; i < 4; i++) { t[i] = shrd(ld(here(w), i + 4), ld(here(w), i + 5), 9); }
  t[4] = ld(here(w), 8) >> 9;
  lib_from_words(here(hi->v), here(t));
  GIVE(hi, 1);
  fe_add(r, lo, hi);
#endif
  fe_carry(r, r);
}
INLINE mask top_bit(const uint8_t in[L]) { return hide(0 - ((uint64_t)in[0] >> 7)); }
INLINE void fe_to_bytes(uint8_t out[L], const fe a) {
  NEED(a, 8);
  uint64_t w[W];
  lib_to_words(here(w), here(a->v));
  lib_words_to_bytes(here(out), here(w), 0xffffffffffffffff);
}

INLINE void fe2_load(fe2 r, const fe a, const fe b) {
  NEED(a, 8); NEED(b, 8);
  pair_load(here(r->v), here(a->v), here(b->v));
}
INLINE void fe2_store(fe a, fe b, const fe2 x) {
  pair_store(here(a->v), here(b->v), here(x->v));
  GIVE(a, 3); GIVE(b, 3);
}
INLINE void fe2_mul(fe2 r, const fe2 x, const fe2 y) {
  APART(r, x); APART(r, y); COUNT('m', 2);
  pair_mul(here(r->v), here(x->v), here(y->v));
}
INLINE void fe2_sqrn(fe2 r, const fe2 x, uint64_t n) {
  APART(r, x); COUNT('s', 2 * n);
  pair_run_sqr(here(r->v), here(x->v), n);
}
#endif
