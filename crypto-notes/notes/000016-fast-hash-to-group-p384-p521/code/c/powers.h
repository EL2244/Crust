/* Fixed powers.  pow_E(r, a) and pow2_E(r, s, a, b), two side by side, for E among
 *   p1d4 = (p + 1)/4, m3d4 = (p - 3)/4, p1d8 = (p + 1)/8, m7d8 = (p - 7)/8, and on P-384 p1d12 = (p + 1)/12, m11d12 = (p - 11)/12.
 * They take magnitude 8 and give 1.  In vector lanes a pair costs less than one scalar power, so a single power runs as a pair. */
#ifndef POWERS_H
#define POWERS_H
#include "field.h"

#define T fe2
#define SQRN fe2_sqrn
#define MUL fe2_mul
#define CHAIN(e) chain2_##e
#include "powers.inc"
#undef T
#undef SQRN
#undef MUL
#undef CHAIN

#define POWER2(e) \
  STEP void pow2_##e(fe r, fe s, const fe a, const fe b) { \
    fe2 x, y; \
    fe2_load(x, a, b); \
    chain2_##e(y, x); \
    fe2_store(r, s, y); \
    fe_carry(r, r); \
    fe_carry(s, s); \
  }

#ifdef BACKEND_IFMA
#define POWER(e) \
  POWER2(e) \
  STEP void pow_##e(fe r, const fe a) { \
    fe s; \
    pow2_##e(r, s, a, a); \
  }
#else
#define T fe
#define SQRN fe_sqrn
#define MUL fe_chain_mul
#define CHAIN(e) chain_##e
#include "powers.inc"
#undef T
#undef SQRN
#undef MUL
#undef CHAIN
#define POWER(e) \
  POWER2(e) \
  STEP void pow_##e(fe r, const fe a) { \
    fe x; \
    fe_carry(x, a); \
    chain_##e(r, x); \
    fe_carry(r, r); \
  }
#endif

POWER(p1d4)
POWER(m3d4)
POWER(p1d8)
POWER(m7d8)
#if CURVE == 384
POWER(p1d12)
POWER(m11d12)
#endif
#endif
