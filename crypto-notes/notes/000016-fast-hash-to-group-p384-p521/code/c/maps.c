/* The maps of one curve, from bytes to bytes or words. */
#include "derive.h"
#include "curve.h"
#include "derive.c"
#include "fourth_root.c"
#include "rfc9380.c"
#include "others.c"

#if defined(FE_CHECK) && CURVE == 384
long fe_count[128];
#endif

STEP void put_words(uint64_t out[W], const fe a) {
  NEED(a, 8);
  UNROLL for (size_t i = 0; i < W; i++) { out[i] = ld(here(a->v), i); }
}
STEP void put_point(uint64_t out[3 * W], const point *p) {
  put_words(out, p->X);
  put_words(out + W, p->Y);
  put_words(out + 2 * W, p->Z);
}
STEP void put_affine(uint8_t out[2 * L], const fe x, const fe y) {
  fe_to_bytes(out, x);
  fe_to_bytes(out + L, y);
}

/* A map with projective output gives two entries; the affine one adds an inversion. */
#define POINT(f, n) \
  STEP void f##_projective(uint64_t out[3 * W], const uint8_t in[n]) { \
    point p; \
    f(&p, in); \
    put_point(out, &p); \
  } \
  STEP void f##_affine(uint8_t out[2 * L], const uint8_t in[n]) { \
    point p; \
    fe x, y; \
    f(&p, in); \
    point_to_affine(x, y, &p); \
    put_affine(out, x, y); \
  }
#define POINTS(f, n) \
  STEP void f##_projective(uint64_t out[6 * W], const uint8_t in[2 * (n)]) { \
    point p, q; \
    f(&p, &q, in); \
    put_point(out, &p); \
    put_point(out + 3 * W, &q); \
  } \
  STEP void f##_affine(uint8_t out[4 * L], const uint8_t in[2 * (n)]) { \
    point p, q; \
    fe x1, y1, x2, y2; \
    f(&p, &q, in); \
    point_to_affine2(x1, y1, x2, y2, &p, &q); \
    put_affine(out, x1, y1); \
    put_affine(out + 2 * L, x2, y2); \
  }
#define DIRECT(f, n) \
  STEP void f##_affine(uint8_t out[2 * L], const uint8_t in[n]) { \
    fe x, y; \
    f(x, y, in); \
    put_affine(out, x, y); \
  }
#define ABSCISSA(f, n) \
  STEP void f##_x_only(uint64_t out[2 * W], const uint8_t in[n]) { \
    fe x, z; \
    f(x, z, in); \
    put_words(out, x); \
    put_words(out + W, z); \
  }
#include "maps.inc"
#undef POINT
#undef POINTS
#undef DIRECT
#undef ABSCISSA

/* ---- the same entries behind one type of pointer ---- */

/* n >= 16 bytes, in pieces of 16; the last may overlap the one before.  The barrier keeps the loop from becoming a call
 * of memcpy, which may use registers that the guard does not clear. */
INLINE void copy_bytes(uint8_t *to, const uint8_t *from, size_t n) {
  typedef uint8_t piece __attribute__((vector_size(16), aligned(1), may_alias));
  _Pragma("GCC unroll 27") for (size_t i = 0; i + 16 < n; i += 16) {
    *(piece *)(to + i) = *(const piece *)(from + i);
    __asm__("" : : : "memory");
  }
  *(piece *)(to + n - 16) = *(const piece *)(from + n - 16);
}
/* On copies, so that every address is an offset from the stack pointer. */
#define ANY(g, n, type, count)                                                      \
  static void any_##g(void *out, const uint8_t *in) {                               \
    uint8_t bytes[n];                                                               \
    type result[count];                                                             \
    hold(out);                                                                      \
    copy_bytes(bytes, in, n);                                                       \
    g(result, bytes);                                                               \
    take(out);                                                                      \
    copy_bytes(out, (const uint8_t *)result, sizeof result);                        \
  }
#define POINT(f, n) ANY(f##_projective, n, uint64_t, 3 * W) ANY(f##_affine, n, uint8_t, 2 * L)
#define POINTS(f, n) ANY(f##_projective, 2 * (n), uint64_t, 6 * W) ANY(f##_affine, 2 * (n), uint8_t, 4 * L)
#define DIRECT(f, n) ANY(f##_affine, n, uint8_t, 2 * L)
#define ABSCISSA(f, n) ANY(f##_x_only, n, uint64_t, 2 * W)
#include "maps.inc"
#undef POINT
#undef POINTS
#undef DIRECT
#undef ABSCISSA

#define POINT(f, n) {#f, any_##f##_projective, PROJECTIVE, n, 1}, {#f, any_##f##_affine, AFFINE, n, 1},
#define POINTS(f, n) {#f, any_##f##_projective, PROJECTIVE, n, 2}, {#f, any_##f##_affine, AFFINE, n, 2},
#define DIRECT(f, n) {#f, any_##f##_affine, AFFINE, n, 1},
#define ABSCISSA(f, n) {#f, any_##f##_x_only, X_ONLY, n, 1},
const struct map JOIN(p, CURVE, _maps)[] = {
#include "maps.inc"
    {0, 0, 0, 0, 0}};

/* In IFMA lanes a second power is cheaper than a symbol.  For P-521 with ADX the faster form depends on the core
 * (bench/RESULTS.md). */
#ifdef BACKEND_IFMA
#define FASTEST any_derive_ac_affine
#else
#define FASTEST any_derive_c_affine
#endif
void JOIN(p, CURVE, _derive)(uint8_t out[2 * L], const uint8_t in[2 * L]) { guarded(FASTEST, out, in); }
