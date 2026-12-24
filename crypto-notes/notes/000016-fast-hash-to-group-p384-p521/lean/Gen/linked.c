/* The flattened text as a program: it takes the place of maps.c under code/c/test/run.c. */
#include "field/helpers.h"
#define FASTP_STATIC static __attribute__((noinline, unused))
#define FASTP_PUBLIC
#include FLAT
#include "derive.h"
#define JOIN_(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN_(a, b, c)
#define L (CURVE == 384 ? 48 : 66)
#define WIDE (CURVE == 384 ? 72 : 98)
#define ANY(g) static void any_##g(void *out, const uint8_t *in) { JOIN(p, CURVE, _##g)(out, in); }
#define POINT(f, n) ANY(f##_projective) ANY(f##_affine)
#define POINTS POINT
#define DIRECT(f, n) ANY(f##_affine)
#define ABSCISSA(f, n) ANY(f##_x_only)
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
void JOIN(p, CURVE, _derive)(uint8_t *out, const uint8_t *in) { any_derive_c_affine(out, in); }
