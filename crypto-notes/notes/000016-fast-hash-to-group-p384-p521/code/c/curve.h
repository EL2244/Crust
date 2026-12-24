/* The curve y^2 = g(x) = x^3 - 3x + b, in homogeneous coordinates. */
#ifndef CURVE_H
#define CURVE_H
#include "powers.h"

typedef struct { fe X, Y, Z; } point; /* (X/Z, Y/Z); the identity is (0 : Y : 0) */

/* r = g(x).  mag: x <= 8, r <= 2 */
STEP void curve_rhs(fe r, const fe x) {
  fe xx, t;
  fe_sqr(xx, x);
  fe_sub(xx, xx, THREE);
  fe_mul(t, xx, x);
  fe_add(r, t, B);
}

/* x = X0 + ETA w and g(x).  mag: w <= 8, x <= 2, gx <= 2 */
STEP void abscissa(fe x, fe gx, const fe w) {
  fe_mul(x, ETA, w);
  fe_add(x, x, X0);
  curve_rhs(gx, x);
}

/* n = X1 w - ETA, the numerator of x' = X1 - ETA/w.  mag: w <= 8, n <= 3 */
STEP void other_numerator(fe n, const fe w) {
  fe_mul(n, X1, w);
  fe_sub(n, n, ETA);
}

/* Whether y^2 = a.  mag: y <= 8, a <= 6 */
STEP mask is_root(const fe y, const fe a) {
  fe yy;
  fe_sqr(yy, y);
  mask sq = fe_equal(a, yy);
  return sq;
}

/* r = 3a.  mag: a <= 15, r <= 1 */
STEP void triple(fe r, const fe a) {
  fe t;
  fe_add(t, a, a);
  fe_add(t, t, a);
  fe_carry(r, t);
}

/* r = a, or 1 if a = 0.  mag: a <= 8 */
STEP void nonzero(fe r, const fe a) {
  mask z = fe_is_zero(a);
  fe_cmov(r, a, ONE, z);
}

/* r = a1 b2 + a2 b1, given aa = a1 a2 and bb = b1 b2.  mag: a1, b1, a2, b2 <= 4, aa, bb <= 1, r <= 5 */
STEP void cross(fe r, const fe a1, const fe b1, const fe a2, const fe b2, const fe aa, const fe bb) {
  fe s, t;
  fe_add(s, a1, b1);
  fe_add(t, a2, b2);
  fe_mul(r, s, t);
  fe_sub(r, r, aa);
  fe_sub(r, r, bb);
}

/* Complete addition for a = -3 (Renes, Costello, Batina, ePrint 2015/1060, algorithm 4).  mag: in <= 4, out <= 3 */
STEP void point_add(point *r, const point *p, const point *q) {
  fe xx, yy, zz, xy, xz, yz, t, plus, minus, zz3, w, m, u, v;
  fe_mul(xx, p->X, q->X);
  fe_mul(yy, p->Y, q->Y);
  fe_mul(zz, p->Z, q->Z);
  cross(xy, p->X, p->Y, q->X, q->Y, xx, yy);
  cross(xz, p->X, p->Z, q->X, q->Z, xx, zz);
  cross(yz, p->Y, p->Z, q->Y, q->Z, yy, zz);
  fe_mul(u, B, zz);
  fe_sub(u, xz, u);
  triple(t, u);
  fe_add(plus, yy, t);
  fe_sub(minus, yy, t);
  triple(zz3, zz);
  fe_mul(u, B, xz);
  fe_sub(u, u, zz3);
  fe_sub(u, u, xx);
  triple(w, u);
  triple(m, xx);
  fe_sub(m, m, zz3);
  fe_mul(u, xy, plus);
  fe_mul(v, yz, w);
  fe_sub(r->X, u, v);
  fe_mul(u, minus, plus);
  fe_mul(v, m, w);
  fe_add(r->Y, u, v);
  fe_mul(u, yz, minus);
  fe_mul(v, xy, m);
  fe_add(r->Z, u, v);
}

/* (x, y) = (X i, Y i), or (0, 0) for the identity; i = 1/Z otherwise. */
STEP void scale(fe x, fe y, const point *p, const fe i) {
  fe j;
  mask z = fe_is_zero(p->Z);
  fe_cmov(j, i, ZERO, z);
  fe_mul(x, p->X, j);
  fe_mul(y, p->Y, j);
}

STEP void point_to_affine(fe x, fe y, const point *p) {
  fe z, i;
  nonzero(z, p->Z);
  fe_inv(i, z);
  scale(x, y, p, i);
}

/* Two points with one inversion. */
STEP void point_to_affine2(fe x1, fe y1, fe x2, fe y2, const point *p, const point *q) {
  fe z1, z2, zz, i, i1, i2;
  nonzero(z1, p->Z);
  nonzero(z2, q->Z);
  fe_mul(zz, z1, z2);
  fe_inv(i, zz);
  fe_mul(i1, i, z2);
  fe_mul(i2, i, z1);
  scale(x1, y1, p, i1);
  scale(x2, y2, q, i2);
}
#endif
