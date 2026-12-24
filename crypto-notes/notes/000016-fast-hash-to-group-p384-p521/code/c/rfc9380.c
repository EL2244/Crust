/* RFC 9380 for P-384 and P-521, from the expanded bytes: hash_to_field, the simplified SWU map of appendix F.2 and the
 * sum of two maps.  sqrt_ratio(n, d) takes n (n d)^((p - 3)/4), which agrees with appendix F.2.1.2 up to the sign that
 * the map fixes afterwards and saves two products.  Included by maps.c. */

/* The state of the map when it reaches its power of c = n d, where g(x1) = n/d, x1 = xn/xd and d = xd^3. */
typedef struct { fe u, zuu, xn, xd, dd, n, d, c; } sswu;

STEP void sswu_begin(sswu *s, const uint8_t in[WIDE]) {
  fe uu, t, a, b;
  fe_from_wide(s->u, in);
  fe_sqr(uu, s->u);
  fe_mul_small(t, uu, SSWU_MINUS_Z);
  fe_neg(s->zuu, t);
  fe_sqr(a, t);
  fe_sub(a, a, t);
  fe_add(t, a, ONE);
  fe_mul(s->xn, B, t);
  mask z = fe_is_zero(a);
  fe_cmov(a, a, SSWU_C1, z);
  triple(s->xd, a);
  fe_sqr(s->dd, s->xd);
  fe_mul(s->d, s->dd, s->xd);
  triple(t, s->dd);
  fe_sqr(a, s->xn);
  fe_sub(a, a, t);
  fe_mul(b, a, s->xn);
  fe_mul(t, B, s->d);
  fe_add(s->n, b, t);
  fe_mul(s->c, s->n, s->d);
}

/* From power = c^((p - 3)/4): y1 with y1^2 = +-n/d, and whether the sign is +. */
STEP mask sswu_root(fe y1, const sswu *s, const fe power) {
  fe yy, t;
  fe_mul(y1, s->n, power);
  fe_sqr(yy, y1);
  fe_mul(t, yy, s->d);
  mask sq = fe_equal(s->n, t);
  return sq;
}

/* y, and the numerator of x over xd. */
STEP void sswu_end(fe x, fe y, const sswu *s, const fe y1, mask sq) {
  fe t, a;
  fe_mul(x, s->zuu, s->xn);
  fe_cmov(x, x, s->xn, sq);
  fe_mul(t, y1, SSWU_C2);
  fe_mul(a, s->zuu, s->u);
  fe_mul(y, a, t);
  fe_cmov(y, y, y1, sq);
  mask odd_u = fe_is_odd(s->u);
  mask odd_y = fe_is_odd(y);
  mask flip = mask_xor(odd_u, odd_y);
  fe_cneg(y, y, flip);
}

STEP void sswu_point(point *p, const sswu *s, const fe power) {
  fe y, y1;
  mask sq = sswu_root(y1, s, power);
  sswu_end(p->X, y, s, y1, sq);
  fe_mul(p->Y, y, s->xd);
  fe_carry(p->Z, s->xd);
}

/* encode_to_curve */
STEP void sswu_encode(point *p, const uint8_t in[WIDE]) {
  sswu s;
  fe power;
  sswu_begin(&s, in);
  pow_m3d4(power, s.c);
  sswu_point(p, &s, power);
}

/* The affine point with no inversion, since power y1 = +-1/d. */
STEP void sswu_affine(fe x, fe y, const sswu *s, const fe power, const fe y1, mask sq) {
  fe xn, i, j;
  sswu_end(xn, y, s, y1, sq);
  mask not_sq = mask_not(sq);
  fe_mul(i, power, y1);
  fe_cneg(i, i, not_sq);
  fe_mul(j, i, s->dd);
  fe_mul(x, xn, j);
}

/* encode_to_curve, affine, with the inversion inside the power */
STEP void sswu_encode_inverse_in_power(fe x, fe y, const uint8_t in[WIDE]) {
  sswu s;
  fe power, y1;
  sswu_begin(&s, in);
  pow_m3d4(power, s.c);
  mask sq = sswu_root(y1, &s, power);
  sswu_affine(x, y, &s, power, y1, sq);
}

/* hash_to_curve, with the powers side by side */
STEP void sswu_hash(point *p, const uint8_t in[2 * WIDE]) {
  sswu s, t;
  fe a, b;
  point q0, q1;
  sswu_begin(&s, in);
  sswu_begin(&t, in + WIDE);
  pow2_m3d4(a, b, s.c, t.c);
  sswu_point(&q0, &s, a);
  sswu_point(&q1, &t, b);
  point_add(p, &q0, &q1);
}

/* hash_to_curve, one map after the other */
STEP void sswu_hash_serial(point *p, const uint8_t in[2 * WIDE]) {
  point q0, q1;
  sswu_encode(&q0, in);
  sswu_encode(&q1, in + WIDE);
  point_add(p, &q0, &q1);
}

/* Another function, affine, with the inversion for the chord inside the first power.  Each map has two candidates for
 * its abscissa; where one of the first map equals one of the second the result is (0, 0), and elsewhere hash_to_curve.
 * e11 to e22 are the four differences, times both denominators. */
STEP void sswu_hash_inverse_in_power(fe px, fe py, const uint8_t in[2 * WIDE]) {
  sswu s, t;
  fe a1, a2, b1, b2, e11, e12, e21, e22, e1, e2, e, c, g, ps, pt, ys, yt, x0, y0, x1, y1, i, slope, u, v;
  sswu_begin(&s, in);
  sswu_begin(&t, in + WIDE);
  fe_mul(a1, s.xn, t.xd);
  fe_mul(a2, a1, s.zuu);
  fe_mul(b1, t.xn, s.xd);
  fe_mul(b2, b1, t.zuu);
  fe_sub(e11, a1, b1);
  fe_sub(e12, a1, b2);
  fe_sub(e21, a2, b1);
  fe_sub(e22, a2, b2);
  fe_mul(e1, e11, e12);
  fe_mul(e2, e21, e22);
  fe_mul(e, e1, e2);
  fe_sqr(u, e);
  fe_mul(c, s.c, u);
  pow2_m3d4(g, pt, c, t.c);
  fe_mul(ps, g, e);
  mask sq_s = sswu_root(ys, &s, ps);
  mask sq_t = sswu_root(yt, &t, pt);
  sswu_affine(x0, y0, &s, ps, ys, sq_s);
  sswu_affine(x1, y1, &t, pt, yt, sq_t);
  /* g ys d = +-1/e; times the three other differences it is the inverse of the one that counts */
  fe_mul(u, g, ys);
  fe_mul(i, u, s.d);
  mask not_sq = mask_not(sq_s);
  fe_cneg(i, i, not_sq);
  fe_cmov(u, e1, e2, sq_s);
  fe_mul(v, i, u);
  fe_cmov(e11, e21, e11, sq_s);
  fe_cmov(e12, e22, e12, sq_s);
  fe_cmov(u, e11, e12, sq_t);
  fe_mul(i, v, u);
  fe_mul(u, s.xd, t.xd);
  fe_mul(v, i, u);
  fe_carry(y0, y0);
  fe_carry(y1, y1);
  fe_sub(u, y0, y1);
  fe_mul(slope, u, v);
  fe_sqr(u, slope);
  fe_sub(u, u, x0);
  fe_sub(u, u, x1);
  fe_carry(u, u);
  fe_sub(v, x0, u);
  fe_mul(c, slope, v);
  fe_sub(c, c, y0);
  mask none = fe_is_zero(e);
  fe_cmov(px, u, ZERO, none);
  fe_cmov(py, c, ZERO, none);
}

/* For sswu_hash_forward: from r = SQRT(n xd), the numerators of x over xd and, up to sign, of y over xd^2. */
STEP void sswu_numerators(fe xn, fe yn, const sswu *s, const fe c, const fe r) {
  fe t, a;
  mask sq = is_root(r, c);
  fe_mul(xn, s->zuu, s->xn);
  fe_cmov(xn, xn, s->xn, sq);
  fe_mul(t, r, SSWU_C2);
  fe_mul(a, s->zuu, s->u);
  fe_mul(yn, a, t);
  fe_cmov(yn, yn, r, sq);
}

/* x and, up to sign, y from i = 1/xd; returns whether the sign is wrong. */
STEP mask sswu_scale(fe x, fe y, const sswu *s, const fe xn, const fe yn, const fe i) {
  fe ii;
  fe_mul(x, xn, i);
  fe_sqr(ii, i);
  fe_mul(y, yn, ii);
  mask odd_u = fe_is_odd(s->u);
  mask odd_y = fe_is_odd(y);
  mask flip = mask_xor(odd_u, odd_y);
  return flip;
}

/* hash_to_curve, affine, from the exponent (p + 1)/4, which is 2^519 on P-521.  One inversion serves both
 * denominators and the slope, of the chord or, for equal abscissas, of the tangent. */
STEP void sswu_hash_forward(fe px, fe py, const uint8_t in[2 * WIDE]) {
  sswu s, t;
  fe c0, c1, r0, r1, xn0, xn1, yn0, yn1, den, w, i, iw, id, i0, i1, x0, x1, y0, y1, slope, u, v;
  sswu_begin(&s, in);
  sswu_begin(&t, in + WIDE);
  fe_mul(c0, s.n, s.xd);
  fe_mul(c1, t.n, t.xd);
  pow2_p1d4(r0, r1, c0, c1);
  sswu_numerators(xn0, yn0, &s, c0, r0);
  sswu_numerators(xn1, yn1, &t, c1, r1);
  fe_mul(u, xn0, t.xd);
  fe_mul(v, xn1, s.xd);
  fe_sub(den, u, v);
  mask equal = fe_is_zero(den);
  fe_add(u, yn0, yn0);
  fe_cmov(den, den, u, equal);
  fe_mul(w, s.xd, t.xd);
  fe_mul(u, w, den);
  fe_inv(i, u);
  fe_mul(iw, i, den);
  fe_mul(id, i, w);
  fe_mul(i0, iw, t.xd);
  fe_mul(i1, iw, s.xd);
  mask flip0 = sswu_scale(x0, y0, &s, xn0, yn0, i0);
  mask flip1 = sswu_scale(x1, y1, &t, xn1, yn1, i1);
  fe_cneg(y0, y0, flip0);
  fe_cneg(y1, y1, flip1);
  fe_carry(y0, y0);
  fe_carry(y1, y1);
  fe_sqr(u, x0);
  fe_sub(u, u, ONE);
  triple(v, u);
  fe_cneg(v, v, flip0);
  fe_sub(u, y0, y1);
  fe_cmov(u, u, v, equal);
  fe_cmov(w, w, s.dd, equal);
  fe_mul(v, u, w);
  fe_mul(slope, v, id);
  fe_sqr(u, slope);
  fe_sub(u, u, x0);
  fe_sub(u, u, x1);
  fe_carry(u, u);
  fe_sub(v, x0, u);
  fe_mul(w, slope, v);
  fe_sub(w, w, y0);
  fe_add(v, y0, y1);
  mask opposite = fe_is_zero(v);
  mask none = mask_and(equal, opposite);
  fe_cmov(px, u, ZERO, none);
  fe_cmov(py, w, ZERO, none);
}
