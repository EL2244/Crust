/* The other maps that DERIVE is compared with (writeup/design-space.md).  Included by maps.c. */

/* ---- the total branch: w = t^2 ---- */

typedef struct { fe t, w, x, gx; } total;

STEP void total_begin(total *s, const uint8_t in[L]) {
  fe_from_bytes(s->t, in);
  fe_sqr(s->w, s->t);
  abscissa(s->x, s->gx, s->w);
}

STEP void total_end(point *p, const total *s, const fe root) {
  fe y;
  mask sq = is_root(root, s->gx);
  mask odd = fe_is_odd(s->t);
  mask flip = mask_and(sq, odd);
  mask other = mask_not(sq);
  fe_cneg(y, root, flip);
  assemble(p, s->t, s->w, s->x, y, other);
}

STEP void total_branch(point *p, const uint8_t in[L]) {
  total s;
  fe y;
  total_begin(&s, in);
  pow_p1d4(y, s.gx);
  total_end(p, &s, y);
}

STEP void total_twice(point *p, const uint8_t in[2 * L]) {
  total s, t;
  fe y, z;
  point p1, p2;
  total_begin(&s, in);
  total_begin(&t, in + L);
  pow2_p1d4(y, z, s.gx, t.gx);
  total_end(&p1, &s, y);
  total_end(&p2, &t, z);
  point_add(p, &p1, &p2);
}

STEP void total_twice_serial(point *p, const uint8_t in[2 * L]) {
  point p1, p2;
  total_branch(&p1, in);
  total_branch(&p2, in + L);
  point_add(p, &p1, &p2);
}

/* ---- two symbols and a root, on the conic y0^2 + 3t^2 = 12 ---- */

/* x = d n and r = d^4 g(n/d), given dd = d^2 and bd4 = b d^4; r = 1 for d = 0.  mag: n <= 8 */
STEP void scaled_rhs(fe x, fe r, const fe n, const fe d, const fe dd, const fe bd4) {
  fe s, t;
  fe_mul(x, d, n);
  fe_sqr(s, n);
  triple(t, dd);
  fe_sub(s, s, t);
  fe_mul(t, x, s);
  fe_add(t, t, bd4);
  nonzero(r, t);
}

STEP void two_symbols(point *p, const uint8_t in[2 * L]) {
  fe m, s, mm, ss, d, n, dn, dd, h, plus, minus, e, n1, n2, n3, d3, d2, dd3, dd2, bd4, x1, x2, x3, r1, r2, r3, y, a, b;
  mask sq[2];
  fe_from_bytes(m, in);
  fe_from_bytes(s, in + L);
  fe_sqr(mm, m);
  fe_sqr(ss, s);
  triple(a, mm);
  fe_add(d, ONE, a);
  fe_sub(n, ONE, a);
  fe_mul(dn, d, n);
  fe_sqr(dd, d);
  fe_sqr(a, n);
  fe_mul_small(a, a, 8);
  fe_mul_small(b, dd, 6);
  fe_sub(a, a, b);
  fe_mul(h, dn, a);
  fe_sqr(a, dd);
  fe_mul(b, B, a);
  fe_add(h, h, b);
  fe_carry(h, h);
  fe_add(plus, ss, h);
  fe_sub(minus, ss, h);
  fe_mul(a, mm, ss);
  fe_mul_small(e, a, 144);
  /* three candidates, n3/d3, n2/d2 and n1/d2, of which one or all are abscissas */
  fe_mul(a, dn, e);
  fe_sqr(n3, plus);
  fe_add(n3, n3, a);
  fe_add(n3, n3, a);
  fe_mul(d3, dd, e);
  fe_mul(d2, d, plus);
  fe_mul(a, m, minus);
  fe_mul_small(a, a, 6);
  fe_mul(b, n, plus);
  fe_sub(n1, a, b);
  fe_neg(n2, a);
  fe_sub(n2, n2, b);
  fe_sqr(dd3, d3);
  fe_sqr(a, dd3);
  fe_mul(b, B, a);
  scaled_rhs(x3, r3, n3, d3, dd3, b);
  fe_sqr(dd2, d2);
  fe_sqr(a, dd2);
  fe_mul(bd4, B, a);
  scaled_rhs(x2, r2, n2, d2, dd2, bd4);
  scaled_rhs(x1, r1, n1, d2, dd2, bd4);
  fe_is_square2(sq, r3, r2);
  fe_cmov(x1, x1, x2, sq[1]);
  fe_cmov(p->X, x1, x3, sq[0]);
  fe_cmov(r1, r1, r2, sq[1]);
  fe_cmov(r1, r1, r3, sq[0]);
  fe_cmov(p->Z, dd2, dd3, sq[0]);
  pow_p1d4(y, r1);
  mask odd = fe_is_odd(s);
  fe_cneg(p->Y, y, odd);
}

#if CURVE == 384
/* ---- Icart's map at 3t plus the total branch at u, from one sixth root ---- */

/* tt = t^2, t4 = t^4 and f = 1 - 4b t^2 + 18 t^4 - 27 t^8. */
STEP void sixth_begin(fe t, fe tt, fe t4, fe f, total *s, const uint8_t in[2 * L]) {
  fe a, b;
  fe_from_bytes(t, in);
  nonzero(t, t);
  total_begin(s, in + L);
  fe_sqr(tt, t);
  fe_sqr(t4, tt);
  fe_sqr(a, t4);
  fe_mul_small(a, a, 27);
  fe_mul_small(b, t4, 18);
  fe_sub(f, b, a);
  fe_mul(a, B, tt);
  fe_mul_small(a, a, 4);
  fe_sub(f, f, a);
  fe_add(f, f, ONE);
}

STEP void sixth_root(point *p, const uint8_t in[2 * L]) {
  total s;
  fe t, tt, t4, f, aa, k, l, c, z, zz, z3, r, tk, w, g, a, b;
  point p1, p2;
  sixth_begin(t, tt, t4, f, &s, in);
  fe_mul(aa, t, f);
  fe_add(aa, aa, aa);
  fe_mul(k, aa, s.gx);
  fe_mul(l, aa, k);
  fe_sqr(a, k);
  fe_mul(c, a, l);
  pow_p1d12(z, c);
  fe_sqr(zz, z);
  fe_mul(z3, zz, z);
  mask sq = is_root(z3, c);
  mask other = mask_not(sq);
  fe_cneg(r, zz, other);
  fe_mul(tk, t, k);
  fe_mul(a, tt, tk);
  triple(w, a);
  fe_add(a, r, w);
  fe_add(p1.X, a, w);
  fe_mul(b, t, a);
  triple(b, b);
  fe_sub(p1.Y, b, k);
  fe_add(p1.Z, tk, tk);
  fe_neg(a, s.t);
  fe_cmov(a, a, ONE, sq);
  fe_mul(g, l, a);
  other_numerator(a, s.w);
  fe_cmov(a, a, s.x, sq);
  fe_mul(p2.X, g, a);
  mask odd = fe_is_odd(s.t);
  mask flip = mask_and(sq, odd);
  fe_cneg(p2.Y, z3, flip);
  fe_cmov(a, s.w, ONE, sq);
  fe_mul(p2.Z, g, a);
  point_add(p, &p1, &p2);
}

/* Another function, affine, with the inversion inside the power: the identity, as (0, 0), also where the two points are equal. */
STEP void sixth_root_inverse_in_power(fe px, fe py, const uint8_t in[2 * L]) {
  total s;
  fe t, tt, t4, f, u1, n, tt3, tt4, ap, am, app, amm, mp, mm, mpm, m, tm, fm, bb, k, kk, l, c, power, g, z, zz, j;
  fe ik, i, xi, im, iu, iuu, x1, y1, x2, y2, d, dx, slope, a, b;
  sixth_begin(t, tt, t4, f, &s, in);
  nonzero(u1, s.t);
  other_numerator(n, s.w);
  triple(tt3, tt);
  fe_mul_small(tt4, tt, 4);
  fe_sub(ap, s.x, tt3);
  fe_mul(a, tt3, s.w);
  fe_sub(am, n, a);
  fe_sqr(app, ap);
  fe_sqr(amm, am);
  fe_mul(a, app, ap);
  fe_mul(mp, tt4, a);
  fe_carry(f, f);
  fe_sub(mp, mp, f);
  fe_mul(a, amm, am);
  fe_mul(mm, tt4, a);
  fe_sqr(a, s.w);
  fe_mul(b, a, s.w);
  fe_mul(a, f, b);
  fe_sub(mm, mm, a);
  fe_mul(mpm, mp, mm);
  fe_mul(m, mpm, u1);
  fe_sqr(a, m);
  fe_mul(fm, f, a);
  fe_mul(tm, t, m);
  fe_add(tm, tm, tm);
  fe_mul(bb, fm, tm);
  fe_mul(k, bb, s.gx);
  fe_mul(l, bb, k);
  fe_sqr(kk, k);
  fe_mul(c, kk, l);
  pow_m11d12(power, c);
  fe_mul(g, kk, power);
  fe_mul(z, g, l);
  fe_sqr(zz, z);
  fe_mul(j, zz, g);
  mask sq = is_root(j, s.gx);
  mask other = mask_not(sq);
  fe_mul(a, power, zz);
  fe_sqr(b, a);
  fe_mul(a, k, l);
  fe_mul(ik, a, b);
  fe_cneg(a, ik, other);
  fe_mul(b, s.gx, a);
  fe_mul(i, fm, b);
  fe_mul(a, zz, ik);
  fe_mul(xi, a, i);
  fe_mul(im, t, i);
  fe_add(im, im, im);
  fe_mul(iu, mpm, im);
  fe_sqr(iuu, iu);
  fe_add(x1, xi, tt3);
  fe_carry(x1, x1);
  fe_mul(a, t, x1);
  triple(y1, a);
  fe_mul_small(a, t4, 9);
  fe_add(a, a, ONE);
  fe_mul(b, m, i);
  fe_mul(c, a, b);
  fe_sub(y1, y1, c);
  fe_carry(y1, y1);
  fe_mul(a, n, iuu);
  fe_cmov(x2, a, s.x, sq);
  fe_carry(x2, x2);
  mask odd = fe_is_odd(s.t);
  mask flip = mask_or(other, odd);
  fe_mul(a, iuu, iu);
  fe_cmov(a, a, ONE, sq);
  fe_mul(y2, j, a);
  fe_cneg(y2, y2, flip);
  fe_cmov(d, s.w, ONE, sq);
  fe_mul(dx, d, xi);
  fe_cmov(a, am, ap, sq);
  fe_add(a, a, dx);
  fe_mul(b, dx, a);
  fe_cmov(a, amm, app, sq);
  fe_add(a, a, b);
  fe_cmov(b, mp, mm, sq);
  fe_mul(c, d, b);
  fe_mul(b, a, c);
  fe_mul(a, u1, im);
  fe_mul(c, tt4, a);
  fe_mul(a, b, c);
  fe_sub(b, y2, y1);
  fe_mul(slope, a, b);
  fe_sqr(a, slope);
  fe_sub(a, a, x1);
  fe_sub(a, a, x2);
  fe_carry(a, a);
  fe_sub(b, x1, a);
  fe_mul(c, slope, b);
  fe_sub(c, c, y1);
  mask none = fe_is_zero(mpm); /* a factor vanishes only in its own branch, where the abscissas are equal */
  fe_cmov(px, a, ZERO, none);
  fe_cmov(py, c, ZERO, none);
}

#else
/* ---- SwiftEC on a curve y^2 = x^3 + ax + b that is 5-isogenous, then the isogeny ---- */

/* r = (n^3 + a n d^2 + b d^3) d, a square exactly if n/d is an abscissa. */
STEP void swift_rhs(fe r, const fe n, const fe d) {
  fe dd, s, t, u;
  fe_sqr(dd, d);
  fe_sqr(s, n);
  fe_mul(t, SW_A, dd);
  fe_add(s, s, t);
  fe_mul(t, s, n);
  fe_mul(s, dd, d);
  fe_mul(u, SW_B, s);
  fe_add(t, t, u);
  fe_mul(r, t, d);
}

/* r = c1 n + c0 d */
STEP void linear(fe r, const fe c1, const fe n, const fe c0, const fe d) {
  fe s;
  fe_mul(r, c1, n);
  fe_mul(s, c0, d);
  fe_add(r, r, s);
}

/* The sign of y is the top bit of the input, one of the bits that u does not use. */
STEP void swiftec(point *p, const uint8_t in[2 * L]) {
  fe u, t, uu, tt, h, x0, y0, w, x, y, z, uy, zz, y2, n1, n2, n3, g2, g3, n, d, g, r;
  fe dd, d4, k, kk, k1d, dk, m, nn, ddk, mk, a, b;
  mask sq[2];
  fe_from_bytes(u, in);
  fe_from_bytes(t, in + L);
  fe_sqr(uu, u);
  triple(h, uu);
  fe_add(h, h, SW_A4);
  linear(x0, SW_X2, uu, SW_X1, u);
  fe_add(x0, x0, SW_X0);
  fe_mul(y0, SW_Y1, u);
  fe_add(y0, y0, SW_Y0);
  fe_sqr(tt, t);
  fe_sub(w, h, tt);
  fe_add(z, h, tt);
  fe_add(t, t, t);
  fe_mul(a, t, h);
  fe_mul(b, a, y0);
  fe_mul(x, x0, w);
  fe_sub(x, x, b);
  linear(a, y0, w, x0, t);
  fe_carry(a, a);
  fe_neg(y, a);
  mask zero_y = fe_is_zero(y);
  mask zero_z = fe_is_zero(z);
  mask none = mask_or(zero_y, zero_z);
  fe_cmov(y, y, ONE, zero_y);
  fe_cmov(z, z, ONE, zero_z);
  /* three candidates, n3/zz, n2/y2 and n1/y2, of which one or all are abscissas */
  fe_mul(uy, u, y);
  fe_sqr(zz, z);
  fe_add(y2, y, y);
  fe_mul(a, u, zz);
  fe_sqr(b, y2);
  fe_add(n3, a, b);
  fe_sub(n1, x, uy);
  fe_add(a, x, uy);
  fe_carry(a, a);
  fe_neg(n2, a);
  swift_rhs(g3, n3, zz);
  swift_rhs(g2, n2, y2);
  fe_is_square2(sq, g3, g2);
  fe_cmov(n, n1, n2, sq[1]);
  fe_cmov(n, n, n3, sq[0]);
  fe_cmov(d, y2, zz, sq[0]);
  swift_rhs(g, n, d);
  pow_p1d4(r, g);
  mask sign = top_bit(in);
  fe_cneg(r, r, sign);
  /* the isogeny x + M/K + N/K^2 at x = n/d, y = r/d^2, scaled by 1/25 and 1/125 */
  fe_sqr(dd, d);
  fe_sqr(d4, dd);
  fe_mul(k1d, SW_K1, d);
  fe_add(dk, n, k1d);
  linear(k, dk, n, SW_K0, dd);
  fe_add(dk, dk, n);
  fe_carry(dk, dk);
  linear(m, SW_M1, n, SW_M0, d);
  linear(a, SW_N1, n, SW_N0, d);
  fe_mul(nn, a, d4);
  fe_sqr(kk, k);
  fe_mul(ddk, dd, k);
  fe_mul(mk, m, ddk);
  fe_mul(a, n, kk);
  fe_add(a, a, mk);
  fe_add(a, a, nn);
  fe_mul(b, d, k);
  fe_mul(x, a, b);
  fe_mul_small(x, x, 5);
  fe_add(a, mk, nn);
  fe_add(a, a, nn);
  fe_mul(b, dk, a);
  linear(a, SW_M1, k, SW_N1, dd);
  linear(g, kk, k, ddk, a);
  fe_sub(g, g, b);
  fe_mul(y, r, g);
  fe_mul(z, ddk, kk);
  fe_mul_small(z, z, 125);
  fe_cmov(p->X, x, ZERO, none);
  fe_cmov(p->Y, y, ONE, none);
  fe_cmov(p->Z, z, ZERO, none);
}
#endif
