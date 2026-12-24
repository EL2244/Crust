/* The fourth-root map in its forms (writeup/spec.md); line numbers are those of the specification.  Included by maps.c. */

/* Lines 1 and 2.  mag: u, v, uu, s <= 1, x <= 2 */
STEP void radicand(fe u, fe v, fe uu, fe x, fe s, const uint8_t in[2 * L]) {
  fe gx, vv;
  fe_from_bytes(u, in);
  fe_from_bytes(v, in + L);
  nonzero(v, v);
  fe_sqr(uu, u);
  abscissa(x, gx, uu);
  fe_sqr(vv, v);
  fe_mul(s, gx, vv);
}

/* The map as the specification writes it. */
STEP void fourth_root_written(point *p, const uint8_t in[2 * L]) {
  fe u, v, uu, x, s, l, ll, n, k, q, sq_, c, rho, r, rr, z, j, jj, f, m, mm, e, ee, t, a, b;
  point p1, p2;
  radicand(u, v, uu, x, s, in);
  fe_sub(l, ONE, s);
  fe_sqr(ll, l);
  fe_mul_small(t, s, 16);
  fe_add(n, ll, t);
  fe_mul(t, s, l);
  fe_mul(k, FR_K, t);
  fe_sqr(t, n);
  fe_mul(a, t, n);
  fe_mul(t, ll, l);
  fe_mul(b, k, t);
  fe_add(a, a, b);
  fe_mul(q, FR_B, a);
  /* line 4 */
  fe_mul(sq_, s, q);
  fe_mul(c, sq_, q);
  pow_m7d8(rho, c);
  fe_mul(r, rho, sq_);
  fe_sqr(rr, r);
  fe_mul(z, rr, q);
  mask sq = is_root(z, s);
  mask odd = fe_is_odd(u);
  fe_cneg(r, r, odd);
  /* line 5 */
  other_numerator(t, uu);
  fe_cmov(x, t, x, sq);
  fe_cmov(j, u, ONE, sq);
  fe_mul(f, j, v);
  fe_mul(p1.X, x, f);
  fe_carry(p1.Y, z);
  fe_sqr(jj, j);
  fe_mul(p1.Z, jj, f);
  /* line 6 */
  fe_mul_small(t, z, 4);
  fe_add(m, l, t);
  fe_cmov(m, m, ONE, sq);
  fe_cmov(k, k, ZERO, sq);
  fe_sub(t, ONE, z);
  fe_mul(a, SQRT2, t);
  fe_add(b, ONE, z);
  fe_cmov(t, a, b, sq);
  fe_mul(e, t, m);
  fe_mul(f, r, e);
  /* line 7 */
  fe_sqr(mm, m);
  fe_mul(a, n, mm);
  fe_mul(b, k, l);
  fe_add(a, a, b);
  fe_mul(p2.X, a, f);
  fe_mul(a, mm, m);
  fe_sub(p2.Y, a, k);
  fe_sqr(ee, e);
  fe_mul(a, z, ee);
  fe_mul(b, FR_BINV, a);
  fe_mul(p2.Z, b, f);
  point_add(p, &p1, &p2);
}

/* Line 3 with shared products, and q without its factor B.  mag: l <= 3, n, q <= 2, k, kl <= 1 */
STEP void second_radicand(fe l, fe n, fe k, fe kl, fe q, const fe s) {
  fe ll, t, a, b;
  fe_sub(l, ONE, s);
  fe_sqr(ll, l);
  fe_mul_small(t, s, 16);
  fe_add(n, ll, t);
  fe_sub(t, l, ll);
  fe_mul(k, t, FR_K);
  fe_mul(kl, k, l);
  fe_sqr(t, n);
  fe_mul(a, t, n);
  fe_mul(b, kl, ll);
  fe_add(q, a, b);
}

/* Line 5, with X and Z times scale; y is the ordinate times the same factor. */
STEP void first_point(point *p, const fe u, const fe uu, const fe x, const fe y, const fe scale, mask sq) {
  fe t, j, f;
  fe_cmov(j, u, ONE, sq);
  fe_mul(f, j, scale);
  other_numerator(t, uu);
  fe_cmov(t, t, x, sq);
  fe_mul(p->X, t, f);
  fe_carry(p->Y, y);
  fe_cmov(t, uu, ONE, sq);
  fe_mul(p->Z, t, f);
}

/* The same function in 31M + 9S + 6C besides the power. */
STEP void fourth_root_shared(point *p, const uint8_t in[2 * L]) {
  fe u, v, uu, x, s, l, n, k, kl, q, sq_, c, rho, r, rr, z, m, mm, e, f, ff, t, a, b;
  point p1, p2;
  radicand(u, v, uu, x, s, in);
  second_radicand(l, n, k, kl, q, s);
  fe_mul(sq_, s, q);
  fe_mul(c, sq_, q);
  pow_m7d8(rho, c);
  fe_mul(r, rho, sq_);
  fe_sqr(rr, r);
  fe_mul(z, rr, q);
  mask sq = is_root(z, s);
  mask odd = fe_is_odd(u);
  fe_cneg(r, r, odd);
  fe_cneg(z, z, FR_FLIP);
  fe_carry(z, z);
  first_point(&p1, u, uu, x, z, v, sq);
  fe_mul_small(t, z, 4);
  fe_add(m, l, t);
  fe_cmov(m, m, ONE, sq);
  fe_sqr(mm, m);
  fe_sub(a, ONE, z);
  fe_add(b, ONE, z);
  fe_cmov(t, a, b, sq);
  fe_mul(e, t, m);
  fe_mul(a, r, e);
  fe_cmov(t, FR_KM, FR_KP, sq);
  fe_mul(f, a, t);
  fe_mul(a, n, mm);
  fe_cmov(t, kl, ZERO, sq);
  fe_add(a, a, t);
  fe_mul(p2.X, a, f);
  fe_mul(a, mm, m);
  fe_cmov(t, k, ZERO, sq);
  fe_sub(p2.Y, a, t);
  fe_sqr(ff, f);
  fe_mul(a, ff, f);
  fe_mul(p2.Z, a, q);
  point_add(p, &p1, &p2);
}

/* The state of the form with the forward exponent when it reaches its power of c. */
typedef struct { fe u, v, uu, x, s, l, n, k, q, sq_, qq, c; } forward;

STEP void forward_begin(forward *f, const uint8_t in[2 * L]) {
  fe kl;
  radicand(f->u, f->v, f->uu, f->x, f->s, in);
  second_radicand(f->l, f->n, f->k, kl, f->q, f->s);
  fe_mul(f->sq_, f->s, f->q);
  fe_sqr(f->qq, f->q);
  fe_mul(f->c, f->s, f->qq);
}

/* From r = c^((p + 1)/8), which is the root of line 4 times q; z carries the same factor. */
STEP void forward_end(point *p, const forward *f, const fe root) {
  fe r, z, vq, m, mm, kq, e, g, gg, t, a, b;
  point p1, p2;
  fe_sqr(z, root);
  mask sq = is_root(z, f->c);
  mask odd = fe_is_odd(f->u);
  fe_cneg(r, root, odd);
  fe_cneg(z, z, FR_FLIP);
  fe_mul(vq, f->v, f->q);
  first_point(&p1, f->u, f->uu, f->x, z, vq, sq);
  fe_mul_small(t, z, 4);
  fe_sub(m, f->q, f->sq_);
  fe_add(m, m, t);
  fe_cmov(m, m, f->q, sq);
  fe_sqr(mm, m);
  fe_cmov(t, f->k, ZERO, sq);
  fe_mul(kq, t, f->qq);
  fe_add(t, f->sq_, z);
  triple(a, t);
  fe_mul(b, f->s, z);
  fe_add(a, a, b);
  fe_cmov(a, a, z, sq);
  fe_add(e, f->q, a);
  fe_mul(a, r, e);
  fe_cmov(t, FR_KM, FR_KP, sq);
  fe_mul(g, a, t);
  fe_mul(a, f->n, mm);
  fe_mul(b, kq, f->l);
  fe_add(a, a, b);
  fe_mul(t, a, f->q);
  fe_mul(p2.X, t, g);
  fe_mul(a, mm, m);
  fe_mul(b, kq, f->q);
  fe_sub(a, a, b);
  fe_mul(p2.Y, a, f->qq);
  fe_sqr(gg, g);
  fe_mul(p2.Z, gg, g);
  point_add(p, &p1, &p2);
}

/* The same function with the exponent (p + 1)/8, which is 2^518 on P-521: 34M + 10S + 6C. */
STEP void fourth_root_forward(point *p, const uint8_t in[2 * L]) {
  forward f;
  fe r;
  forward_begin(&f, in);
  pow_p1d8(r, f.c);
  forward_end(p, &f, r);
}

/* Two inputs, with the powers side by side. */
STEP void fourth_root_forward_x2(point *p, point *q, const uint8_t in[4 * L]) {
  forward f, g;
  fe r, s;
  forward_begin(&f, in);
  forward_begin(&g, in + 2 * L);
  pow2_p1d8(r, s, f.c, g.c);
  forward_end(p, &f, r);
  forward_end(q, &g, s);
}

/* Another function, affine, with the inversion inside the power: it gives the identity, as (0, 0), where one of two
 * denominators vanishes, and the point of the fourth-root map elsewhere; the two differ on about 6p (P-384) or
 * 4p (P-521) of the p^2 inputs.
 * Names ending in p belong to the branch where s is a square, those in m to the other. */
STEP void fourth_root_inverse_in_power(fe px, fe py, const uint8_t in[2 * L]) {
  fe u, v, uu, hv, s, ss, sss, e, ee, se, see, n, ksee, q, x, num, xs, h0p, h1p, h0m, h1m, fu, dp, dm, d1, d, qd, y, c;
  fe rho, w, r, z, sz, i, z2, a0, a1, b0, b1, zp, h, y2, u3, big, slope, j, tj, x1, t, a, b;
  fe_from_bytes(u, in);
  fe_from_bytes(v, in + L);
  nonzero(v, v);
  fe_sqr(uu, u);
  fe_sqr(a, uu);
  fe_add(a, a, FA_H1);
  fe_add(b, uu, FA_H2);
  fe_mul(t, a, b);
  fe_add(t, t, FA_H0);
  fe_mul(hv, t, v);
  fe_mul(t, hv, v);
  fe_mul(s, t, FA_ETA3);
  /* powers of s and of e = 1 - s, from two products */
  fe_sqr(ss, s);
  fe_sub(se, s, ss);
  fe_carry(se, se);
  fe_sub(e, ONE, s);
  fe_sub(ee, e, se);
  fe_carry(ee, ee);
  fe_mul(see, s, ee);
  fe_add(sss, see, s);
  fe_sub(sss, sss, se);
  fe_sub(sss, sss, se);
  fe_mul_small(t, s, 16);
  fe_add(n, ee, t);
  fe_mul(ksee, see, FR_K);
  /* q = n^3 + K s e^4 = ee (ee^2 + 48 see + 768 ss + ksee) + 4096 sss */
  fe_sqr(a, ee);
  fe_add(a, a, ksee);
  fe_mul_small(t, ss, 256);
  fe_sub(big, a, t);
  triple(b, t);
  fe_add(a, a, b);
  fe_mul_small(t, see, 48);
  fe_add(a, a, t);
  fe_mul(q, ee, a);
  fe_mul_small(t, sss, 4096);
  fe_add(q, q, t);
  /* the denominator of the first branch */
  fe_add(x, uu, FA_X0);
  fe_mul(xs, x, s);
  fe_mul(a, n, FA_W2);
  fe_mul_small(t, xs, 8);
  fe_sub(h0p, a, t);
  fe_add(t, x, xs);
  fe_mul_small(t, t, 4);
  fe_neg(h1p, t);
  fe_sqr(a, h0p);
  fe_sqr(t, h1p);
  fe_mul(b, s, t);
  fe_sub(a, a, b);
  fe_mul(dp, e, a);
  /* the denominator of the second branch */
  fe_mul(num, uu, FA_X1);
  fe_sub(num, num, FA_ETA);
  fe_cneg(fu, uu, FR_FLIP);
  fe_add(t, sss, s);
  fe_mul_small(a, t, 48);
  fe_mul_small(t, ss, 160);
  fe_add(t, a, t);
  fe_mul(a, num, t);
  fe_mul(b, fu, big);
  fe_add(h0m, a, b);
  fe_mul(a, fu, n);
  fe_mul(b, num, ee);
  fe_sub(a, a, b);
  fe_mul_small(h1m, a, 8);
  fe_sqr(a, h0m);
  fe_sqr(t, h1m);
  fe_mul(b, see, t);
  fe_add(a, a, b);
  fe_add(t, ss, s);
  fe_mul_small(t, t, 15);
  fe_add(t, t, sss);
  fe_add(t, t, ONE);
  fe_mul(b, u, t);
  fe_mul(dm, a, b);
  /* the power; d^4 is an eighth power, which leaves the root as it is */
  fe_mul(d1, dp, dm);
  fe_sqr(d, d1);
  fe_mul(qd, q, d);
  fe_sqr(t, d);
  fe_mul(a, t, s);
  fe_mul(y, a, qd);
  fe_mul(c, y, qd);
  pow_m7d8(rho, c);
  fe_mul(w, rho, y);
  fe_mul(r, w, q);
  fe_mul(z, r, w);
  mask sq = is_root(z, s);
  fe_cneg(z, z, FR_FLIP);
  fe_carry(z, z);
  fe_sqr(t, qd);
  fe_mul(a, rho, t);
  fe_mul(b, a, w);
  fe_mul(i, b, d1);
  mask odd = fe_is_odd(u);
  fe_cneg(r, r, odd);
  /* the terms of the branch taken */
  fe_mul(sz, s, z);
  fe_sub(t, sz, s);
  triple(t, t);
  fe_sub(t, t, ss);
  fe_cmov(t, t, s, sq);
  fe_add(z2, z, t);
  triple(t, s);
  fe_cmov(t, t, ZERO, sq);
  fe_add(a0, ONE, t);
  triple(t, z);
  fe_add(t, t, sz);
  fe_carry(t, t);
  fe_cmov(a1, t, z, sq);
  fe_cmov(b0, h0m, h0p, sq);
  fe_sub(t, z, sz);
  fe_cmov(t, t, z, sq);
  fe_cmov(a, h1m, h1p, sq);
  fe_mul(b1, t, a);
  fe_add(h, b0, b1);
  fe_add(zp, a0, a1);
  fe_add(zp, zp, zp);
  fe_cmov(t, dp, dm, sq);
  fe_mul(a, i, t);
  fe_cmov(t, FA_IM, FA_IP, sq);
  fe_mul(b, a, t);
  fe_sub(a0, a0, a1);
  fe_sub(b0, b0, b1);
  fe_mul(t, a0, b0);
  fe_mul(i, b, t);
  /* y2 = r, or r (e^3 - 48 se - K se + 4 z (3 ee - 16 s)) */
  fe_mul_small(t, ee, 12);
  fe_mul_small(a, s, 64);
  fe_sub(t, t, a);
  fe_mul(b, z, t);
  fe_add(b, b, ee);
  fe_sub(b, b, see);
  fe_mul_small(t, se, 48);
  fe_sub(b, b, t);
  fe_mul(t, se, FR_K);
  fe_sub(b, b, t);
  fe_cmov(b, b, ONE, sq);
  fe_mul(y2, r, b);
  /* the chord */
  fe_cmov(num, num, x, sq);
  fe_mul(t, u, uu);
  fe_cmov(u3, t, FA_W3, sq);
  fe_mul(t, z2, zp);
  fe_add(t, t, t);
  fe_add(a, t, t);
  fe_cmov(q, a, t, sq);
  fe_mul(a, hv, zp);
  fe_mul(b, a, q);
  fe_cmov(t, FA_MM, FA_MP, sq);
  fe_mul(big, b, t);
  fe_mul(a, y2, u3);
  fe_sub(a, a, big);
  fe_mul(slope, a, i);
  fe_mul(j, h, i);
  fe_sqr(t, j);
  fe_mul(tj, z, t);
  fe_mul(a, num, q);
  fe_mul(x1, a, tj);
  fe_sqr(a, slope);
  fe_mul(b, h, tj);
  fe_sub(a, a, b);
  fe_sub(a, a, x1);
  fe_sub(a, a, x1);
  fe_carry(px, a);
  fe_sub(t, x1, px);
  fe_mul(a, slope, t);
  fe_mul(t, tj, j);
  fe_mul(b, big, t);
  fe_sub(py, a, b);
}
