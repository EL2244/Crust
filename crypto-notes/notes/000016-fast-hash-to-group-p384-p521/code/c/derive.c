/* DERIVE in its forms (writeup/spec.md); line numbers are those of the specification.  Included by maps.c. */

/* mag: s <= 2, t <= 3 */
STEP void mix(fe s, fe t, const uint8_t in[2 * L]) {
  fe h0, h1;
  fe_from_bytes(h0, in);
  fe_from_bytes(h1, in + L);
  fe_add(s, h0, h1);
  fe_add(t, s, h1);
}

/* w = -s^2 and its abscissa. */
STEP void first_try(fe w, fe x, fe gx, const fe s) {
  fe ss;
  fe_sqr(ss, s);
  fe_neg(w, ss);
  abscissa(x, gx, w);
}

/* Line 2 and the radicand of line 3. */
STEP void choose_element(fe r, fe w, fe x, fe gx, const fe s, const fe t, const fe ws, mask good) {
  fe wt;
  fe_sqr(wt, t);
  fe_cmov(r, t, s, good);
  fe_cmov(w, wt, ws, good);
  abscissa(x, gx, w);
}

/* Line 4: fixes the sign of y, and returns other.  mag: y <= 1 in, 2 out */
STEP mask signs(fe y, const fe s, const fe t, mask good, mask sq) {
  mask odd_t = fe_is_odd(t);
  mask odd_s = fe_is_odd(s);
  mask flip = mask_and(sq, odd_t);
  fe_cneg(y, y, flip);
  mask not_sq = mask_not(sq);
  mask second = mask_and(good, odd_s);
  mask other = mask_or(not_sq, second);
  return other;
}

/* Line 5. */
STEP void assemble(point *p, const fe r, const fe w, const fe x, const fe y, mask other) {
  fe n, nr, wr;
  other_numerator(n, w);
  fe_mul(nr, n, r);
  fe_mul(wr, w, r);
  fe_cmov(p->X, x, nr, other);
  fe_carry(p->Y, y);
  fe_cmov(p->Z, ONE, wr, other);
}

/* Form A after its two roots. */
STEP void select_root(point *p, const fe s, const fe t, const fe ws, const fe wt, const fe xs, const fe xt,
                        const fe gs, const fe gt, const fe ys, const fe yt) {
  fe r, w, x, y;
  mask good = is_root(ys, gs);
  mask sq_t = is_root(yt, gt);
  mask sq = mask_or(good, sq_t);
  fe_cmov(r, t, s, good);
  fe_cmov(w, wt, ws, good);
  fe_cmov(x, xt, xs, good);
  fe_cmov(y, yt, ys, good);
  mask other = signs(y, s, t, good, sq);
  assemble(p, r, w, x, y, other);
}

/* Form A: two roots, side by side. */
STEP void derive_a(point *p, const uint8_t in[2 * L]) {
  fe s, t, ws, wt, xs, xt, gs, gt, ys, yt;
  mix(s, t, in);
  first_try(ws, xs, gs, s);
  fe_sqr(wt, t);
  abscissa(xt, gt, wt);
  pow2_p1d4(ys, yt, gs, gt);
  select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}

/* Form A: two roots, one after the other. */
STEP void derive_a_serial(point *p, const uint8_t in[2 * L]) {
  fe s, t, ws, wt, xs, xt, gs, gt, ys, yt;
  mix(s, t, in);
  first_try(ws, xs, gs, s);
  fe_sqr(wt, t);
  abscissa(xt, gt, wt);
  pow_p1d4(ys, gs);
  pow_p1d4(yt, gt);
  select_root(p, s, t, ws, wt, xs, xt, gs, gt, ys, yt);
}

/* Form B: symbol and root. */
STEP void derive_b(point *p, const uint8_t in[2 * L]) {
  fe s, t, ws, r, w, x, gx, y;
  mix(s, t, in);
  first_try(ws, x, gx, s);
  mask good = fe_is_square(gx);
  choose_element(r, w, x, gx, s, t, ws, good);
  pow_p1d4(y, gx);
  mask sq = is_root(y, gx);
  mask other = signs(y, s, t, good, sq);
  assemble(p, r, w, x, y, other);
}

/* Form B on two inputs, with the symbols and the roots side by side. */
STEP void derive_b_x2(point *p, point *q, const uint8_t in[4 * L]) {
  fe s1, t1, ws1, r1, w1, x1, g1, y1, s2, t2, ws2, r2, w2, x2, g2, y2;
  mask good[2];
  mix(s1, t1, in);
  mix(s2, t2, in + 2 * L);
  first_try(ws1, x1, g1, s1);
  first_try(ws2, x2, g2, s2);
  fe_is_square2(good, g1, g2);
  choose_element(r1, w1, x1, g1, s1, t1, ws1, good[0]);
  choose_element(r2, w2, x2, g2, s2, t2, ws2, good[1]);
  pow2_p1d4(y1, y2, g1, g2);
  mask sq1 = is_root(y1, g1);
  mask sq2 = is_root(y2, g2);
  mask other1 = signs(y1, s1, t1, good[0], sq1);
  mask other2 = signs(y2, s2, t2, good[1], sq2);
  assemble(p, r1, w1, x1, y1, other1);
  assemble(q, r2, w2, x2, y2, other2);
}

/* (X1 - ETA j, y k) if other, else (x, y); j = 1/w and k = 1/(w r). */
STEP void assemble_affine(fe px, fe py, const fe x, const fe y, const fe j, const fe k, mask other) {
  fe u, v;
  fe_mul(u, ETA, j);
  fe_sub(u, X1, u);
  fe_mul(v, y, k);
  fe_cmov(px, x, u, other);
  fe_cmov(py, y, v, other);
}

/* For form C: ad = gx d and c = gx d^2, with 1 in the place of d = 0. */
STEP void scaled_radicand(fe d, fe ad, fe c, const fe gx) {
  nonzero(d, d);
  fe_mul(ad, gx, d);
  fe_mul(c, ad, d);
}

/* From power = c^((p - 3)/4): SQRT(gx) = (sq, y), and i = 1/d.  mag: y <= 1, i <= 2 */
STEP mask root_and_inverse(fe y, fe i, const fe d, const fe ad, const fe power) {
  fe id;
  fe_mul(y, ad, power);
  fe_mul(i, y, power);
  fe_mul(id, i, d);
  mask sq = fe_equal(id, ONE);
  mask not_sq = mask_not(sq);
  fe_cneg(i, i, not_sq);
  return sq;
}

/* The end of form C, given i = 1/r^2. */
STEP void finish_affine(fe px, fe py, const fe s, const fe t, const fe r, const fe x, fe y, const fe i, mask good, mask sq) {
  fe j, ir, k;
  fe_carry(j, i);
  fe_cneg(j, j, good);
  mask other = signs(y, s, t, good, sq);
  fe_mul(ir, i, r);
  fe_mul(k, j, ir);
  assemble_affine(px, py, x, y, j, k, other);
}

/* Form C: affine, with the inversion inside the power. */
STEP void derive_c(fe px, fe py, const uint8_t in[2 * L]) {
  fe s, t, ws, r, w, x, gx, d, ad, c, power, y, i;
  mix(s, t, in);
  first_try(ws, x, gx, s);
  mask good = fe_is_square(gx);
  choose_element(r, w, x, gx, s, t, ws, good);
  fe_carry(d, w);
  fe_cneg(d, d, good);
  scaled_radicand(d, ad, c, gx);
  pow_m3d4(power, c);
  mask sq = root_and_inverse(y, i, d, ad, power);
  finish_affine(px, py, s, t, r, x, y, i, good, sq);
}

/* Forms A and C together: affine from two powers side by side, with no symbol and no inversion. */
STEP void derive_ac(fe px, fe py, const uint8_t in[2 * L]) {
  fe s, t, ws, ds, dt, xs, xt, gs, gt, as, at, cs, ct, ps, pt, ys, yt, is, it, r, x, y, i;
  mix(s, t, in);
  fe_sqr(ds, s);
  fe_neg(ws, ds);
  abscissa(xs, gs, ws);
  fe_sqr(dt, t);
  abscissa(xt, gt, dt);
  scaled_radicand(ds, as, cs, gs);
  scaled_radicand(dt, at, ct, gt);
  pow2_m3d4(ps, pt, cs, ct);
  mask good = root_and_inverse(ys, is, ds, as, ps);
  mask sq_t = root_and_inverse(yt, it, dt, at, pt);
  mask sq = mask_or(good, sq_t);
  fe_cmov(r, t, s, good);
  fe_cmov(x, xt, xs, good);
  fe_cmov(y, yt, ys, good);
  fe_cmov(i, it, is, good);
  finish_affine(px, py, s, t, r, x, y, i, good, sq);
}

/* Form C': affine, with the symbol and an inverse from one run of division steps. */
STEP void derive_c_gcd(fe px, fe py, const uint8_t in[2 * L]) {
  fe s, t, s1, t1, st, ws, r, w, x, gx, e, d, inverse, u, v, i, y, j, k;
  mix(s, t, in);
  nonzero(s1, s);
  nonzero(t1, t);
  first_try(ws, x, gx, s);
  fe_mul(st, s1, t1);
  fe_mul(e, gx, st);
  fe_mul(d, e, st);
  mask good = fe_inv_is_square(inverse, d);
  fe_cmov(u, s1, t1, good);
  fe_mul(v, e, inverse);
  fe_mul(i, v, u);
  choose_element(r, w, x, gx, s, t, ws, good);
  pow_p1d4(y, gx);
  mask sq = is_root(y, gx);
  mask other = signs(y, s, t, good, sq);
  fe_sqr(j, i);
  fe_cneg(j, j, good);
  fe_mul(k, j, i);
  assemble_affine(px, py, x, y, j, k, other);
}

/* Form D: the abscissa only, as X/Z, from two symbols. */
STEP void derive_d(fe px, fe pz, const uint8_t in[2 * L]) {
  fe s, t, ws, wt, xs, xt, gs, gt, w, x, n;
  mask m[2];
  mix(s, t, in);
  first_try(ws, xs, gs, s);
  fe_sqr(wt, t);
  abscissa(xt, gt, wt);
  fe_is_square2(m, gs, gt);
  mask odd_s = fe_is_odd(s);
  mask not_sq = mask_not(m[1]);
  mask other = mask_select(not_sq, odd_s, m[0]);
  fe_cmov(w, wt, ws, m[0]);
  fe_cmov(x, xt, xs, m[0]);
  other_numerator(n, w);
  fe_cmov(px, x, n, other);
  fe_cmov(pz, ONE, w, other);
}
