// Chooses the parameters of the solver for general quantum attackers and evaluates the bound (floating point).
//   cc -O2 -o first first.c -lm; ./first < cells.in > choices.txt      (formats: FORMAT.txt)
// With a further field 1 in a line of cells.in, only the interval [1/4, 1] is evaluated.
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef double D;
static const D w = 1088, Y = .7, BF[6] = {1, 1.05, 1.1, 1.2, 1.3, 1.5};
static D h;

static D lgC(D n, D k) { return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / M_LN2; }

static D hplus(D P, D J) {
  D M = ceil(P * J / 8), mu = M / 256, r = floor(mu) + 1;
  while (r * log(r / mu) - r + mu < 30) r++;
  return 143 * w * M + (16 * r + 20) * 65536;
}

static void pr(long i, long j, D *x, D *y) {  // B(i, j) and B(i, j + 1)
  if (i == 1) {
    *x = j;
    *y = j + 1;
    return;
  }
  D a, b;
  pr(i / 2, j / 2, &a, &b);
  if (j % 2 == 0) {
    *x = j ? 2 * a + (i + j - 1) / 2 : 0;
    *y = a + b + (i + j) / 2;
  } else {
    *x = a + b + (i + j - 1) / 2;
    *y = 2 * b + (i + j) / 2;
  }
}

static D net(int o, D n1, D c) {
  D P = ldexp(1, o), x, y;
  pr(1L << o, (long)n1, &x, &y);
  return (o * o - o + 4) / 4. * P * (290 + 2 * w + 2 * c) + x * (290 + 2 * w + 4 * c) + (P + n1) * (7 * w + 4 * c) +
         n1 * (29 + w + c);
}

typedef struct {
  int n, o[120], b[120];
  D A[120], F[120];
} Opt;

static void opts(Opt *z, D n1, D c, D f) {
  D nt[28];
  Opt p;
  p.n = 0;
  for (int q = 0; q < 28; q++) nt[q] = net(q, n1, c);
  for (int o = 8; o < 28; o++)
    for (int i = 0; i < 6; i++) {
      D b = BF[i] * nt[o] / ldexp(1, o), a = 0;
      for (int q = 0; q <= o; q++) a = fmax(a, nt[q] - b * floor(ldexp(1, q - 1)));
      p.o[p.n] = o;
      p.b[p.n] = i;
      p.A[p.n] = 3.4 + (f + b) / h;
      p.F[p.n++] = a / 124000;
    }
  z->n = 0;
  for (int i = 0; i < p.n; i++) {
    int d = 0;
    for (int j = 0; j < p.n; j++) d |= p.A[j] <= p.A[i] && p.F[j] < p.F[i];
    if (!d) z->o[z->n] = p.o[i], z->b[z->n] = p.b[i], z->A[z->n] = p.A[i], z->F[z->n++] = p.F[i];
  }
}

static D k, tA, tB, lA, lB, m, lam, bet, lC, f1, z1, zg, N[2], R[2], T[2], X[2], A1[2], J[2], n1[2];
static int deep;

static D ff(int key, D c) {
  return key ? 2 * c * c + (J[1] * w + 8192) * c / 11 + 80 * J[1] : ceil(J[0] / c) * (1346 * ceil(c / 6) + 2 * c);
}

typedef struct {
  int ok, a[64], j1[64], d[64];
  D S[64], K[64];
  Opt o;
} Tab;

static Tab tab[2][400];

static D nu(int i) { return ceil(pow(2, i / 2.) - 1e-9); }

static D cst(int key, int c, D v) {
  D b = v * A1[key];
  if (!deep) return b;
  Tab *t = &tab[key][c];
  if (!t->ok) opts(&t->o, n1[key], c, ff(key, c)), t->ok = 1;
  for (int j = 0; j < t->o.n; j++) b = fmin(b, t->o.F[j] + v * t->o.A[j]);
  return b;
}

// schedule (a, j1, d, i): nu(a) single runs (none if a < 0), batches nu(j1), nu(j1 + d), .. below nu(i), then nu(i)
static void sched(int key, int c) {
  Tab *t = &tab[key][c];
  cst(key, c, 1);
  if (t->ok == 2) return;
  t->ok = 2;
  D cb[64];
  for (int i = 0; i < 64; i++) cb[i] = cst(key, c, nu(i));
  for (int i = 16; i < 64; i++) {
    D A = cb[i] / nu(i);
    t->S[i] = 1e300;
    for (int a = 0; a < 32; a++)
      for (int j1 = 12; j1 <= i; j1++)
        for (int d = 1; d <= 6; d++) {
          D n = nu(a), S = fmax(0, cb[0] - A) * sqrt(n - 1), pv = 1, K = n * cb[0];
          for (int j = j1;; j = j + d < i ? j + d : i) {
            S += fmax(0, cb[j] - A * pv) / (2 * sqrt(n));
            K += cb[j];
            if (j == i || S > t->S[i]) break;
            n += nu(j);
            pv = nu(j);
          }
          if (S < t->S[i]) t->S[i] = S, t->K[i] = K, t->a[i] = a, t->j1[i] = j1, t->d[i] = d;
        }
  }
}

typedef struct {
  int c, a, j1, d, i, blk, o, b, Dn, E0, nr;
  D p, M, lt, u, be, f, A, S, c0, Kp, G, la, ka, n0, e, x[400], n[400];
} Par;

static D gam(Par *q, D v, D a0) {
  D t = pow(2, q->lt), Sb = sqrt(v) * q->S;
  if (q->blk) {
    Sb = 0;
    for (int j = 0; j < q->nr; j++)
      Sb += q->x[j] * fmin(sqrt(v / q->n[j]) / 2, exp(-.492 * q->n[j] * t * t) / (.992 * q->n[j] * t));
  }
  D K = (1 - a0) * q->c0 + q->A * (v + 22.5 * q->be + 1 / 512.) / (1.984 * t) + Sb +
        (q->be + ldexp(1, -14) + t / 1024) * q->S +
        ((ldexp(1, -30) + ldexp(q->be, -22)) * t + 2 * q->blk * q->be) * q->Kp;
  return t + Y * q->u * q->f * K + q->blk * pow(2, -15.9);
}

static D K2(int key, int c, D M, D t) {
  D B = ceil((2 * k + M) / floor(k / T[key]));
  return B * cst(key, c + 11, ceil(42 * log(1024 * B) / t / t));
}

static D rnd(D x) { return ceil(x * 1000) / 1000; }

static int geom(Par *q, int key, D kap) {
  D l = key ? 0 : lA, M = key ? 0 : q->M, x = T[key] - (key ? tA : tB + 1), r = R[key] - k - l - q->c - 11;
  if (r < 0) return 0;
  q->p = x > 0 ? fmin(r, N[key] - 2 * k - M) : 0;
  if (q->p < x || 2 * k + M + q->p > N[key]) return 0;
  q->u = kap * pow(2, lgC(N[key], T[key]) - lgC(2 * k, key ? tA : tB) - lgC(q->p, x)) / (key ? 1 : M);
  q->be = pow(2, lgC(2 * k + M + q->p, T[key]) - lgC(N[key], T[key]));
  return 1;
}

static Par P0;

static D pick(Par *best, int key, D M, D kap, D v, D a0) {
  D bv = 1e300;
  Par *q = &P0;
  int st = key ? 11 : 6, tried = 0;
  for (int c = key ? 44 : 48; c < 342 && tried < 3; c += st) {
    q->c = c;
    q->M = M;
    q->blk = 0;
    q->f = 1;
    if (!geom(q, key, kap)) break;
    D t0 = -(c - 40 - key) / 2.;
    q->c = c + st;
    int last = !geom(q, key, kap) || c + st > 341;
    q->c = c;
    geom(q, key, kap);
    if (!last && t0 > log2(Y * q->u * (deep ? 12 : A1[key]) / 2) / 2 + 1.5) continue;
    tried++;
    for (int i = 0; i < (deep ? 90 : 1); i = i ? i + 1 : 16)
      for (int z = 0; z < 1 + (i > 0 && i < 64); z++) {
        D cv = cst(key, c, nu(i));
        Tab *t = &tab[key][c];
        q->A = cv / nu(i);
        q->lt = rnd(fmax(t0, log2(Y * q->u * q->A * (v + 22.5 * q->be) / 1.984) / 2));
        if (q->lt > -2) continue;
        D ta = pow(2, q->lt);
        if (nu(i) * ta * ta > 100 || (z && q->lt < -45)) continue;
        if (z) sched(key, c);
        q->i = i;
        q->a = z ? t->a[i] : -1;
        q->j1 = z ? t->j1[i] : i;
        q->d = z ? t->d[i] : 1;
        q->S = z ? t->S[i] : 0;
        q->c0 = z ? cst(key, c, 1) : cv;
        q->Kp = (z ? t->K[i] : 0) + ((128 / ta / ta + 1) / nu(i) + 1) * cv + K2(key, c, M * !key, ta);
        if (kap * q->Kp > 1 / 512.) continue;
        D g = gam(q, v, a0);
        if (g < bv) bv = g, *best = *q;
      }
    if (key && deep && bv > pow(2, -14)) {
      D Jf = floor(k / w);
      int E = 0;
      while (lgC(Jf, E + 1) + lgC(2 * k - (E + 1) * w, tA) - lgC(2 * k, tA) > -17) E++;
      q->E0 = E;
      q->Dn = fmin(floor((N[1] - 2 * k - q->p) / w), 256 - J[1]);
      D qq = pow(2, lgC(q->Dn + E, q->Dn) - lgC(Jf + q->Dn, q->Dn));
      static Opt o;
      opts(&o, k * (J[1] + q->Dn), c, ff(1, c));
      q->blk = 1;
      for (int i = 0; i < o.n; i++)
        for (D la = 1 / 32.; la < .6; la *= 2)
          for (int s = 0; s < 2; s++)
            for (D ka = 1; ka <= 16; ka *= 2)
              for (D n0 = 2; n0 <= 128; n0 *= 4)
                for (D e = 12; e <= 24; e += 4) {
                  q->la = la * (s ? 1.5 : 1);
                  q->A = (1 + q->la) * o.A[i];
                  D th = sqrt(Y * q->u * q->A * v / 1.984);
                  if (2 * th > bv) continue;
                  q->o = o.o[i];
                  q->b = o.b[i];
                  q->ka = ka;
                  q->n0 = n0;
                  q->e = e;
                  q->G = 1;
                  D rr = 30;
                  for (int it = 0; it < 2; it++) {
                    q->G = floor(
                        fmax(1, fmin(fmin(sqrt(Y * q->u * (1 - a0) * rr * o.F[i] / (th * qq)), 1 / qq), 1 << 21)));
                    q->f = 1 + q->G * qq;
                    q->lt = rnd(fmax(t0, log2(th * sqrt(q->f))));
                    D ta = pow(2, q->lt), ns = ceil(128 / ta / ta), n = n0, pv = n0;
                    q->nr = 0;
                    q->S = 0;
                    while (n < ns && q->nr < 399) {
                      D x = n >= e / ta / ta ? ns - n : fmax(ceil(ka * pow(n, .75)), floor((1 + q->la) * pv));
                      q->x[q->nr] = o.A[i] * fmax(0, x - (1 + q->la) * pv);
                      q->S += q->x[q->nr] / (2 * sqrt(n));
                      q->n[q->nr++] = n;
                      n += x;
                      pv = x;
                    }
                    rr = q->nr + 1;
                    q->c0 = o.A[i] * n0 + rr * o.F[i] / q->G;
                    D k2 = K2(1, c, 0, ta);
                    q->Kp = o.A[i] * n + k2;
                    if (it == 0 || n < ns || q->lt > -2 || kap * (rr * o.F[i] + q->G * o.A[i] * n + k2) > 1 / 512.)
                      continue;
                    D g = gam(q, v, a0);
                    if (g < bv) bv = g, *best = *q;
                  }
                }
    }
  }
  return bv;
}

static Par Q[80], B0[80], KP;
static D cnt[80];

static D eval(D lo, D hi, int show) {
  D g = pow(2, hi), Pi = deep ? pow(2, 2 * bet) * g : 3.111 * pow(2, lC) * g, kA = Pi / pow(2, X[1]),
    kB = Pi / pow(2, X[0]), n = 255 * lB, best = 1e300, bi = 0, bc[80];
  int nb = 0;
  D M0 = 0, bv = 1e300;
  for (D M = 256; M <= fmin(n, .45 * k); M += 256) {
    Par q;
    q.c = fmin(R[0] - k - lA - 11, 6 * ceil((72 - hi) / 6));
    q.M = M;
    if (!geom(&q, 0, kB)) break;
    D x = q.u * (1 + 40 * q.be);
    if (x < bv) bv = x, M0 = M;
  }
  for (int y = 0; y < 8 && best > 1e299; y++, M0 = floor(M0 * .85)) {
    D S = 0, j = 0;
    int a = 0;
    for (;;) {
      D M = fmin(M0, n - j), d;
      if (n - j > M0)
        d = n - M0 - j + 1;
      else {
        M = fmax(1, ceil(M * (hi > -3 ? .94 : .8)));
        d = n - j - M + 1;
      }
      D gv = pick(Q + a, 0, M, kB, 1, -1);
      if (gv > 1e299) break;
      int stop = 0;
      for (D x = 0; x <= d; x += fmax(1, floor(d / 64))) {
        D v = S + x * gv + 1.001 * pow(2, zg + hi - m + lgC(n + lB, j + x + lB) - lgC(n, j + x));
        if (v < best) {
          best = v;
          bi = j + x;
          nb = a + 1;
          for (int i = 0; i <= a; i++) B0[i] = Q[i], bc[i] = cnt[i];
          bc[a] = x;
        }
      }
      cnt[a++] = d;
      S += d * gv;
      j += d;
      if (stop || S > best || j >= n || a > 78) break;
    }
  }
  if (best > 1e299) return 99;
  D M = (1 + ldexp(1, -28)) * pow(2, zg + hi - m + lgC(n + lB, bi + lB) - lgC(n, bi)), M1 = M;
  if (show) printf("I %d %g %g %.0f\n", deep, lo, hi, bi);
  for (int a = nb - 1; a >= 0; a--) {
    if (bc[a] == 0) continue;
    Par *q = B0 + a;
    for (D x = bc[a]; x > 0 && M < 1; x -= 256) M += fmin(x, 256) * gam(q, 1 - M * M, -1);
    if (show) printf("S %.0f %.0f %d %.0f %.3f %d %d %d %d\n", bc[a], q->M, q->c, q->p, q->lt, q->a, q->j1, q->d, q->i);
  }
  if (M >= 1) return 99;
  D M2 = M, mid = fmin(.5, (M + fmin(.5, sqrt(g) / 2)) / 2);
  if (pick(&KP, 1, 1, kA, 1 - mid * mid, mid) > 1e299) return 99;
  D r = .0112 * gam(&KP, 1, -1);
  for (int i = 0; i < lA && M < 1; i++) M += gam(&KP, 1 - M * M, M) + r;
  Par *q = &KP;
  D v = (M + 2.01 * pow(2, z1 + hi - f1) + ldexp(g, -80) + ldexp(1, -188)) / fmin(.5, pow(2, lo / 2));
  if (show) {
    if (q->blk)
      printf("B %d %.0f %.3f %d %d %d %d %.0f %g %g %g %g\n", q->c, q->p, q->lt, q->o, q->b, q->Dn, q->E0, q->G, q->la,
             q->ka, q->n0, q->e);
    else
      printf("K %d %.0f %.3f %d %d %d %d\n", q->c, q->p, q->lt, q->a, q->j1, q->d, q->i);
    printf("R %.4f\n", v);
    if (show > 1)
      printf("# last %.4g slots %.4g key %.4g; A %.2f %.2f, lg beta %.1f %.1f f %.3f rounds %d\n", M1, M2 - M1, M - M2,
             B0[0].A, q->A, log2(B0[0].be), log2(q->be), q->f, q->nr + 1);
  }
  return v;
}

int main(void) {
  h = pow(2, 17.2);
  char l[400], nm[20];
  while (fgets(l, 400, stdin)) {
    int top = 0;
    if (sscanf(l, "%s %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %d", nm, &k, &tA,
               &tB, &lA, &lB, &m, &lam, &bet, &lC, &f1, &z1, &zg, N + 1, R + 1, T + 1, X + 1, N, R, T, X, &top) < 21)
      continue;
    for (int a = 0; a < 2; a++)
      for (int c = 0; c < 400; c++) tab[a][c].ok = 0;
    D P = ceil((k + 256 * lB) / 512);
    J[0] = ceil((k + lA) / w);
    J[1] = ceil(k / w);
    n1[0] = 512 * P * J[0] + 8448;
    n1[1] = k * J[1];
    A1[0] = 3.5 + hplus(P + 1, J[0]) / h;
    A1[1] = 3.5 + hplus(ceil(k / 512), J[1]) / h;
    printf("C %s", l);
    if (top) {
      for (deep = 1; deep >= 0; deep--) {
        D a = -3, b = 6, x0 = X[0], x1 = X[1];
        eval(-2, 0, 2);
        for (int i = 0; i < 8; i++) {
          D c = (a + b) / 2;
          X[0] = x0 - c;
          X[1] = x1 - c;
          if (eval(-2, 0, 0) > 1)
            b = c;
          else
            a = c;
        }
        X[0] = x0;
        X[1] = x1;
        printf("# room %.2f\n", a);
      }
      continue;
    }
    for (deep = 1; deep >= 0; deep--) {
      eval(-2, 0, 1);
      for (D x = -2; x > 60 - lam; x -= 2 - deep)
        if (eval(fmax(x - 2 + deep, 60 - lam), x, 1) > 90) printf("FAILED %g\n", x);
    }
    fflush(stdout);
  }
}
