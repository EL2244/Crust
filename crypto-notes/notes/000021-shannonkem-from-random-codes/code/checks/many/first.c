// Chooses the parameters of the solvers for many ciphertexts and evaluates the bounds (floating point).
//   cc -O2 -o first first.c -lm; ./first < cells.in > choices.txt      (formats: FORMAT.txt)
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
typedef double D;
static const D w = 1088, Y = .7, BF[6] = {1, 1.05, 1.1, 1.2, 1.3, 1.5}, SG[3] = {8000, 16000, 32000};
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

static D k, tA, tB, lA, lB, m, lam, bet, lC, f1, zF, zZ, zY, dq, lB0, N[2], R[2], T[2], X[2], HP[2], J[2], n1[2], U, JT,
    JP, JA, J0[3], Jf, Dn, np;
static int deep, rw, mu, lb, st;
static D ad,
    low;  // index 0: slots, 1: key; mu: several keys; lb: labels; st: steps down to the level of the claim gamma + ad
// the costs of runs, in units of kappa_0 = PI gamma / Xi; for small depth with shared look-ups they include the ratio
// of the two values of Pi
static D star(D A, D y);

static D A0c(void) { return lb ? 5.7 + 2 * mu : 3.4 + mu; }

static D A1c(void) { return lb ? 5.9 + 2 * mu : 3.5 + mu; }

static D lay(int key, D c) { return 100 * lb + (key ? 14207 + 6 * c + (J[1] + 34) * c / 11 : 14449 + 6 * c); }

static int nsig(void) { return deep ? (rw ? 3 : 1) : rw; }

static D sigma(int q) { return rw ? deep ? SG[q] : 194 : 124000; }

static D rel(D L) { return 4.004 * (1 + L / 194) / (12.45 + 1.96 * lb + 4 * mu); }

static D shA(D A, D sg, D L) { return !rw ? A : deep ? star(A, (sg + L + 194) / h) : A * rel(L); }

static D sgA(D A, D sg, D L) { return sg ? shA(A, sg, L) : rw && deep ? star(A, (602 + 96 * lb + 194 * mu) / h) : A; }

static D shF(D a, D sg, D L) {
  return !rw ? a / 124000 : deep ? 1.001 * a / sg : 1.001 * a * pow(2, lC - 2 * bet) / 194 * rel(L);
}

static D PI(void) {
  return deep ? (rw ? 4 : 1) * pow(2, 2 * bet) : (rw ? 12.45 + 1.96 * lb + 4 * mu : 3.111 + .49 * lb + mu) * pow(2, lC);
}

static D lowest(void) { return floor(log2(ldexp(1, 60) + (U - 1) * pow(2, lB0))) - lam; }

static D smalllow(void) { return floor(2 * (bet + 40 - lC)); }

static D star(D A, D y) {
  D th = fmin(1, fmax(0, (A - 2 + y) / (2 * (A - 1) * (1 - y))));
  return fmax((1 - th * (1 - y)) * (1 + th * (A - 1)), A * fmax(.25, y));
}

static D ff(int key, D c) {
  return key ? 2 * c * c + (J[1] * w + 8192) * c / 11 + 80 * J[1] : ceil(J[0] / c) * (1346 * ceil(c / 6) + 2 * c);
}

typedef struct {
  int n, o[120], b[120];
  D B[120], a[120];
} Opt;  // pairs (omega, b_n) with a_n

static void opts(Opt *z, D e, D c) {
  D nt[28];
  static Opt p;
  p.n = 0;
  for (int q = 0; q < 28; q++) nt[q] = net(q, e, c);
  for (int o = 8; o < 28; o++)
    for (int i = 0; i < 6; i++) {
      D b = BF[i] * nt[o] / ldexp(1, o), a = 0;
      for (int q = 0; q <= o; q++) a = fmax(a, nt[q] - b * floor(ldexp(1, q - 1)));
      p.o[p.n] = o;
      p.b[p.n] = i;
      p.B[p.n] = b;
      p.a[p.n++] = a;
    }
  z->n = 0;
  for (int i = 0; i < p.n; i++) {
    int d = 0;
    for (int j = 0; j < p.n; j++) d |= p.B[j] <= p.B[i] && p.a[j] < p.a[i];
    if (!d) z->o[z->n] = p.o[i], z->b[z->n] = p.b[i], z->B[z->n] = p.B[i], z->a[z->n++] = p.a[i];
  }
}

static Opt OP[2][400];
static int opk[2][400];

static Opt *op(int key, int c) {
  if (!opk[key][c]) opts(&OP[key][c], n1[key], c), opk[key][c] = 1;
  return &OP[key][c];
}

// costs in units of kappa_0; cm = c' fixes the depth; sg = 0: single runs only
static D cA(int key, D cb, D b, D sg, D cm) { return shA(A0c() + (ff(key, cb) + b) / h, sg, lay(key, cm)); }

static D c1(int key, D sg, D cm) { return sgA(A1c() + HP[key] / h, sg, lay(key, cm)); }

static D cst(int key, int cb, D v, D sg, D cm, D *F, D *A) {
  D b = v * c1(key, sg, cm);
  if (F) *F = 0, *A = b / v;
  if (!sg) return b;
  Opt *o = op(key, cb);
  for (int j = 0; j < o->n; j++) {
    D f = shF(o->a[j], sg, lay(key, cm)), a = cA(key, cb, o->B[j], sg, cm);
    if (f + v * a < b) {
      b = f + v * a;
      if (F) *F = f, *A = a;
    }
  }
  return b;
}

static D nu(int i) { return ceil(pow(2, i / 2.) - 1e-9); }

typedef struct {
  int c, a, j1, d, i;
  D sg, A, c0, S, chi, Fs, As, K;
} Sch;

typedef struct {
  int ok;
  Sch s[64];
} Tab;

static Tab tab[2][2][4][2][3][36];

static Tab *sched(int key, int c, int q) {
  Tab *t = &tab[deep][rw][mu + 2 * lb][key][q][c / 11];
  if (t->ok) return t;
  t->ok = 1;
  D sg = sigma(q), cb[64], Fs, As;
  for (int i = 0; i < 64; i++) cb[i] = cst(key, c, nu(i), sg, c + 11, 0, 0);
  cst(key, c + 11, ldexp(1, 36), sg, c + 11, &Fs, &As);
  for (int i = 30; i < 64; i += 2) {
    D A = cb[i] / nu(i);
    Sch *s = t->s + i;
    s->S = 1e300;
    for (int a = 8; a < 32; a += 2)
      for (int j1 = 16; j1 <= i && j1 < 44; j1 += 2)
        for (int d = 1; d <= 3; d++) {
          D n = nu(a), x = fmax(0, cb[0] - A), S = x * sqrt(n - 1), ch = x * (n - 1), pv = 1, K = n * cb[0];
          for (int j = j1;; j = j + d < i ? j + d : i) {
            x = fmax(0, cb[j] - A * pv);
            S += x / (2 * sqrt(n));
            ch += x;
            K += cb[j];
            if (j == i || S > s->S) break;
            n += nu(j);
            pv = nu(j);
          }
          if (S < s->S) *s = (Sch){c, a, j1, d, i, sg, A, cb[0], S, ch, Fs, As, K};
        }
  }
  return t;
}

// one hybrid step for an event: th^ = e1 x + e2 x^2 + e3 x^3 and 0.7 u c_0 = e0 x^2 for x = M^(-1/2)
typedef struct {
  Sch s;
  D M, e0, e1, e2, e3;
} Ev;

static int ev(Ev *e, int key, D kap) {
  kap = fmax(kap, ldexp(1, -390));
  Sch *s = &e->s;
  D M1 = key ? 0 : e->M, t = T[key], B = ceil((2 * k + M1) / floor(k / t)),
    pc = pow(2, lgC(2 * k + M1, t) - lgC(N[key], t)), u = kap * pow(2, lgC(N[key], t) - lgC(2 * k, key ? tA : tB)),
    La = 128 * s->A + 42 * B * log(1024 * B) * s->As, e2 = ldexp(1, -30) + ldexp(pc, -21),
    A = s->A * (1 + 22.5 * pc + pow(2, -9.5)) / 1.984 + e2 * La, Xx = s->c0 + s->chi + B * (s->Fs + s->As) + s->A,
    q = fmax(Y * u * A, e->M * ldexp(1, 41 + key - s->c));
  e->e1 = sqrt(q);
  e->e2 = Y / 2 * u * ((1 + pc + ldexp(1, -14)) * s->S + s->c0);
  e->e3 = Y / 2 * u * e2 * Xx * e->e1;
  e->e0 = Y * u * s->c0;
  return kap * (Xx + 2 * La * e->M / q) <= 1 / 512. && q < 1;
}

static D PS[7][32000];  // PS[e][n] = sum of x^(-e/2), x <= n

static D sm(D M, int e, D a, D b) {
  D z = fmax(a, fmin(b, np - M));
  return (z - a) * pow(M, -e / 2.) + PS[e][(long)(np - z)] - PS[e][(long)(np - b)];
}  // over the steps a <= j < b

typedef struct {
  D th, sq, c;
} Sum;

static Sum sums(Ev *e, int key, D a, D b) {
  D p[7];
  for (int i = 1; i < 7; i++) p[i] = key ? lA : sm(e->M, i, a, b);
  return (Sum){e->e1 * p[1] + e->e2 * p[2] + e->e3 * p[3],
               e->e1 * e->e1 * p[2] + 2 * e->e1 * e->e2 * p[3] + (e->e2 * e->e2 + 2 * e->e1 * e->e3) * p[4] +
                   2 * e->e2 * e->e3 * p[5] + e->e3 * e->e3 * p[6],
               e->e0 * p[2]};
}

static D sqr(D x) { return x * x; }

static D cmax(int key) { return 11 * floor(fmin(385, R[key] - k - (key ? 0 : lA) - 11) / 11); }

// parameters for the interval [lo, hi]: the least sum of th^ over the steps below b
static D obj(Ev *e, int key, D b, D a0, D kap) {
  Sum s = sums(e, key, 0, b);
  return (s.th + (a0 >= 0 ? sqrt(a0 * kap + s.c) : 0)) / sqrt(kap);
}

static int pickE(Ev *best, int key, D klo, D khi, D b, D a0) {
  D bv = 1e300;
  Ev e;
  D u1 = klo * pow(2, lgC(N[key], T[key]) - lgC(2 * k, key ? tA : tB));
  for (D M = key ? 1 : 2048; M <= (key ? 1 : fmin(fmin(np, .45 * k), N[0] - 2 * k)); M += 1024) {
    e.M = M;
    int c = fmax(44, fmin(cmax(key), 11 * ceil((41 + key - log2(.5 * u1 / M)) / 11)));
    for (int z = -1; z < nsig(); z++)
      for (int i = 30; i < (z < 0 ? 31 : 64); i += 2)
        for (int cc = c; cc >= c - 11 && cc >= 44; cc -= 11) {
          if (z < 0) {
            D a = c1(key, 0, 0);
            e.s = (Sch){cmax(key), -1, 0, 1, 0, 0, a, a, 0, 0, 0, a, 0};
          } else
            e.s = sched(key, cc, z)->s[i];
          if (!ev(&e, key, klo)) continue;
          D v = obj(&e, key, b, a0, klo);
          if (!ev(&e, key, khi)) continue;
          v = fmax(v, obj(&e, key, b, a0, khi));
          if (v < bv) bv = v, *best = e;
        }
  }
  return bv < 1e299;
}

// key steps with layouts, as in ../rewind/first.c
static D piA, BA;
static int ok;

static void AF(D e, D c, int o, int i, D sg, D cm, D *A, D *F) {
  D b = BF[i] * net(o, e, c) / ldexp(1, o), a = 0;
  for (int q = 0; q <= o; q++) a = fmax(a, net(q, e, c) - b * floor(ldexp(1, q - 1)));
  *A = cA(1, c, b, sg, cm);
  *F = shF(a, sg, lay(1, cm));
}

static D one(D kap, D A, D al, D t, D c) {
  if (al + t >= 1) return 0;
  D z = al + t, K = A * (ceil(128 * z / t / t) + BA * ceil(42 * log(1024 * BA) * z / t / t));
  if (kap * K > 1 / 512. || pow(2, 41 - c) * z > t * t) ok = 0;
  return Y * kap / piA *
         (A + A * (al + .004 * t + (22.5 * piA + pow(2, -9.5)) * z) / (1.984 * t) +
          (ldexp(1, -30) + ldexp(piA, -21)) * t * K);
}

typedef struct {
  int c, o, b, E0, lG, y4;
  D sg, y1, y2, y3;
} Par;

static D blocks(Par *p, D kap, D al) {
  D A0, F, A2, F2, As = c1(1, 0, 0);
  AF(k * (J[1] + Dn), p->c, p->o, p->b, p->sg, p->c + 11, &A0, &F);
  AF(k * J[1], p->c + 11, p->o, p->b, p->sg, p->c + 11, &A2, &F2);
  D G = ldexp(1, p->lG), f = 1 + G * pow(2, lgC(Dn + p->E0, Dn) - lgC(Jf + Dn, Dn)),
    Pn = fmin(1, pow(2, lgC(Jf, p->E0 + 1) + lgC(2 * k - (p->E0 + 1) * w, tA) - lgC(2 * k, tA))), A = (1 + p->y1) * A0,
    u = kap / piA, th = sqrt(Y * u * f * A / 1.984);
  ok = 1;
  for (int l = 0; l < lA; l++) {
    D t = fmax(th * sqrt(al), th * th), z = al + t, a1 = al + .004 * t, ns = ceil(128 * z / t / t), n = 1, pv = 1,
      S = 0, Sb = 0, r = 1;
    if (z >= 1) return 9;
    while (n < ns) {
      D x = n >= p->y3 * z / t / t ? ns - n : fmax(ceil(p->y2 * pow(fmax(1, n * z), .75) / z), floor((1 + p->y1) * pv)),
        ch = A0 * fmax(0, x - (1 + p->y1) * pv);
      S += ch * fmin(z, sqrt(z / n) / 2);
      Sb += ch * fmin(fmin(a1, sqrt(a1 / n) / 2), 2 * z * exp(-.492 * n * t * t / z) / (.992 * n * t));
      n += x;
      pv = x;
      r++;
    }
    D K = A0 * n + BA * (F2 + A2 * ceil(42 * log(1024 * BA) * z / t / t));
    if (kap * (r * F + G * K) > 1 / 512. || pow(2, 41 - p->c) * z > t * t) return 9;
    D t2 = fmin(1, ldexp(z, p->y4));
    al += t +
          Y * u * f *
              (A0 + r * F / G + A * (a1 + (22.5 * piA + pow(2, -9.5)) * z) / (1.984 * t) + Sb +
               (piA + ldexp(1, -14)) * S + (ldexp(1, -30) + ldexp(piA, -21)) * t * K) +
          Pn * t2 + one(kap, As, al, t2, p->c);
  }
  return ok ? al : 9;
}

static Par P0[2];
static int fresh;

static D both(Par *p, D k0, D a0, D k1, D a1) { return fmax(blocks(p, k0, a0) / k0, blocks(p, k1, a1) / k1) * k1; }

static D choose(Par *r, D k0, D a0, D k1, D a1) {
  D best = 1e300, cm = cmax(1);
  for (int z = 0; z < 2; z++) {
    Par q = P0[z], c;
    q.c = fmin(cm, 11 * ceil((42 - log2(Y * k0 / piA * 3 / 1.984)) / 11));
    D v = both(&q, k0, a0, k1, a1);
    {
      Par b = q;
      for (int E = fresh ? 4 : q.E0; E < (fresh ? Jf : fmin(Jf, q.E0 + 4)); E++)
        for (int G = 12; G < 31; G += 2) {
          c = b;
          c.E0 = E;
          c.lG = G;
          D x = both(&c, k0, a0, k1, a1);
          if (x < v) v = x, q = c;
        }
    }
    for (int it = 0, ch = 1; ch && it < 6; it++) {
      ch = 0;
      for (int a = 0; a < 10; a++)
        for (int s = -1; s < 2; s += 2) {
          c = q;
          D e = s > 0 ? 1.5 : 1 / 1.5;
          if (a == 0) c.o += s;
          if (a == 1) c.b += s;
          if (a == 2) c.E0 += s;
          if (a == 3) c.lG += s;
          if (a == 4) c.y4 += s;
          if (a == 5) c.sg = round(c.sg * e / 1000) * 1000;
          if (a == 6) c.y1 = round(c.y1 * e * 256) / 256;
          if (a == 7) c.y2 = round(c.y2 * e * 64) / 64;
          if (a == 8) c.y3 += 2 * s;
          if (a == 9) c.c += 11 * s;
          if (c.o < 8 || c.o > 27 || c.b < 0 || c.b > 5 || c.E0 >= Jf || c.lG > 30 || c.sg < 4000 || c.sg > 124000 ||
              (!deep && a == 5) || c.y1 < 1 / 16. || c.y2 < 1 / 8. || c.c > cm || c.c < 44 || c.y3 < 4)
            continue;
          D x = both(&c, k0, a0, k1, a1);
          if (x < v * .998) v = x, q = c, ch = 1;
        }
    }
    P0[z] = q;
    if (v < best) best = v, *r = q;
  }
  fresh = 0;
  return best;
}

// key steps for one key and forward runs, as in ../longer/first.c with p = 0
typedef struct {
  int c, a, j1, d, i, blk, o, b, Dn, E0, nr;
  D lt, u, f, A, S, c0, Kp, G, la, ka, n0, e, x[400], n[400];
} Sg;

static D gam(Sg *q, D v, D a0) {
  D t = pow(2, q->lt), Sb = sqrt(v) * q->S;
  if (q->blk) {
    Sb = 0;
    for (int j = 0; j < q->nr; j++)
      Sb += q->x[j] * fmin(sqrt(v / q->n[j]) / 2, exp(-.492 * q->n[j] * t * t) / (.992 * q->n[j] * t));
  }
  D K = (1 - a0) * q->c0 + q->A * (v + 22.5 * piA + 1 / 512.) / (1.984 * t) + Sb +
        (piA + ldexp(1, -14) + t / 1024) * q->S + ((ldexp(1, -30) + ldexp(piA, -22)) * t + 2 * q->blk * piA) * q->Kp;
  return t + Y * q->u * q->f * K + q->blk * pow(2, -15.9);
}

static D K2(int c, D t) {
  return BA * cst(1, c + 11, ceil(42 * log(1024 * BA) / t / t), nsig() ? sigma(0) : 0, c + 11, 0, 0);
}

static D rnd(D x) { return ceil(x * 1000) / 1000; }

static Sg S0;

static D pick(Sg *best, D kap, D v, D a0) {
  D bv = 1e300, sg = nsig() ? sigma(0) : 0;
  Sg *q = &S0;
  int tried = 0;
  q->u = kap / piA;
  for (int c = 44; c <= cmax(1) && tried < 2; c += 11) {
    q->c = c;
    q->blk = 0;
    q->f = 1;
    D t0 = -(c - 41) / 2.;
    if (c < cmax(1) && t0 > log2(Y * q->u * (sg ? 12 : c1(1, 0, 0)) / 2) / 2 + 1.5) continue;
    tried++;
    for (int i = 0; i < (sg ? 64 : 1); i = i ? i + 2 : 30)
      for (int z = 0; z < 1 + (i > 0); z++) {
        D cv = cst(1, c, nu(i), sg, c + 11, 0, 0);
        q->A = cv / nu(i);
        q->lt = rnd(fmax(t0, log2(Y * q->u * q->A * (v + 22.5 * piA) / 1.984) / 2));
        if (q->lt > -2) continue;
        D ta = pow(2, q->lt);
        if (nu(i) * ta * ta > 100 || (z && q->lt < -45)) continue;
        Sch *s = z ? sched(1, c, 0)->s + i : 0;
        q->i = i;
        q->a = z ? s->a : -1;
        q->j1 = z ? s->j1 : i;
        q->d = z ? s->d : 1;
        q->S = z ? s->S : 0;
        q->c0 = z ? s->c0 : cv;
        q->Kp = (z ? s->K : 0) + ((128 / ta / ta + 1) / nu(i) + 1) * cv + K2(c, ta);
        if (kap * q->Kp > 1 / 512.) continue;
        D g = gam(q, v, a0);
        if (g < bv) bv = g, *best = *q;
      }
    if (deep && bv > pow(2, -13)) {
      int E = 0;
      while (lgC(Jf, E + 1) + lgC(2 * k - (E + 1) * w, tA) - lgC(2 * k, tA) > -17) E++;
      q->E0 = E;
      q->Dn = Dn;
      D qq = pow(2, lgC(Dn + E, Dn) - lgC(Jf + Dn, Dn));
      static Opt o;
      opts(&o, k * (J[1] + Dn), c);
      q->blk = 1;
      for (int i = 0; i < o.n; i++)
        for (D la = 1 / 16.; la < .6; la *= 2)
          for (int s = 0; s < 2; s++)
            for (D ka = 1; ka <= 16; ka *= 2)
              for (D n0 = 2; n0 <= 128; n0 *= 4)
                for (D e = 12; e <= 20; e += 8) {
                  D oA = cA(1, c, o.B[i], sg, c + 11), oF = shF(o.a[i], sg, 0);
                  q->la = la * (s ? 1.5 : 1);
                  q->A = (1 + q->la) * oA;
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
                    q->G = floor(fmax(1, fmin(fmin(sqrt(Y * q->u * (1 - a0) * rr * oF / (th * qq)), 1 / qq), 1 << 21)));
                    q->f = 1 + q->G * qq;
                    q->lt = rnd(fmax(t0, log2(th * sqrt(q->f))));
                    D ta = pow(2, q->lt), ns = ceil(128 / ta / ta), n = n0, pv = n0;
                    q->nr = 0;
                    q->S = 0;
                    while (n < ns && q->nr < 399) {
                      D x = n >= e / ta / ta ? ns - n : fmax(ceil(ka * pow(n, .75)), floor((1 + q->la) * pv));
                      q->x[q->nr] = oA * fmax(0, x - (1 + q->la) * pv);
                      q->S += q->x[q->nr] / (2 * sqrt(n));
                      q->n[q->nr++] = n;
                      n += x;
                      pv = x;
                    }
                    rr = q->nr + 1;
                    q->c0 = oA * n0 + rr * oF / q->G;
                    D k2 = K2(c, ta);
                    q->Kp = oA * n + k2;
                    if (it == 0 || n < ns || q->lt > -2 || kap * (rr * oF + q->G * oA * n + k2) > 1 / 512.) continue;
                    D g = gam(q, v, a0);
                    if (g < bv) bv = g, *best = *q;
                  }
                }
    }
  }
  return bv;
}

static D pi_(D i) { return (1 + ldexp(1, -28)) * pow(2, -m + lgC(np + lB, i + lB) - lgC(np, i)); }

static Ev EB, EA;
static Par PB;
static Sg KS;
static int kind, okA;
static D I0, dbg[8];  // kind of the key steps: 0 events, 1 layouts (rewinding), 2 step bounds (forward)

// the term for guessing, and the bounds on the advantage
static D psi(D a, D b, D y, D z) { return 2 * b + z + 4 * a * sqrt(y + 2 * b + z) + 4 * a * a; }

static D chi(D xp, D a, D b) {
  D x = 1;
  if (lb) return 1.01 * sqr(sqrt(1 + b) + a);
  for (int i = 0; i < 40 && x < 2 * JT; i++) {
    D y = 1.001 * (xp * x + sqr(sqrt(1 + b) + a) + sqr(sqrt(1 + (JP > 1 ? psi(a, b, JP - 1, xp * x) : 0) + b) + a));
    if (y <= x) return x;
    x = 1.01 * y;
  }
  return 1e300;
}

static D slotpart(D g) {
  D nr = floor(g * pow(2, lam - dq));
  JT = fmin(J0[0], U * nr);
  JP = fmin(J0[1], nr);
  JA = fmin(J0[2], JT);  // at most nr ciphertexts are issued
  D kB = PI() / pow(2, X[0]) * g, kA = PI() / pow(2, X[1]) * g;
  if (!ev(&EB, 0, kB)) return 1e300;
  Sum B = sums(&EB, 0, 0, I0), C = sums(&EB, 0, I0, np);
  int e = okA && ev(&EA, 1, kA);
  g = ldexp(g, -64 * st);
  D aA = 0, bA = 0, x = 1.001 * JT, xi = (pow(2, zZ) + sqrt(JP) * pow(2, zY)) * g, aB = sqrt(JT) * B.th,
    bB = ldexp(g, -70) + 3 * JT * B.sq;
  if (U > 1 && e) {
    Sum A = sums(&EA, 1, 0, 0);
    aA = sqrt(JA) * A.th / .9;
    bA = ldexp(g, -60) +
         JA * (ldexp(1, m < 200   ? -190
                        : m < 250 ? -253
                                  : -318) +
               ldexp(1, -279)) +
         JA * (3 * A.sq + A.c) / .81;
  }
  if (JT > 1 && (e || U == 1))
    x = fmin(x, 1.001 * sqr(sqrt(chi(xi * pi_(np), aA + aB + sqrt(JT) * C.th, bA + bB + JT * (3 * C.sq + B.c + C.c)) +
                                 3 * JT * C.sq) +
                            sqrt(JT) * C.th));
  dbg[0] = x;
  if (rw || lb) return dbg[2] = sqr(sqrt((dbg[1] = pow(2, zF) * g * pi_(I0) * x) + bB) + aB);
  if (U > 1 && !e) return 1e300;
  D z = dbg[1] = pi_(I0) * fmin(JT * pow(2, zZ) * g, xi * x), a = aA + aB, b = bA + bB + JT * B.c, lo = 0,
    hi = psi(a, b, JP / 2, z);
  if (hi > 1) {
    if (psi(a, b, (JP - 1) / 2, z) > 1) return hi;
    hi = 1;
  }
  for (int i = 0; i < 12; i++) {
    D c = (lo + hi) / 2;
    if (c >= psi(a, b, (JP - c) / 2, z))
      hi = c;
    else
      lo = c;
  }
  return dbg[2] = hi;
}

static D keypart(D g, D a) {
  D kA = PI() / pow(2, X[1]) * g;
  if (kind == 1) return JA * blocks(&PB, kA, a / JA);
  if (!okA || !ev(&EA, 1, kA)) return 1e300;
  D t = EA.e1 + EA.e2 + EA.e3;
  a /= JA;
  for (int l = 0; l < lA; l++) a += 2 * t * sqrt(a) + 2 * t * t + EA.e0;
  return JA * a;
}

static D Qb(D g) { return fmax(1, (deep ? pow(2, bet) * sqrt(g) : pow(2, lC - 40) * g) / h); }

static D alarm_(D g, D P) {
  if (!lb) return P;
  D r = fmin(ldexp(1, 65), g * pow(2, lam - dq)),
    e = JT * fmin(JT, r) * ldexp(1, -256) + r * pow(2, 1 - m) + JT * (ldexp(g, 270 - 64 * st) + JT) * ldexp(1, -319);
  P += (1.01 * pow(2, zF - m) + ldexp(1, -80)) * ldexp(g, -64 * st);  // the further terms for runs with labels
  return e + (rw ? (1 + log(4 * Qb(g)) / 2) * P : (log(Qb(g)) + 2.36) * sqrt(P) + 3.71 * P);
}

static D total(D g) {
  D a = slotpart(g), fl = (2.01 * pow(2, zF - f1) + ldexp(1, -40)) * ldexp(g, -64 * st);
  if (a > 1e200) return 99;
  if (lb) a = alarm_(g, kind == 2 ? a : 1.0103 * keypart(g, a));
  if (rw) return lb ? a + fl : 1.0103 * (1 + log(4 * Qb(g)) / 2) * (dbg[3] = keypart(g, a)) + fl;
  if (kind == 2) {
    D r = .0112 * gam(&KS, 1, -1);
    for (int i = 0; i < lA && a < 1; i++) a += gam(&KS, 1 - a * a, a) + r;
  }
  dbg[3] = a;
  return a + fl + ldexp(1, -188);
}

static void show(char c, Ev *e) {
  printf("%c %.0f %d %.0f %d %d %d %d\n", c, e->M, e->s.c, e->s.sg, e->s.a, e->s.j1, e->s.d, e->s.i);
}

static D block(D lo, D hi, int pr_) {
  D kB = PI() / pow(2, X[0]), kA = PI() / pow(2, X[1]), nn = st && lo < low + 8 ? 16 : 1,
    g0 = pow(2, rw ? lo : fmin(hi, hi || st ? lo + 1 / nn : 0)), g1 = pow(2, hi);
  if (!pickE(&EB, 0, kB * g0, kB * g1, floor((st ? .6 : .9) * np), -1)) return 99;
  okA = pickE(&EA, 1, kA * g0, kA * g1, 0, -1);
  D bv = 1e300;
  for (D i = np; i > .3 * np; i -= (np - i < 64 ? 8 : 64)) {
    I0 = i;
    D v = rw || st ? fmax(slotpart(g1) / (g1 + ad), slotpart(g0) / (g0 + ad)) : slotpart(g1);
    if (v < bv) bv = v, dbg[7] = i;
  }
  I0 = dbg[7];
  if (bv > 1e200) return 99;
  kind = 0;
  if (!rw && U == 1) {
    D M = alarm_(g0, slotpart(g0)), mid = fmin(.5, (M + fmin(.5, sqrt(g0) / 2)) / 2);
    if (M >= 1 || pick(&KS, kA * g0, 1 - mid * mid, mid) > 1e299) return 99;
    kind = 2;
  }
  if (rw || (lb && mu)) {
    D a = slotpart(g1);
    okA = pickE(&EA, 1, kA * g0, kA * g1, 0, a / JA / (kA * g1));
  }
  if (rw) {
    D a = slotpart(g1), v = okA ? total(g1) / g1 : 99;
    if (v > .8 && a / JA < 1 && keypart(g1, a) > 1.1 * a) {
      D a0 = slotpart(g0);
      a0 /= JA;
      slotpart(g1);
      D x = choose(&PB, kA * g0, a0, kA * g1, a / JA);
      if (!okA || x * JA < keypart(g1, a)) kind = 1;
    }
  }
  if (!okA && !kind) return 99;
  D v = 0;
  int n = 1;
  if (rw) {
    D b = fmax(total(g0) / g0, total(g1) / g1);
    n = b < .45 ? 1 : b < .63 ? 2 : b < .75 ? 4 : b < .83 ? 8 : b < .9 ? 16 : 32;
    if (lo == hi) v = b;
    for (D x = hi; x > lo + 1e-9; x -= 1. / n) v = fmax(v, total(pow(2, x)) / pow(2, x - 1. / n));
  } else if (g0 == g1 && !st)
    v = total(g1) / fmin(.5, pow(2, lo / 2));
  else {
    Sg q = KS;
    n = nn;
    for (D x = lo + 1 / nn; x <= hi; x += 1 / nn) {
      if (kind == 2) {
        D sg = nsig() ? sigma(0) : 0, cv = cst(1, q.c, nu(q.i), sg, q.c + 11, 0, 0),
          ta = pow(2, KS.lt = q.lt + (x - lo - 1 / nn) / 2), kap = kA * pow(2, x);
        KS.u = kap / piA;  // tau is proportional to the root of the upper end
        KS.Kp = (q.a >= 0 ? sched(1, q.c, 0)->s[q.i].K : 0) + ((128 / ta / ta + 1) / nu(q.i) + 1) * cv + K2(q.c, ta);
        if (q.blk || kap * KS.Kp > 1 / 512.) return 99;
      }
      v = fmax(v, total(pow(2, x)) /
                      (st ? ad + (x - 1 / nn == log2(ad) - 4 ? 0 : pow(2, x - 1 / nn)) : pow(2, (x - 1) / 2)));
    }
    KS = q;
  }
  if (pr_) {
    printf("I %d %g %g %d %.0f\n", deep, lo, hi, n, I0);
    show('S', &EB);
    if (okA) show('E', &EA);
    Par p = PB;
    Sg *q = &KS;
    if (kind == 1)
      printf("B %d %d %d %.0f %d %d %.8g %.8g %g %d\n", p.c, p.o, p.b, p.sg, p.E0, p.lG, p.y1, p.y2, p.y3, p.y4);
    if (kind == 2) {
      if (q->blk)
        printf("L %d %.3f %d %d %d %.0f %g %g %g %g\n", q->c, q->lt, q->o, q->b, q->E0, q->G, q->la, q->ka, q->n0,
               q->e);
      else
        printf("K %d %.3f %d %d %d %d\n", q->c, q->lt, q->a, q->j1, q->d, q->i);
    }
    printf("R %.4f\n", v);
    if (pr_ > 1) {
      total(g1);
      printf("# lg chi %.1f guess %.3g slots %.3g key %.3g A %.1f %.1f\n", log2(dbg[0]), dbg[1], dbg[2], dbg[3], EB.s.A,
             EA.s.A);
    }
  }
  return v;
}

static void reset(void) {
  P0[0] = P0[1] = (Par){66, 20, 1, 10, 20, 4, 16000, .125, .5, 16};
  P0[1].y4 = 300;
  fresh = 1;
}

static D base(int a) { return lgC(N[a], T[a]) - lgC(R[a], T[a]) + 2 * log2(M_PI / 8); }

int main(void) {
  h = pow(2, 17.2);
  char l[400], nm[20], md[12];
  D k0 = 0;
  for (int e = 1; e < 7; e++)
    for (int i = 1; i < 32000; i++) PS[e][i] = PS[e][i - 1] + pow(i, -e / 2.);
  while (fgets(l, 400, stdin)) {
    D top = 0;
    if (sscanf(
            l,
            "%s %s %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf",
            nm, md, &k, &tA, &tB, &lA, &lB, &m, &lam, &bet, &lC, &f1, &zF, &zZ, &zY, &dq, &lB0, &U, &JT, &JP, &JA,
            N + 1, R + 1, X + 1, N, R, X, &top) < 27)
      continue;
    if (k != k0) memset(tab, 0, sizeof tab), memset(opk, 0, sizeof opk), k0 = k;
    rw = (md[0] | 32) == 'r';
    lb = md[0] > 'Z';
    st = atoi(md + 1);
    ad = st ? pow(2, -atoi(md + 3)) : 0;
    D lU = U, lJ = JT, lP = JP;
    U = pow(2, U);
    JT = pow(2, JT);
    JP = pow(2, JP);
    JA = pow(2, JA);
    mu = U > 1;
    J0[0] = JT;
    J0[1] = JP;
    J0[2] = JA;
    T[0] = tB + 1;
    T[1] = tA;
    np = 255 * lB;
    D P = ceil((k + 256 * lB) / 512);
    J[0] = ceil((k + lA) / w);
    J[1] = ceil(k / w);
    n1[0] = 512 * P * J[0] + 8448;
    n1[1] = k * J[1];
    HP[0] = hplus(P + 1, J[0]);
    HP[1] = hplus(ceil(k / 512), J[1]);
    Jf = floor(k / w);
    Dn = fmin(floor((N[1] - 2 * k) / w), 256 - J[1]);
    piA = pow(2, lgC(2 * k, tA) - lgC(N[1], tA));
    BA = ceil(2 * k / floor(k / tA));
    low = st ? fmax(lowest(), log2(ad) - 4) : lowest();
    if (top) {
      D mg[3];
      for (int z = 0; z < 3; z++) {
        deep = z != 1;
        D a = -13, b = 115, x = st ? (deep ? low : fmax(low, smalllow())) + 8 : z == 2 ? -24 : 0;
        if (st) b = 243;
        reset();  // greatest common margin at the ends of the range, for the ratio top
        for (int i = 0; i < 10; i++) {
          D c = (a + b) / 2;
          X[0] = base(0) - c;
          X[1] = base(1) - c;
          if (b - a < 6 && b - a > 2.6) reset();
          if (block(st ? x - 8 : rw || x ? x : -2, x, 0) > top)
            b = c;
          else
            a = c;
        }
        mg[z] = a;
        X[0] = base(0) - a;
        X[1] = base(1) - a;
        if (getenv("V")) block(st ? x - 8 : rw || x ? x : -2, x, 2);
      }
      printf("M %s %s %g %g %g base %.2f %.2f margin deep %.1f small %.1f low %.1f\n", nm, md, lU, lJ, lP, base(1),
             base(0), mg[0], mg[1], mg[2]);
      fflush(stdout);
      continue;
    }
    printf("C %s", l);
    D worst = 0;
    for (deep = 1; deep >= 0; deep--) {
      reset();
      D e = deep ? low : fmax(low, smalllow());
      for (D hi = 0, lo; hi > e; hi = lo) {
        lo = fmax(e, hi - (hi <= -16 || st ? 8 : rw ? 4 : hi == 0 ? 2 : 1));
        D v = block(lo, hi, 1);
        worst = fmax(worst, v);
        if (v > 90) printf("FAILED %g\n", hi);
      }
    }
    fprintf(stderr, "%s %s %g %g %g: margins %.2f %.2f, worst %.3f\n", nm, md, lU, lJ, lP, base(1) - X[1],
            base(0) - X[0], worst);
    fflush(stdout);
  }
}
