// Chooses the parameters of the solver for one-circuit attackers and evaluates the bound (floating point).
//   cc -O2 -o first first.c -lm; ./first < cells.in > choices.txt      (formats: FORMAT.txt)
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

static D k, tA, tB, lA, lB, m, lam, bet, lC, f1, z1, z2, N[2], R[2], X[2], A1[2], J, Jf, Dn;

static D star(D A, D y) {
  D th = fmin(1, fmax(0, (A - 2 + y) / (2 * (A - 1) * (1 - y))));
  return fmax((1 - th * (1 - y)) * (1 + th * (A - 1)), A / 4);
}

static D ff(D c) { return 2 * c * c + (J * w + 8192) * c / 11 + 80 * J; }

static D lay(D c) { return 16122 + 2 * c + (J + 34) * c / 11; }

static void AF(D n1, D c, int o, int i, D sg, D cm, D *A, D *F) {
  D b = BF[i] * net(o, n1, c) / ldexp(1, o), a = 0;
  for (int q = 0; q <= o; q++) a = fmax(a, net(q, n1, c) - b * floor(ldexp(1, q - 1)));
  *A = star(3.4 + (ff(c) + b) / h, (sg + lay(cm) + 194) / h);
  *F = 1.001 * a / sg;
}

static D Bn(D M, D t) { return ceil((2 * k + M) / floor(k / t)); }

// slots: square root of the bound for the first game; 1e9 if a condition fails
static D slots(D kap, D A, D y, D *bM, D *bi) {
  D n = 255 * lB, t = tB + 1, best = 1e9, c = fmin(341, R[0] - k - lA - 11);
  for (D M0 = 1024; M0 <= fmin(fmin(n, .45 * k), N[0] - 2 * k); M0 += 512) {
    D B = Bn(M0, t), pc = pow(2, lgC(2 * k + M0, t) - lgC(N[0], t)), p1 = pow(2, lgC(2 * k, tB) - lgC(N[0], t)),
      L = 128 + 42 * B * log(1024 * B), e = 22.5 * pc + pow(2, -9.5) + 1.984 * (ldexp(1, -30) + ldexp(pc, -21)) * L,
      u = (1 + e) * Y * kap * A / (1.984 * p1), s1 = 0, s2 = 0;
    if (e > .5 || kap * A * (1 + B + 2 * L * M0 / u) > 1 / 512. || pow(2, 41 - c) > u / M0) continue;
    for (D j = 0; j <= n; j++) {
      if ((long)j % 32 == 0 || n - j < 64) {
        D v = sqrt(y * (1 + ldexp(1, -28)) * pow(2, -m + lgC(n + lB, j + lB) - lgC(n, j)) + 4 * s2) + s1;
        if (v < best) best = v, *bM = M0, *bi = j;
      }
      D M = fmin(M0, n - j);
      s1 += sqrt(u / M);
      s2 += u / M;
      if (s1 > best) break;
    }
  }
  return best;
}

static D piA, BA;
static int ok;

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

static D blocks(Par *p, D kap, D As, D al) {
  D A0, F, A2, F2;
  AF(k * (J + Dn), p->c, p->o, p->b, p->sg, p->c + 11, &A0, &F);
  AF(k * J, p->c + 11, p->o, p->b, p->sg, p->c + 11, &A2, &F2);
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
static D cm, As, Pi, rt;
static int deep;

static D key(Par *p, D x) {
  D g = pow(2, x), kA = Pi * g / pow(2, X[1]), al = rt * rt * g + ldexp(1, -352);
  if (deep) return blocks(p, kA, As, al);
  D th = sqrt(Y * kA / piA * A1[1] / 1.984);
  ok = 1;
  for (int l = 0; l < lA; l++) {
    D t = fmax(th * sqrt(al), th * th);
    al += t + one(kA, A1[1], al, t, cm);
  }
  return ok ? al : 9;
}

static D ratio(Par *p, D lo, D hi) {
  D g = pow(2, hi), Q = (deep ? pow(2, bet) * sqrt(g) : pow(2, lC - 40) * g) / h;
  return (1.0103 * (1 + log(4 * fmax(Q, 1)) / 2) * key(p, hi) / g + 2.01 * pow(2, z1 - f1) + ldexp(1, -15)) *
         pow(2, hi - lo);
}

static D both(Par *p, D lo, D hi) { return fmax(ratio(p, lo, lo), ratio(p, hi, hi)); }

static Par choose(D lo, D hi) {
  D best = 1e300;
  Par r = P0[0];
  for (int z = 0; z < 2; z++) {
    Par q = P0[z], c;
    q.c = fmin(cm, 11 * ceil((42 - log2(Y * Pi * pow(2, lo - X[1]) / piA * 3 / 1.984)) / 11));
    D v = both(&q, lo, hi);
    if (z && lo < -80) break;
    if (hi == 0 || z) {
      Par b = q;
      for (int E = hi ? q.E0 : 4; E < (hi ? fmin(Jf, q.E0 + 5) : Jf); E++)
        for (int G = 12; G < 31; G += 2) {
          c = b;
          c.E0 = E;
          c.lG = G;
          D x = both(&c, lo, hi);
          if (x < v) v = x, q = c;
        }
    }
    for (int it = 0, ch = 1; ch && it < 8; it++) {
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
              c.y1 < 1 / 16. || c.y2 < 1 / 8. || c.c > cm || c.c < 44 || c.y3 < 4)
            continue;
          D x = both(&c, lo, hi);
          if (x < v * .998) v = x, q = c, ch = 1;
        }
    }
    P0[z] = q;
    if (v < best) best = v, r = q;
  }
  return r;
}

int main(void) {
  h = pow(2, 17.2);
  char l[400], nm[20];
  int failed = 0;
  while (fgets(l, 400, stdin)) {
    D stop = 999, M0, i, M1, i1;
    if (sscanf(l, "%19s %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf", nm, &k, &tA, &tB,
               &lA, &lB, &m, &lam, &bet, &lC, &f1, &z1, &z2, N + 1, R + 1, X + 1, N, R, X, &stop) < 19)
      continue;
    J = ceil(k / w);
    Jf = floor(k / w);
    Dn = floor((N[1] - 2 * k) / w);
    A1[0] = 3.5 + hplus(ceil((k + 256 * lB) / 512) + 1, ceil((k + lA) / w)) / h;
    A1[1] = 3.5 + hplus(ceil(k / 512), J) / h;
    piA = pow(2, lgC(2 * k, tA) - lgC(N[1], tA));
    BA = Bn(0, tA);
    cm = 11 * floor(fmin(341, R[1] - k - 11) / 11);
    As = star(A1[1], 602 / h);
    printf("C %s", l);
    for (deep = 1; deep >= 0; deep--) {
      P0[0] = P0[1] = (Par){66, 20, 1, 10, 20, 4, 16000, .125, .5, 16};
      P0[1].y4 = 300;
      Pi = deep ? 4 * pow(2, 2 * bet) : 12.45 * pow(2, lC);
      D A = deep ? star(A1[0], 602 / h) : A1[0], g0 = pow(2, 60 - lam);
      rt = slots(Pi / pow(2, X[0]), A, pow(2, z2), &M0,
                 &i);  // the bound for the slots is proportional to gamma, and its conditions are monotone
      if (slots(Pi * g0 / pow(2, X[0]), A, pow(2, z2) * g0, &M1, &i1) > 1.0001 * rt * sqrt(g0) || rt > 1 || M1 != M0)
        failed = printf("FAILED\n");
      for (D hi = 0; hi > fmax(60 - lam, -stop); hi -= 4) {
        D lo = fmax(hi - 4, 60 - lam), v = 0;
        Par p = deep ? choose(lo, hi) : P0[0];
        D b = both(&p, lo, hi);
        int n = b < .45 ? 1 : b < .63 ? 2 : b < .75 ? 4 : b < .83 ? 8 : 16;
        for (D x = hi; x > lo; x -= 1. / n) v = fmax(v, ratio(&p, x - 1. / n, x));
        printf("I %d %g %g %d %.0f %.0f\n", deep, lo, hi, n, i, M0);
        if (deep)
          printf("B %d %d %d %.0f %d %d %.8g %.8g %g %d\n", p.c, p.o, p.b, p.sg, p.E0, p.lG, p.y1, p.y2, p.y3, p.y4);
        else
          printf("K %.0f\n", cm);
        printf("R %.4f\n", v);
      }
    }
    fflush(stdout);
  }
  return failed > 0;
}
