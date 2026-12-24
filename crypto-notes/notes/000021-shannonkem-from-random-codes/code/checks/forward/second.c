// A second check of the bounds F^ and Z^ for general quantum attackers, on a grid of their costs.
//   cc -O2 -o second second.c -lm; ./second < cells.in > second.out
// A line of cells.in: name, lg kappa, lambda, beta, eta, lg F^, lg Z^.
#include <stdio.h>
#include <math.h>
typedef long double D;
static D lK, lam, be, C, h;

static D P(D x) { return exp2l(x); }

static void chain(D N, D Q, D q, int whole, D *F, D *Z) {
  D K = P(lK), ph = 1 + P(-9);
  *F = *Z = 1e4000L;
  for (int a = 1; a < 32; a++)
    for (int b = 3; b < (whole ? 4 : 10); b++) {
      D K0 = floorl(K * a / 32), th = whole ? 1 : b / 10.L, s = (1 - th) * (1 - th), K1 = K - K0 - 1,
        z0 = ph * ((N + Q) / K0 + N * P(-39)),
        zs = (whole ? ph * q * Q / (K1 * K1) : ph * (q + 2 * (1 - th) * K1) * Q / (th * s * K1 * K1)) + z0 * P(-40),
        zh = ph * (q + 2 * K1) * Q / (th * K1 * K1) + z0 * P(-40),
        f = whole ? powl(sqrtl(zs) + sqrtl(z0), 2) : zs + z0 / (1 - s);
      if (f < *F) *F = f;
      if (2 * f + 2 * zh < *Z) *Z = 2 * f + 2 * zh;
    }
}

int main() {
  char nm[16];
  D a, b;
  int failed = 0;
  h = P(17.2L);
  while (scanf("%15s %Lf %Lf %Lf %Lf %Lf %Lf", nm, &lK, &lam, &be, &C, &a, &b) == 7) {
    if (lam <= 60 || be <= 36) return 2;  // the grid would be empty
    int ok = 1;
    for (D lg = 60 - lam; lg <= 0; lg += (lam - 60) / 8)
      for (int y = 0; y <= 16; y++)
        for (D lD = 40; lD < be + 4; lD += 4) {
          D g = P(lg), gq = g * (1 - y / 16.L), N = g * y / 16 * P(lam) / h, g1 = gq * P(C - lD),
            g2 = sqrtl(gq) * P(be), Q = fmaxl(g1, g2) / h, F, Z;
          if (g1 >= g2)
            chain(N, Q, fminl(Q, P(lD) / 194 + 1), 0, &F, &Z);
          else
            chain(N, Q, Q, 1, &F, &Z);
          if (F > P(a) * g || Z > P(b) * g) ok = 0;
        }
    printf("%s %Lg %Lg %Lg %Lg %Lg %Lg %s\n", nm, lK, lam, be, C, a, b, ok ? "passed" : "FAILED");
    failed |= !ok;
  }
  return failed;
}
