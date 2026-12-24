// The bounds on the probability of a class of keys, in 80-bit floating point, every operation rounded upward.
// gcc -O2 -frounding-math keys.c -o keys -lm;  ./keys k t_A l_A Q o c        (Q = B - 2k - l_A t_A)
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#define FOR(i, a, b) for (int i = a; i <= (b); i++)
typedef long double LD;

static LD pw(LD x, int e) {
  LD r = 1;
  for (; e; e /= 2, x *= x)
    if (e & 1) r *= x;
  return r;
}

static LD pmf(int m, LD a, LD b, int i) {
  LD r = pw(a / b, i) * pw((b - a) / b, m - i);
  FOR (j, 1, i) r = r * (m + 1 - j) / j;
  return r;
}

static LD over(int m, LD a, LD b, int x) {
  LD r = 0;
  FOR (i, x + 1, m) r += pmf(m, a, b, i);
  return r;
}

int main(int argc, char** v) {
  if (argc != 7) return 2;
  int n = 2 * atoi(v[1]), t = atoi(v[2]), l = atoi(v[3]), Q = atoi(v[4]), o = atoi(v[5]), c = atoi(v[6]), at = 0;
  fesetround(FE_UPWARD);
  LD P[6] = {0}, best = 1;
  FOR (x, 0, l) P[x < 5 ? x : 5] += pmf(l, t, n, x);
  FOR (i, 1, 256) {
    LD z = 1 + i / 512.L, m = 0;
    FOR (x, 2, 5) m += P[x] * (pw(z, (1 << x) - 1 - x) - 1);
    if (m * n > 5000) break;
    m = pw(1 + m, n) * pw(1 / z, Q + 1);
    if (m < best) best = m, at = 512 + i;
  }
  best += l * over(t, (l - 1) * t, n - t, o) + l * (l - 1) * over(t, t, n - t, c);
  printf("k %d Q %d o %d c %d z %d/512 lg first %.3Lf lg second %.3Lf\n", n / 2, Q, o, c, at,
         log2l(n * over(l, t, n, 5)) + 1e-9, log2l(best) + 1e-9);
}
