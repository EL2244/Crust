/* A second evaluation, in extended precision, of the bounds for registers and accumulators.
   cc -O2 -o second second.c -lm; grep -v "^#" rules.txt | ./second > second.out
   It prints the binary logarithms of the sum and of the two bounds, without the density of a key. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long double R;

static R lc(R n, R k) { return k < 0 || k > n ? -INFINITY : lgammal(n + 1) - lgammal(k + 1) - lgammal(n - k + 1); }

static void conv(R *z, const R *x, const R *y,
                 int cap) { /* sum of two variables; index cap stands for all larger values */
  R o[64] = {0};
  for (int i = 0; i <= cap; i++)
    for (int j = 0; j <= cap; j++) o[i + j < cap ? i + j : cap] += x[i] * y[j];
  memcpy(z, o, sizeof(R) * (cap + 1));
}

static void power(R *z, const R *x, int n, int cap) {
  R b[64];
  memcpy(b, x, sizeof(R) * (cap + 1));
  memset(z, 0, sizeof(R) * (cap + 1));
  z[0] = 1;
  for (; n; n >>= 1) {
    if (n & 1) conv(z, z, b, cap);
    conv(b, b, b, cap);
  }
}

static void stage(R *x, int n) { /* load after a stage with classes of n groups */
  R tail[34] = {1};
  for (int j = 1; j <= 32; j++) {
    R e[18] = {0}, s[18];
    for (int i = 0; i <= 32; i++) {
      int d = i - j + 1;
      e[d < 0 ? 0 : d > 17 ? 17 : d] += x[i];
    }
    power(s, e, n - 1, 17);
    for (int d = 1; d <= 17; d++)
      for (int r = 17 - d; r <= 17; r++) tail[j] += e[d] * s[r];
  }
  for (int j = 0; j <= 32; j++) x[j] = tail[j] - tail[j + 1];
}

static R *sizes(int n, int t, int la) { /* distribution of the size of the union of the supports */
  int m = la * t + 1, lo = t, hi = t;
  R *p = calloc(m, sizeof(R)), *q = calloc(m, sizeof(R));
  p[t] = 1;
  for (int i = 1; i < la; i++) {
    memset(q, 0, sizeof(R) * m);
    for (int v = lo; v <= hi; v++) {
      R h = p[v] * expl(lc(n - v, t) - lc(n, t));
      for (int x = 0; x <= t; x++) {
        q[v + t - x] += h;
        h *= (R)(v - x) * (t - x) / ((x + 1) * (R)(n - v - t + x + 1));
      }
    }
    for (hi += t; q[hi] < 0x1p-600L;) hi--;
    while (q[lo] < 0x1p-600L) lo++; /* omits less than 2^-570 in all */
    memset(p, 0, sizeof(R) * m);
    memcpy(p + lo, q + lo, sizeof(R) * (hi - lo + 1));
  }
  free(q);
  return p;
}

int main(void) {
  int k, t, la, a1, a2, a3, last = 0;
  R *p = 0, reg = 0;
  while (scanf(" %*s %d %d %d %d %d %d", &k, &t, &la, &a1, &a2, &a3) == 6) {
    if (a1 < 1 || a2 < 1 || a2 > 2) return 2;
    int n = 2 * k;
    R best = INFINITY;
    int w = a1, m = a2, a = a3 + 1, rows = (k / 64 + w - 1) / w, others = (2 * rows + m - 1) / m + (4 * w + m - 1) / m;
    if (k != last) {
      last = k;
      p = sizes(n, t, la);
      reg = 0;
      for (int u = 32; u < la * t + 32; u += 32) {
        R pr = 0, x[34] = {0}, s[34];
        for (int v = u - 31; v <= u && v <= la * t; v++) pr += p[v];
        if (pr == 0) continue;
        for (int i = 0; i <= 32; i++) x[i] = expl(lc(32, i) + i * logl((R)u / n) + (32 - i) * log1pl(-(R)u / n));
        stage(x, 2);
        stage(x, w);
        power(s, x, rows, 33);
        reg += pr * fminl(1, 4 * w * s[33]);
      }
    }
    R below = 0;
    for (int u = 1; u <= la * t; u++) {
      below += p[u - 1];
      if (below == 0 || below > 0x1p-150L || u % 8) continue;
      R pi[33];
      for (int d = 2; d <= 16 * m; d++)
        pi[d] = fminl(1, k / (64 * m) * expl(lc(64 * m, d) + d * logl((R)t / n)) +
                             others * expl(lc(16 * m, d) + d * logl((R)t / (u - a))));
      for (R th = 1.05; th < 5000; th *= 1.01) {
        R s = th, y = th;
        for (int d = 2; d <= 16 * m; d++, y *= th) s += y * (th - 1) * pi[d];
        best = fminl(best, below + expl(la * logl(s) - a * logl(th)));
      }
    }
    printf("%.3Lf %.3Lf %.3Lf\n", log2l(reg + best), log2l(reg), log2l(best));
  }
  return 0;
}
