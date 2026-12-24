/* Upper bounds on the probabilities of the exceptions in the products with the secret vectors, for uniform independent
   vectors. All operations round upward. cc -O2 -frounding-math events.c -lm && ./a.out < rules.txt > events.out Each
   line of rules.txt is followed by the bounds, in hexadecimal, and by the free parameters u and theta. */
#include <assert.h>
#include <fenv.h>
#include <stdio.h>
#include <string.h>
typedef long double R;
#define FOR(i, a, b) for (int i = a; i < (b); i++)
#define MIN(a, b) ((a) < (b) ? (a) : (b))
#define POS(a) ((a) > 0 ? (a) : 0)
static int k, t, l, n;

static R power(R x, int e) {
  R o = 1;
  for (; e; e >>= 1, x *= x)
    if (e & 1) o *= x;
  return o;
}

static R choose(int a, int b) {
  R o = 1;
  FOR (i, 0, b) o = o * (a - i) / (i + 1);
  return o;
}

/* the distribution of the size of the union of the supports; "lost" bounds the mass that is left out */
enum { TOP = 1 << 16 };

static R size[TOP], lost;

static void unions(void) {
  static R next[TOP], miss[TOP];
  const R tiny = 0x1p-560L;
  assert(l * t + 32 < TOP);
  memset(size, 0, sizeof size);
  size[0] = miss[0] = 1;
  lost = 0;
  FOR (u, 0, l * t) miss[u + 1] = miss[u] * (n - u - t) / (n - u);
  FOR (i, 0, l) {
    memset(next, 0, sizeof next);
    FOR (u, 0, i * t + 1) {
      if (size[u] < tiny) {
        lost += size[u];
        continue;
      }
      R p = size[u] * miss[u];
      FOR (j, 0, MIN(t, u) + 1) {
        R ratio = (R)((u - j) * (t - j)) / ((j + 1) * (n - u - t + j + 1)); /* decreases with j */
        next[u + t - j] += p;
        p *= ratio;
        if (ratio < 1 && p < tiny) {
          lost += p * t;
          break;
        }
      }
    }
    memcpy(size, next, sizeof size);
  }
}

/* the distribution of the sum of (x - cut)^+ over h independent loads x, with 33 for all larger values */
static void sums(const R *p, int h, int cut, R *s) {
  FOR (i, 0, 34) s[i] = !i;
  while (h--) {
    R o[34] = {0};
    FOR (i, 0, 34)
      FOR (x, 0, 33) o[MIN(33, i + POS(x - cut))] += s[i] * p[x];
    memcpy(s, o, sizeof o);
  }
}

/* replaces p by a distribution that dominates that of a load after a stage with classes of h groups */
static void stage(R *p, int h) {
  R tail[34] = {1}, s[34];
  FOR (j, 1, 33) {
    sums(p, h - 1, j - 1, s);
    FOR (y, 0, 34)
      FOR (x, j, 33)
        if (y + x - j + 1 > 16) tail[j] += s[y] * p[x];
    tail[j] = MIN(tail[j], tail[j - 1]);
  }
  FOR (j, 0, 33) p[j] = tail[j] - tail[j + 1];
}

static void bounds(int w, int joined, int acc) {
  assert(w > 0);
  int c = k / 64, rows = (c + w - 1) / w, a = acc + 1, at = 0;
  R first = lost, best = 1, below = lost, arg = 0;
  assert(1 <= joined && joined <= 2 && w % 2 == 0 && k % 128 == 0 && a >= l);
  for (int m = 32; m < l * t + 32; m += 32) { /* sizes are rounded up to multiples of 32 */
    R mass = 0, p[33], s[34];
    FOR (u, m - 31, m + 1) mass += size[u];
    if (mass == 0) continue;
    FOR (x, 0, 33) p[x] = choose(32, x) * power((R)m / n, x) * power((R)(n - m) / n, 32 - x);
    stage(p, 2);
    stage(p, w);
    sums(p, rows, 0, s);
    first += mass * 4 * w * s[33];
  }
  FOR (m, 0, l * t + 1) {
    if (size[m] > 0 && m % 8 == 0 && m > a && below < best) {
      R q[33];
      FOR (d, 2, 16 * joined + 1) {
        q[d] = c / joined * choose(64 * joined, d) * power((R)t / n, d) +
               (2 * rows + 4 * w) / joined * choose(16 * joined, d) * power((R)t / (m - a), d);
        q[d] = MIN(q[d], 1);
      }
      for (R z = 2; z < 40; z += .125) {
        R x = z;
        FOR (d, 2, 16 * joined + 1) x += (z - 1) * power(z, d - 1) * q[d];
        x = power(x, l) * power(1 / z, a) + below;
        if (x < best) best = x, at = m, arg = z;
      }
    }
    below += size[m];
  }
  printf(" %a %a %d %g\n", (double)first, (double)best, at, (double)arg);
}

int main(void) {
  char line[200], name[9], last[9] = "";
  int a, b, c;
  fesetround(FE_UPWARD);
  while (fgets(line, sizeof line, stdin))
    if (sscanf(line, "%8s %d %d %d %d %d %d", name, &k, &t, &l, &a, &b, &c) == 7) {
      n = 2 * k;
      printf("%s %d %d %d %d %d %d", name, k, t, l, a, b, c);
      if (strcmp(name, last)) unions(), strcpy(last, name);
      bounds(a, b, c);
    }
}
