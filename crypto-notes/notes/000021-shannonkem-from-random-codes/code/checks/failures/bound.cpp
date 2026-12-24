// The failure bound for all keys of one class (the letters are those of the paper).
//   g++ -std=c++17 -O2 -ftree-vectorize -frounding-math -ffp-contract=off -o bound bound.cpp        (x86-64)
//   python3 taylor.py k t_A t_B l_A table;  ./bound set table cut cut ...        (ta is t_A and t is t_B)
// The cuts, in thousandths of Q and decreasing, divide the range of Pi into intervals.
// The processor rounds up, so a plain expression is an upper bound; addD, mulD, divD and the tables ending in D round
// down. Results below 2^-1022 are flushed to zero, which the summands TINY cover.  The mathematical library is used
// only for printing.
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <xmmintrin.h>
typedef std::vector<double> V;
typedef std::vector<V> VV;
typedef long long I;
#define FOR(i, a, b) for (int i = (a), i##_end = (b); i <= i##_end; i++)
#define KEEP __attribute__((noipa))

template <class T>
inline T mn(T a, T b) {
  return a < b ? a : b;
}

template <class T>
inline T mx(T a, T b) {
  return a > b ? a : b;
}

inline double neg(double x) {
  asm volatile("" : "+x"(x));
  x = -x;
  asm volatile("" : "+x"(x));
  return x;
}  // hidden from the optimiser

inline double addD(double a, double b) { return neg(neg(a) + neg(b)); }

inline double mulD(double a, double b) { return neg(neg(a) * b); }

inline double divD(double a, double b) { return neg(neg(a) / b); }

const double TINY = 0x1p-900;
const int J = 170, P = 100;

double ch(int a, int c) {
  if (c < 0 || c > a) return 0;
  double r = 1;
  FOR (i, 1, c) r = r * (a - c + i) / i;
  return r;
}  // exact for a <= 40

inline double at(const V& x, int i) { return i < 0 ? 0 : x[mn(i, (int)x.size() - 1)]; }  // value of a cumulative table

inline void axpy(double* __restrict y, double c, const double* __restrict x, int len) {
  for (int i = 0; i < len; i++) y[i] += c * x[i];
}

KEEP V conv(const V& x, const V& y, double tiny) {
  V z(x.size() + y.size() - 1, tiny);
  FOR (i, 0, (int)x.size() - 1) axpy(&z[i], x[i], &y[0], y.size());
  return z;
}

KEEP VV powers(const V& x, int e, double tiny) {
  VV p = {{1}, x};
  FOR (j, 2, e) p.push_back(conv(p.back(), x, tiny));
  return p;
}

KEEP VV sums(VV x) {
  for (V& c : x)
    FOR (i, 1, (int)c.size() - 1) c[i] += c[i - 1];
  return x;
}

int k, ta, t, l, lB, R, lgL, kappa, M, n, Q, o, c;

struct Level {
  int h, K, a, b, s, eta, top, u, C[32][64];

  int clip(int d) const { return mn(mx(d, a), b); }

  double theta() const { return ((1LL << 32) + (1 << h) - 2) / ((1 << h) - 1) * 0x1p-32; }
} level[2];

V G, psiD, betaD;
VV psi, iota, beta;  // psiD and betaD are psi_kappa and beta_kappa

// The distribution of the noise weight, for all v at once.  G and W are scaled by j! (n/t)^j.
#define EACH for (int v = 0; v < 136; v++)

KEEP V noise(double Pi0, double Pi1) {
  int e = 0;
  while ((I)e * e < 4LL * t * n) e++;
  assert(l < 136 && e <= n - l * ta && J <= t);
  double rest = 0, x = 1;
  FOR (j, 1, t) {
    x = x * (t - j + 1) / j * 4 * Pi1 / (n - e) + TINY;
    if (j > J) rest += x;
  }
  static double W[2][142][136], next[2][142][136], left[6][6][136], best[136], a[4][136], r[136];
  memset(W, 0, sizeof W);
  double C[6][6];
  FOR (i, 0, 5)
    FOR (j, 0, 5) C[i][j] = ch(i, j);
  for (int j = J; j >= 0; j--) {
    FOR (u, 0, mn(l, 5 * j))
      FOR (s, 0, 1) {  // sigma = (-1)^s
        EACH best[v] = -1e300;
        FOR (n1, 0, mn(5, u))
          FOR (nu, mx(2, n1), mn(5, n1 + l - u)) {
            int chi = n1 & 1, n0 = nu - n1;
            double c0 = 2 * (n1 - chi), c1 = 2 * chi * n0, c2 = C[nu][2], *y = left[nu][n1];
            EACH y[v] = c0 * W[s][u][v] + c1 * W[!s][u + 1][v];
            FOR (i, 2, n0) {
              double f = C[n0][i];
              EACH y[v] += f * W[s ^ chi][u + i][v];
            }
            EACH best[v] = mx(best[v], y[v] / c2);
          }
        EACH best[v] = mx(best[v] * Pi0, best[v] * Pi1);  // the choice a_1 = a_2 = a_3 = 0
        // Further choices.  a[0] stands for a_0 + a_1 and is fixed by (nu_0, nu_1) = (2, 0).  Every other case raises
        // a_1, a_2 or a_3 until it holds.
        if (u + 2 <= l)
          FOR (rule, 0, j < 16 ? 5 : 0) {
            EACH {
              a[0][v] = left[2][0][v];
              a[1][v] = a[2][v] = a[3][v] = 0;
            }
            FOR (pass, 0, 1)
              FOR (n1, 0, mn(5, u))
                FOR (nu, mx(n1 ? 2 : 3, n1), mn(5, n1 + l - u)) {
                  int i = !n1 || nu > (rule < 2 ? 5 : rule < 4 ? 2 : 3) ? 1 : n1 > 1 && rule & 1 ? 3 : 2;
                  if (pass != (i == 1 && n1)) continue;
                  double f[4] = {C[nu][2], (1 << nu) - 1 - nu - C[nu][2], C[n1][1], C[n1][2]}, f0 = neg(f[0]),
                         f1 = neg(f[1]), f2 = neg(f[2]), f3 = neg(f[3]), inv = 1 / f[i];
                  EACH r[v] = mx(0.0, left[nu][n1][v] + a[0][v] * f0 + a[1][v] * f1 + a[2][v] * f2 + a[3][v] * f3);
                  EACH a[i][v] += r[v] * inv;
                }
            double uo = u * o, uc = u * (u - 1) / 2 * c, q0 = Q - Pi0, q1 = Q - Pi1;
            EACH best[v] = mn(
                best[v], mx(a[0][v] * Pi0 + a[1][v] * q0, a[0][v] * Pi1 + a[1][v] * q1) + a[2][v] * uo + a[3][v] * uc);
          }
        const double* g = &G[((size_t)j * (l + 1) + u) * (l + 1)];
        double sigma = neg(s ? 1 : -1), den = (double)n * (j + 1);
        FOR (v, 0, l) next[s][u][v] = sigma * g[v] + std::fabs(g[v]) * 0x1p-51 + 0x1p-199 + best[v] * t / den;
      }  // with the error of taylor.py
    memcpy(W, next, sizeof W);
  }
  V out(l + 1);
  double mass = 0;
  FOR (v, 0, l) {
    mass += out[v] = W[0][0][v] + rest + 0x1p-100;
    assert(out[v] >= 0x1p-100);
  }
  assert(mass < 1.25);
  return out;
}

// The moments.  first(..)[d][y] is E_1(d, y) - E_1(d, y - 1), restricted to the terms z >= z0.
KEEP VV first(const Level& L, int z0) {
  VV x(M + 1, V(M + 1, TINY));
  FOR (z, z0, 2) {
    double nz = ch(kappa, z) * ((1 << mx(0, L.h + L.u - z * lgL)) - 1);
    if (nz)
      FOR (w, 0, z * l)
        FOR (r, 0, (kappa - z) * l)
          axpy(&x[w + r][w], nz * psi[z][w] * psi[kappa - z][r], &iota[kappa - z][0], (kappa - z) * l + 1);
  }
  return x;
}

// second(..)[0][y] is E_2(d, y, y2) and second(..)[1][y] is E_2'(d, y, y2), for y, y2 <= d.
KEEP VV second(const Level& L, int d, int y2) {
  double N = (1 << L.h) - 1, m = (1 << (L.h - lgL)) - 1,
         count[4] = {N * N, kappa * N * m, kappa * (kappa - 1) * m * m, kappa * (kappa - 1) * (kappa - 2) * m};
  VV out(2, V(d + 1, TINY));
  auto add = [&](const V& x, int parts, bool linked) {
    V z = conv(x, iota[parts], 0);
    FOR (i, 0, linked) axpy(&out[i][0], 1, &z[0], mn(d + 1, (int)z.size()));
  };
  V s(l + 1, 0);
  FOR (x, mx(0, d - (kappa - 1) * l), mn(l, d))
    s[x] = kappa * m * m * psi[1][x] * psi[kappa - 1][d - x] * at(beta[kappa - 1], y2 - x);
  add(s, kappa - 1, 1);
  FOR (i, 0, 1)
    FOR (i2, 0, 1)
      FOR (j, 0, 1) {
        V s((i + j) * l + 1, 0), be(2 * l + 1);
        FOR (x, 0, 2 * l) be[x] = at(beta[kappa - i2 - j], y2 - x);
        FOR (x, 0, i * l) {
          double in[136] = {};
          FOR (x2, mx(0, d - x - (kappa - i - i2) * l), mn(i2 * l, d - x))
            axpy(in, psi[i2][x2] * psi[kappa - i - i2][d - x - x2], &be[x2], j * l + 1);
          FOR (v, 0, j * l) s[x + v] += count[i + i2 + j] * psi[i][x] * iota[j][v] * in[v];
        }
        add(s, kappa - i - j, j || (i && i2));
      }
  return sums(out);
}

// The tail bound from a dependency graph.  out[rho] bounds Pr[H >= rho].
KEEP V stein(double mu, double Delta, int last) {
  V out(last + 1, 1);
  for (double gamma = 0x1p12; gamma > Delta / 1024; gamma *= 0.75) {
    double phi = divD(gamma, mu);
    FOR (rho, 2, last) {
      double next = mn(addD(phi, 1), divD(addD(gamma, mulD(rho - 1, phi)), mu));
      if (next < phi) break;
      phi = next;
      if (rho > mu && !(rho & (rho - 1)))
        out[rho] = mn(out[rho], (gamma + Delta) / addD(gamma, mulD(addD(rho, neg(mu)), phi)));
    }
  }
  return out;
}

// The bounds for one block with part (a) of their sharper form, summed over d, and the probability of not being
// covered, with w_k chosen for each term.
KEEP double cover(const Level& L) {
  int top = L.top + 1, e = R - L.K;
  VV E1 = sums(first(L, 0)), meet = sums(first(L, 1)), U(top + 1, V(P, TINY));
  V T(top + 2, TINY), Vk(P + 1, TINY);
  FOR (d, 0, M) {
    double all = psi[kappa][d], mean = (1 << L.h) * beta[kappa][d];
    bool in = L.a < d && d < L.b, two = in && !L.u && mean < 8 << L.top, near = two && mean > 0x1p-8;
    VV E2[2];
    V tail((1 << L.top) + 1, 0);
    if (two)
      FOR (i, 0, 1) E2[i] = second(L, d, d - i);
    if (near)
      FOR (j, 1, 16) {
        int v = (j << (L.h - 4)) - 1;
        double f = mn(1.0, v * L.theta());
        double mu = ((1 << L.h) - 1) * beta[kappa][d - 1] + v * iota[kappa][d] + meet[d][d] / psiD[d],
               Delta = (f * E2[0][1][d] + (1 - f) * E2[1][1][d - 1]) / psiD[d];
        axpy(&tail[0], 0.0625, &stein(mu, Delta, 1 << L.top)[0], tail.size());
      }
    FOR (x, 1, top) {
      int rho = 1 << (x - 1);
      double p = all;
      if (in) p = mn(p, (E1[d][d] + E1[d][d - 1]) / (2 * rho));
      if (two && rho > 1) p = mn(p, (E2[0][0][d] + E2[1][0][d - 1]) / (2 * rho * (rho - 1)));
      if (near) p = mn(p, all * tail[rho]);
      T[x] += p;
      FOR (g, 0, P - 1) {
        int y = mn(d, L.s) - g - 1;
        U[x][g] += mn(mn(p, at(E1[d], y)), two && rho > 1 ? (at(E2[0][0], y) + at(E2[1][0], y)) / (2 * (rho - 1)) : p);
      }
    }
    FOR (g, 0, P - 1) Vk[g] += L.clip(d) + g < L.s ? mn(all, E1[d][L.clip(d) + g]) : all;
  }
  T[top + 1] = 0;
  FOR (x, 1, top) assert(T[x] >= T[x + 1]);
  int p = 0;
  while (p < P && Vk[p] < 1) p++;  // the thresholds with V_k = 1 can be merged
  Vk[p] = 1;
  FOR (g, 1, p) assert(Vk[g] >= Vk[g - 1]);
  double total = TINY;
  FOR (m, 1, L.K) {
    int j = m + e, rest = R - j, inf = (m + L.eta) * top;
    const int* C = L.C[m];
    VV st(j + 1, V(inf + 1, 0));
    st[0][0] = 1;  // blocks placed, by increasing bit length; penalty
    FOR (x, 1, top) {
      VV nx(j + 1, V(inf + 1, 0));
      FOR (i, 0, j) {
        double w = 1;
        FOR (to, i, j) {
          int more = i >= m ? 0 : to < m ? (to - i) * x : x == top ? inf : (m - i + L.eta) * x;
          double f = ch(j - i, to - i) * w;
          FOR (q, 0, inf) nx[to][mn(inf, q + more)] += st[i][q] * f;
          w *= T[x] - T[x + 1];
        }
      }
      st = nx;
    }
    FOR (x, 0, 2 * rest) {
      assert(!x || C[x] <= C[x - 1]);
      if (x && C[x] == C[x - 1]) continue;
      double Gj = 0, Wj = !x;
      FOR (q, mn(inf, C[x] + 1), inf) Gj += st[j][q];
      int lambda = 1;
      while (lambda < top && m - 1 + (L.eta + 1) * lambda <= C[x]) lambda++;
      V y(p + 2, 0);
      y[0] = 1;
      FOR (g, 0, p - 1) {
        FOR (i, 1, lambda) y[g + 1] = mx(y[g + 1], j * U[i][g] / T[i]);
        y[g + 1] = mn(1.0, y[g + 1]);
        assert(y[g + 1] <= y[g]);
      }
      double ways[32][32];
      FOR (z1, 0, rest)
        FOR (z2, 0, z1)
          ways[z1][z2] =
              ch(rest, z1) * ch(z1, z2) * mx(0, mn(z2, x / 2) - mx(0, x - z1) + 1);  // times the number of x_2 that fit
      if (x)
        FOR (g, 0, p)
          FOR (g2, 0, g) {
            double pw[3][32] = {{1}, {1}, {1}}, f[3] = {Vk[g2], Vk[g] - Vk[g2], 1 - Vk[g]}, s = 0;
            FOR (i, 0, 2)
              FOR (z, 1, rest) pw[i][z] = pw[i][z - 1] * f[i];
            FOR (z1, 0, rest)
              FOR (z2, 0, z1) s += ways[z1][z2] * pw[0][z2] * pw[1][z1 - z2] * pw[2][rest - z1];
            Wj += (y[g] - y[g + 1]) * (g2 < g ? y[g2] - y[g2 + 1] : y[g]) * s;
          }
      total += ch(R, j) * Wj * Gj;
    }
  }
  return total;
}

// Part (d) of the bounds for one block at level 2, part (b) of their sharper form at level 1, and the union bound over
// the polynomials.
KEEP double rival(const Level& L) {
  int w = L.b, e = R - L.K;
  VV e1 = first(L, 0);
  V Z(w + 1, 1), F(2 * w + 1, TINY);
  if (L.u)
    FOR (y, L.a + 1, w) {
      int m = kappa << (L.u - lgL);
      double pair = TINY;
      FOR (v, 0, l) pair += iota[1][v] * at(beta[kappa - 1], y - 1 - v) * at(beta[kappa - 1], y - 1 - v);
      Z[y] = 1 / addD(1, divD(mulD(mx(0, (1 << L.u) - 2 * m), mulD(betaD[y - 1], betaD[y - 1])),
                              beta[kappa][y - 1] + m * pair));
    }
  VV E1 = sums(e1);
  FOR (i, -w, w)
    FOR (d, 0, M) {
      int y1 = L.clip(d) + i;
      double s = 0, all = psi[kappa][d];
      if (L.u)
        FOR (y, 0, mn(w - 1, y1)) s += e1[d][y] * Z[y + mx(0, -i)];
      else
        s = at(E1[d], y1);
      F[w + i] += mn(all, L.theta() * s + (y1 >= w ? all * Z[w] : 0));
    }
  F[2 * w] = 1;
  for (int i = 2 * w; i; i--) {
    F[i - 1] = mn(F[i - 1], F[i]);
    F[i] = F[i] - F[i - 1] + TINY;
  }
  VV law = powers(F, (R + 1) / 2, TINY), cdf = sums(law);
  double total = 0;
  FOR (y, e + 1, R) {
    double s = TINY;
    FOR (i, 0, y * w) s += law[y - y / 2][i] * at(cdf[y / 2], y * w - i);
    FOR (i, 1, y - e) s *= 1 << L.h;
    total += ch(R, y) * s;
  }
  return total;
}

int main(int argc, char** argv) {
  _mm_setcsr(_mm_getcsr() | 0x8040);
  fesetround(FE_UPWARD);
  assert(argc > 2 && divD(1, 3) < neg(-1) / 3);
  FILE* f = fopen(argv[1], "r");
  assert(f);
  auto rd = [&] {
    int x, r = fscanf(f, "%d", &x);
    assert(r == 1);
    return x;
  };
  k = rd();
  ta = rd();
  t = rd();
  l = rd();
  lB = rd();
  rd();
  R = rd();
  lgL = rd();
  assert(R > 0);
  n = 2 * k;
  kappa = lB / R;
  M = kappa * l;
  for (Level& L : level) {
    L.h = rd();
    L.K = rd();
    L.a = rd();
    L.b = rd();
    L.s = rd();
    L.eta = rd();
    L.top = rd();
    assert(1 <= L.K && L.K < 32);
    FOR (i, 1, L.K)
      FOR (x, 0, 2 * (L.K - i)) L.C[i][x] = rd();
    assert(L.a < L.s && L.s <= L.b && L.b <= M && R - L.K >= 2 && R <= 1 << L.h);
  }
  FOR (i, 1, rd()) {
    Q = rd();
    rd();
    o = rd();
    c = rd();
  }  // the last class of the file
  int h2 = level[0].u = level[1].h;
  assert(lB == kappa * R && R < 32 && 3 <= kappa && kappa <= 6 && 4 <= lgL && lgL <= h2 && h2 <= 2 * lgL &&
         level[0].h + h2 <= mn(30, 3 * lgL) && !level[1].a && level[1].b == M);
  G.resize((size_t)(J + 1) * (l + 1) * (l + 1));
  f = fopen(argv[2], "rb");
  assert(f);
  size_t got = fread(&G[0], 8, G.size(), f);
  assert(got == G.size());
  double mean = 0, p0 = 0, p1 = 1;
  FOR (v, 0, l) mean += v * G[v];
  FOR (i, 0, t - 1) {
    double x = ((n - 2 * ta) * p1 - i * p0) / (n - i);
    p0 = p1;
    p1 = x;
  }
  assert(std::fabs(1 - 2 * mean / l - p1) < 1e-10);  // the table fits the set
  mean = 0, p0 = 0, p1 = 1;
  FOR (v, 0, l) mean += G[v] * ((l - 2 * v) * (l - 2 * v) - l) / (l * (l - 1));
  FOR (i, 0, t - 1) {
    double x = ((n - 4 * ta) * p1 - i * p0) / (n - i);
    p0 = p1;
    p1 = x;
  }
  assert(std::fabs(mean - p1) < 1e-10);  // and the order of the weights
  iota = powers(powers({0.5, 0.5}, l, 0)[l], kappa, 0);
  beta = sums(iota);
  fesetround(FE_DOWNWARD);
  betaD = sums(powers(powers({0.5, 0.5}, l, 0)[l], kappa, 0))[kappa];
  fesetround(FE_UPWARD);
  printf("k %d t_A %d t_B %d l_A %d l_B %d L %d B %d o %d c %d\n", k, ta, t, l, lB, 1 << lgL, Q + n + l * ta, o, c);
  double worst = 0, most[4] = {};
  int Pi1 = Q;
  FOR (i, 3, argc) {
    int Pi0 = i < argc ? atoi(argv[i]) * Q / 1000 : 0;
    assert(0 <= Pi0 && Pi0 <= Pi1);
    V x = noise(Pi0, Pi1);
    psi = powers(x, kappa, 0);
    fesetround(FE_DOWNWARD);
    psiD = powers(x, kappa, 0)[kappa];
    fesetround(FE_UPWARD);
    double v[4] = {cover(level[0]), rival(level[0]), cover(level[1]), rival(level[1])},
           s = (v[0] + v[1] + v[2] + v[3]) * (1 + 0x1p-28);
    assert(s > 0);
    worst = mx(worst, s);
    printf("  Pi %4d..%4d:", Pi0, Pi1);
    FOR (j, 0, 3) {
      printf(" %.3f", std::log2(v[j]));
      most[j] = mx(most[j], v[j]);
    }
    printf("  total %.3f\n", std::log2(s));
    fflush(stdout);
    Pi1 = Pi0 - 1;
  }
  assert(!fetestexcept(FE_OVERFLOW | FE_INVALID));
  printf("  greatest:     ");
  FOR (j, 0, 3) printf(" %.3f", std::log2(most[j]));
  printf("  total %.3f = lg %a\n", std::log2(worst), worst);
}
