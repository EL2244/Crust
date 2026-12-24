// Second program for the failure bound of the last class of a set file, without directed rounding.
// ./second set mode cut cut ...   (mode 0 takes the a_i from a linear program; cuts in thousandths of Q, decreasing; ta
// is t_A and t is t_B)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cfenv>
#include <vector>
#include <algorithm>
using namespace std;
typedef long double R;
typedef long long I;
typedef uint64_t U64;
typedef unsigned __int128 U128;
typedef vector<R> V;
static int bad = 0;
#define NEED(c)                                  \
  do {                                           \
    if (!(c)) {                                  \
      bad++;                                     \
      printf("FAILED side condition: %s\n", #c); \
    }                                            \
  } while (0)

static void up() {}

static double lg(R x) { return ceil((double)(log2l(x) + 1e-9L) * 1000) / 1000 - 1e-7; }

// ---------- signed 640-bit integers; overflow aborts ----------
enum { L = 10 };

struct Z {
  U64 a[L];

  bool neg() const { return a[L - 1] >> 63; }
};

static void guard(const Z& z) {
  I t = (I)z.a[L - 1];
  if (t > (1LL << 60) || t < -(1LL << 60)) {
    puts("overflow");
    exit(2);
  }
}

static Z zero() {
  Z z;
  memset(&z, 0, sizeof z);
  return z;
}

static inline Z operator+(const Z& x, const Z& y) {
  Z z;
  U128 c = 0;
  for (int i = 0; i < L; i++) {
    c += (U128)x.a[i] + y.a[i];
    z.a[i] = (U64)c;
    c >>= 64;
  }
  guard(z);
  return z;
}

static inline Z operator-(const Z& x, const Z& y) {
  Z z;
  U128 c = 1;
  for (int i = 0; i < L; i++) {
    c += (U128)x.a[i] + ~y.a[i];
    z.a[i] = (U64)c;
    c >>= 64;
  }
  guard(z);
  return z;
}

static inline Z operator-(const Z& x) { return zero() - x; }

static inline Z operator*(const Z& x0, I m) {
  bool s = x0.neg() != (m < 0);
  Z x = x0.neg() ? -x0 : x0;
  U64 u = m < 0 ? -m : m;
  Z z;
  U128 c = 0;
  for (int i = 0; i < L; i++) {
    c += (U128)x.a[i] * u;
    z.a[i] = (U64)c;
    c >>= 64;
  }
  if (c || z.neg()) {
    puts("overflow");
    exit(2);
  }
  guard(z);
  return s ? -z : z;
}

static inline bool operator<=(const Z& x, const Z& y) { return !(y - x).neg(); }

static Z one() {
  Z z = zero();
  z.a[0] = 1;
  return z;
}

static Z qu(const Z& x, U64 d, bool& rem) {
  Z z;
  U128 r = 0;
  for (int i = L - 1; i >= 0; i--) {
    r = (r << 64) | x.a[i];
    z.a[i] = (U64)(r / d);
    r %= d;
  }
  rem = r != 0;
  return z;
}

static Z fl(const Z& x, U64 d) {
  bool r;
  if (!x.neg()) return qu(x, d, r);
  Z z = -qu(-x, d, r);
  return r ? z - one() : z;
}

static Z ce(const Z& x, U64 d) { return -fl(-x, d); }

static Z mx(const Z& x, const Z& y) { return x <= y ? y : x; }

static Z mn(const Z& x, const Z& y) { return x <= y ? x : y; }

static R toR(const Z& x) {
  if (x.neg()) return -toR(-x);
  R s = 0;
  for (int i = 0; i < L; i++) s += ldexpl((R)x.a[i], 64 * i - 448);
  return s;
}

typedef vector<Z> F;

static I k, ta, t, l, lb, m, Rr, b, n, ka, M, Q, o, c;
static const int J = 170;
static int mode = 0;
static vector<vector<vector<double>>> GG;  // [v][j][u], scaled by (4Q)^j

static void taylor() {
  I s = 4 * Q;
  vector<F> p0(J + 1, F(l + 1, zero())), p1 = p0, p2 = p0;
  p1[0][0].a[7] = 1;
  for (I i = 0; i < t; i++) {
#pragma omp parallel for
    for (int j = 0; j <= J; j++)
      for (I w = 0; w <= l; w++) {
        Z x = p1[j][w] * (n - l * ta);
        if (w) x = x + p1[j][w - 1] * (ta * w);
        if (w < l) x = x + p1[j][w + 1] * (ta * (l - w));
        if (j) x = x + p1[j - 1][w] * s;
        x = x - p0[j][w] * i;
        p2[j][w] = fl(x, n - i);
      }
    p0.swap(p1);
    p1.swap(p2);
  }
  vector<vector<U128>> C(l + 1, vector<U128>(l + 1, 0));
  for (I a = 0; a <= l; a++) {
    C[a][0] = 1;
    for (I x = 1; x <= a; x++) C[a][x] = C[a - 1][x - 1] + (x < a ? C[a - 1][x] : 0);
  }
  GG.assign(l + 1, vector<vector<double>>(J + 1, vector<double>(l + 1)));
#pragma omp parallel for schedule(dynamic)
  for (int j = 0; j <= J; j++) {
    F bb = p1[j];
    for (I u = 0; u <= min(l, 5LL * j); u++) {
      F g(l + 1, zero());
      for (I x = 0; x <= l - u; x++) {
        U128 q = C[l - u][x];
        {
          const U128 mk = ((U128)1 << 58) - 1;
          I q0 = (I)(q & mk), q1 = (I)((q >> 58) & mk), q2 = (I)(q >> 116);
          Z hi = bb[x] * q2 * (1LL << 58) + bb[x] * q1;
          g[x] = hi * (1LL << 58) + bb[x] * q0;
        }
      }
      for (I r = 0; r < u; r++)
        for (I x = l - u + r + 1; x >= 0; x--) g[x] = (x ? g[x - 1] : zero()) - g[x];
      for (I v = 0; v <= l; v++) GG[v][j][u] = (double)toR(g[v]);
      for (I x = 0; x < l - u; x++) bb[x] = bb[x] - bb[x + 1];
    }
  }
}

// exact optimum over (a0..a3), by simplex on the dual; the a's are read off, repaired to feasibility, and the primal
// value is returned
static const int c2[6] = {0, 0, 1, 3, 6, 10}, qq[6] = {0, 0, 1, 4, 11, 26};

static double lp(int nc, const int* n0, const int* n1, const double* Lh, double P0, double P1, I u) {
  double sc = 0;
  for (int i = 0; i < nc; i++) sc = max(sc, fabs(Lh[i]));
  if (sc == 0) return 0;
  double r2 = o * u, r3 = c * u * (u - 1) / 2;
  if (mode == 1) {
    double a = -1e300;
    for (int i = 0; i < nc; i++) a = max(a, Lh[i] / c2[n0[i] + n1[i]]);
    return max(a * P0, a * P1);
  }
  if (mode >= 2) {
    double a = -1e300;
    for (int i = 0; i < nc; i++) a = max(a, Lh[i] / c2[n0[i] + n1[i]]);
    double best = max(a * P0, a * P1);
    if (n0[0] != 2) return best;
    int pm[3] = {0, 1, 2};
    do {
      double A[3] = {0, 0, 0}, S = Lh[0];
      bool ok = 1;
      for (int i = 1; i < nc; i++) {
        int nu = n0[i] + n1[i];
        double g[3] = {(double)qq[nu] - c2[nu], (double)n1[i], (double)c2[n1[i]]},
               d = Lh[i] - S * c2[nu] - g[0] * A[0] - g[1] * A[1] - g[2] * A[2];
        if (d > 0)
          for (int z = 0; z < 3; z++)
            if (g[pm[z]] > 0) {
              A[pm[z]] += d / g[pm[z]];
              break;
            }
      }
      double a0 = S - A[0];
      best = min(best, max(a0 * P0, a0 * P1) + A[0] * Q + A[1] * r2 + A[2] * r3);
    } while (next_permutation(pm, pm + 3));
    return best;
  }
  bool st = n0[0] == 2;
  double T[6][26];
  int W = nc + 5;
  memset(T, 0, sizeof T);
  for (int i = 0; i < nc; i++) {
    int nu = n0[i] + n1[i];
    T[0][i] = c2[nu];
    T[1][i] = -c2[nu];
    T[2][i] = qq[nu];
    T[3][i] = n1[i];
    T[4][i] = c2[n1[i]];
    T[5][i] = -Lh[i] / sc;
  }
  for (int r = 0; r < 5; r++) T[r][nc + r] = 1;
  T[0][W] = P1;
  T[1][W] = st ? -P0 : 0;
  T[2][W] = Q + 1e-7;
  T[3][W] = r2 + 2e-7;
  T[4][W] = r3 + 3.3e-7;
  auto piv = [&](int r, int x) {
    double f = 1 / T[r][x];
    for (int y = 0; y <= W; y++) T[r][y] *= f;
    for (int s = 0; s < 6; s++)
      if (s != r && T[s][x] != 0) {
        double g = T[s][x];
        for (int y = 0; y <= W; y++) T[s][y] -= g * T[r][y];
      }
  };
  if (st && P0 > 0) piv(1, 0);
  for (int it = 0; it < 60; it++) {
    int x = -1;
    double bs = -1e-13;
    for (int y = 0; y < W; y++)
      if (T[5][y] < bs) {
        bs = T[5][y];
        x = y;
      }
    if (x < 0) break;
    int r = -1;
    double br = 1e300;
    for (int s = 0; s < 5; s++)
      if (T[s][x] > 1e-11) {
        double q = T[s][W] / T[s][x];
        if (q < br) {
          br = q;
          r = s;
        }
      }
    if (r < 0) break;
    piv(r, x);
  }
  double a1 = max(0., T[5][nc + 2]) * sc, a2 = max(0., T[5][nc + 3]) * sc, a3 = max(0., T[5][nc + 4]) * sc, a0 = -1e300;
  for (int i = 0; i < nc; i++) {
    int nu = n0[i] + n1[i];
    a0 = max(a0, (Lh[i] - a1 * qq[nu] - a2 * n1[i] - a3 * c2[n1[i]]) / c2[nu]);
  }
  return max(a0 * P0, a0 * P1) + a1 * Q + a2 * r2 + a3 * r3;
}

static V law(I P0, I P1) {
  I e = ceil(2 * sqrt((double)t * n));
  NEED(e <= n - l * ta);
  R rem = 0, x = 1;
  for (I j = 1; j <= t; j++) {
    x = x * (t - j + 1) / j * 4 * P1 / (n - e);
    if (j > J) rem += x;
  }
  V psi(l + 1), low(l + 1);
  static const int bn[6][6] = {{1}, {1, 1}, {1, 2, 1}, {1, 3, 3, 1}, {1, 4, 6, 4, 1}, {1, 5, 10, 10, 5, 1}};
#pragma omp parallel for schedule(dynamic)
  for (I v = 0; v <= l; v++) {
    vector<double> W[2], N[2];
    for (int s = 0; s < 2; s++) W[s].assign(l + 1, 0), N[s].assign(l + 1, 0);
    for (int j = J; j >= 0; j--) {
      for (I u = 0; u <= min(l, 5LL * j); u++)
        for (int s = 0; s < 2; s++) {
          int nc = 0, n0[20], n1[20];
          double Lh[20];
          for (int nu = 2; nu <= 5; nu++)
            for (int y = 0; y <= nu; y++) {
              int x = nu - y;
              if (y > u || x > l - u) continue;
              int od = y & 1;
              double h = (2 * y - 2 * od) * W[s][u];
              if (od && x) h += 2 * x * W[s ^ 1][u + 1];
              for (int i = 2; i <= x; i++) h += bn[x][i] * W[s ^ od][u + i];
              n0[nc] = x;
              n1[nc] = y;
              Lh[nc++] = h / (4 * Q);
            }
          N[s][u] = (s ? -1 : 1) * GG[v][j][u] + lp(nc, n0, n1, Lh, P0, P1, u);
        }
      W[0].swap(N[0]);
      W[1].swap(N[1]);
    }
    psi[v] = W[0][0] + rem;
    low[v] = -W[1][0] - rem;
  }
  R ms = 0, ml = 0, g0 = 0;
  for (I v = 0; v <= l; v++) {
    NEED(psi[v] > 0);
    ms += psi[v];
    ml += low[v];
    g0 += GG[v][0][0];
  }
  printf(" Pi %lld..%lld e %lld rem %.2f mass %.6Lf lower mass %.6Lf G0 mass %.9Lf\n", P0, P1, e, lg(rem), ms, ml, g0);
  return psi;
}

static R pw(R x, I e) {
  R r = 1;
  while (e) {
    if (e & 1) r *= x;
    x *= x;
    e >>= 1;
  }
  return r;
}

static V binom(I N, I a, I c) {
  V p(N + 1);
  R P = (R)a / (R)c, Qq = (R)(c - a) / (R)c, C = 1;
  for (I v = 0; v <= N; v++) {
    p[v] = C * pw(P, v) * pw(Qq, N - v);
    C = C * (R)(N - v) / (R)(v + 1);
  }
  return p;
}

// ---------- the code sums ----------
struct Lev {
  I h, K, lo, hi, s, eta, top;
  vector<vector<I>> C;
  R nz[3], c[4], same, th;
};

static V conv(const V& x, const V& y) {
  V z(x.size() + y.size() - 1, 0);
  for (size_t i = 0; i < x.size(); i++)
    for (size_t j = 0; j < y.size(); j++) z[i + j] += x[i] * y[j];
  return z;
}

static R ch(I a, I c) {
  R x = 1;
  for (I i = 0; i < c; i++) x = x * (R)(a - i) / (R)(i + 1);
  return x;
}

static vector<V> ps, be;
static V bi1;
static const I P = 100;

static inline R PS(I j, I x) { return x < 0 || x > j * l ? 0 : ps[j][x]; }

static inline R BE(I j, I x) { return x < 0 ? 0 : be[j][x]; }

static vector<V> G[2][2];

static void tabG(const Lev& v) {
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 2; j++) {
      G[i][j].assign(M + 1, V(M + 1));
#pragma omp parallel for schedule(dynamic)
      for (I a = 0; a <= M; a++) {
        up();
        for (I a2 = 0; a2 <= M; a2++) {
          R s = 0;
          for (I x = 0; x <= min(l, min(a, a2)); x++) s += bi1[x] * be[ka - i - 1][a - x] * be[ka - j - 1][a2 - x];
          G[i][j][a][a2] = v.c[i + j] * be[ka - i][a] * be[ka - j][a2] + v.c[i + j + 1] * s;
        }
      }
    }
}

static R PP(const Lev& v, I d, I y, I y2) {
  if (y < 0 || y2 < 0) return 0;
  R s = ps[ka][d] * G[0][0][y][y2];
  for (I x = 0; x <= l; x++) {
    R w = ps[1][x] * PS(ka - 1, d - x);
    if (x <= y) s += w * G[1][0][y - x][y2];
    if (x <= y2) s += w * G[0][1][y][y2 - x];
    s += v.same * w * BE(ka - 1, y - x) * BE(ka - 1, y2 - x);
  }
  for (I x = 0; x <= min(l, y); x++) {
    R u = 0;
    const V& g = G[1][1][y - x];
    for (I x2 = max(0LL, d - x - (ka - 2) * l); x2 <= min(l, min(y2, d - x)); x2++)
      u += ps[1][x2] * ps[ka - 2][d - x - x2] * g[y2 - x2];
    s += ps[1][x] * u;
  }
  return s;
}

// all multisets of q lengths; hist[c] gets the mass whose largest penalty is c (last cell: beyond top)
static void multi(const Lev& v, const V& ms, I q, I j, I left, R w, I* cnt, V& hist) {
  I e = Rr - v.K;
  if (j == v.top + 1) {
    cnt[j] = left;
    w *= pw(ms[j], left);
    I best = -1;
    for (I la = 1; la <= v.top + 1; la++) {
      I ge = 0, s = 0;
      for (I x = 1; x <= v.top + 1; x++) {
        if (x >= la) ge += cnt[x];
        s += cnt[x] * min(x, la);
      }
      if (ge > e) best = max(best, la == v.top + 1 ? (I)hist.size() - 1 : s + (v.eta - e) * la);
    }
    if (best >= 0) hist[best] += w;
    return;
  }
  for (I c = 0; c <= left; c++) {
    cnt[j] = c;
    multi(v, ms, q, j + 1, left - c, w * ch(left, c) * pw(ms[j], c), cnt, hist);
  }
}

static V iok;
static I uu;

static R E2p(const Lev& v, I d, I y) {
  R s = 0;
  for (I x = 0; x <= min(l, y); x++) s += ps[1][x] * PS(ka - 1, d - x) * be[ka - 1][y - x];
  return PP(v, d, y, y) - v.c[0] * ps[ka][d] * be[ka][y] * be[ka][y] - 2 * v.c[1] * s * be[ka][y];
}

static R stein(R m, R De, I rho) {
  if (!(m < rho)) return 1;
  R best = 1;
  for (int q = -320; q <= 120; q++) {
    R g = exp2l(q / 4.L), f = g / m;
    for (I x = 1; x < rho; x++) f = min((g + x * f) / m, f + 1);
    best = min(best, (g + De) / (g + (rho - m) * f));
  }
  return best;
}

static bool verbose;
static V oT, oW, oV, oF;

static void level(const Lev& v, bool two, R& cover, R& rival) {
  I e = Rr - v.K, tp = v.top;
  auto cl = [&](I d) { return min(max(d, v.lo), v.hi); };
  vector<V> A(M + 1, V(M + 1)), tj(M + 1, V(tp + 2));
  vector<vector<V>> uj(M + 1, vector<V>(tp + 2, V(P)));
#pragma omp parallel for schedule(dynamic)
  for (I d = 0; d <= M; d++) {
    up();
    for (I y = 0; y <= M; y++) {
      R s = 0;
      for (I z = 0; z < 3; z++) {
        if (v.nz[z] == 0) continue;
        R u = 0;
        for (I x = 0; x <= min(z * l, min(d, y)); x++) u += ps[z][x] * PS(ka - z, d - x) * be[ka - z][y - x];
        s += v.nz[z] * u;
      }
      A[d][y] = s;
    }
    bool in = v.lo < d && d < v.hi, tw = in && two && ldexpl(be[ka][d], v.h) < ldexpl(1, tp + 3);
    R p0 = tw ? PP(v, d, d, d) + PP(v, d, d - 1, d - 1) : 0;
    for (I j = 1; j <= tp + 1; j++) {
      R r = ldexpl(1, j - 1), x = ps[ka][d];
      if (in) x = min(x, (A[d][d] + A[d][d - 1]) / (2 * r));
      if (tw && j >= 2) x = min(x, p0 / (2 * r * (r - 1)));
      tj[d][j] = x;
    }
    if (tw && ldexpl(be[ka][d], v.h) > ldexpl(1, -8)) {
      R ea = E2p(v, d, d), eb = E2p(v, d, d - 1), pk = ps[ka][d], N = ldexpl(1, v.h) - 1;
      for (I j = 1; j <= tp + 1; j++) {
        R s = 0;
        for (int x = 1; x <= 16; x++) {
          R vx = ldexpl(x, v.h - 4) - 1, th = min((R)1, v.th * vx);
          s += stein(A[d][d] / pk - (N - vx) * iok[d], (th * ea + (1 - th) * eb) / pk, 1LL << (j - 1));
        }
        tj[d][j] = min(tj[d][j], pk * s / 16);
      }
    }
    for (I g = 0; g < P; g++) {
      I y = min(d, v.s) - g - 1;
      R a = y < 0 ? 0 : A[d][y], p = tw ? PP(v, d, y, d) + PP(v, d, y, d - 1) : 0;
      for (I j = 1; j <= tp + 1; j++) {
        R r = ldexpl(1, j - 1), x = min(tj[d][j], a);
        if (tw && j >= 2) x = min(x, p / (2 * (r - 1)));
        uj[d][j][g] = x;
      }
    }
  }
  vector<V> wl(tp + 2, V(P, 0));
  V T(tp + 3, 0), w(P, 0), Vg(P + 1, 1);
  for (I j = tp + 1; j >= 1; j--) {
    for (I d = 0; d <= M; d++) T[j] += tj[d][j];
    NEED(T[j] >= T[j + 1]);
  }
  for (I g = P - 1; g >= 0; g--) {
    for (I j = 1; j <= tp + 1; j++) {
      R s = 0;
      for (I d = 0; d <= M; d++) s += uj[d][j][g];
      w[g] = max(w[g], s / T[j]);
      wl[j][g] = w[g];
      if (g < P - 1) NEED(wl[j][g] >= wl[j][g + 1]);
    }
    if (g < P - 1) w[g] = max(w[g], w[g + 1]);
  }
  for (I g = 0; g < P; g++) {
    R s = 0;
    for (I d = 0; d <= M; d++) s += cl(d) + g < v.s ? min(ps[ka][d], A[d][cl(d) + g]) : ps[ka][d];
    if (g) s = max(s, Vg[g - 1]);
    Vg[g] = min(s, (R)1);
  }
  if (verbose) {
    printf("    lg T:");
    for (I j = 1; j <= tp + 1; j++) printf(" %.3f", lg(T[j]));
    printf("\n    lg w, V at g=0,5,10,20,40:");
    for (I g : {0, 5, 10, 20, 40}) printf(" %.3f/%.3f", lg(w[g]), lg(Vg[g]));
    puts("");
  }
  V ms(tp + 2);
  for (I j = 1; j <= tp + 1; j++) ms[j] = T[j] - T[j + 1];
  cover = 0;
  for (I nn = 1; nn <= v.K; nn++) {
    I q = nn + e, rest = Rr - q, cnt[40];
    V hist((q + v.eta) * (tp + 1) + 2, 0);
    multi(v, ms, q, 1, q, 1, cnt, hist);
    vector<V> Y(2 * rest + 1, V(P + 2));
    for (I x = 0; x <= 2 * rest; x++) {
      I ls = 1;
      while (ls < tp + 1 && !(nn - 1 + (v.eta + 1) * ls > v.C[nn][x])) ls++;
      V& y = Y[x];
      y[0] = 1;
      y[P + 1] = 0;
      for (I g = 0; g < P; g++) y[g + 1] = min((R)1, (R)q * wl[ls][g]);
    }
    V Wq(2 * rest + 1, 0);
    vector<V> th(rest + 2, V(rest + 2));
    for (I k1 = 0; k1 <= P; k1++)
      for (I k2 = 0; k2 <= P; k2++) {
        if (k2 <= k1) {
          R a = Vg[k2], bb = Vg[k1] - Vg[k2], c = 1 - Vg[k1];  // th[x1][x2]; kept for k2 > k1, where min(k1, k2) = k1
          for (auto& r : th) fill(r.begin(), r.end(), 0);
          for (I x1 = rest; x1 >= 0; x1--) {
            R run = 0;
            for (I x2 = rest; x2 >= 0; x2--) {
              if (x2 <= x1) run += ch(rest, x1) * ch(x1, x2) * pw(a, x2) * pw(bb, x1 - x2) * pw(c, rest - x1);
              th[x1][x2] = run + th[x1 + 1][x2];
            }
          }
        }

        for (I x = 0; x <= 2 * rest; x++) {
          V& y = Y[x];
          R co = (y[k1] - y[k1 + 1]) * (y[k2] - y[k2 + 1]);
          for (I x2 = 0; 2 * x2 <= x; x2++)
            if (x - x2 <= rest) Wq[x] += co * th[x - x2][x2];
        }
      }
    R s = 0;
    for (I x = 0; x <= 2 * rest; x++)
      if (!x || v.C[nn][x] < v.C[nn][x - 1]) {
        R g = hist.back();
        for (I c = hist.size() - 2; c > v.C[nn][x]; c--) g += hist[c];
        s += Wq[x] * g;
      }
    cover += ch(Rr, q) * s;
    if (verbose) printf("    cover n=%lld %.3f\n", nn, lg(ch(Rr, q) * s));
  }
  I hi = v.hi;
  V f(2 * hi + 1);
  R prev = 0;
  for (I i = -hi; i <= hi; i++) {
    R s = 0;
    for (I d = 0; d <= M; d++) {
      I y = cl(d) + i;
      s += y >= hi ? ps[ka][d] : y < 0 ? 0 : min(ps[ka][d], v.th * A[d][y]);
    }
    s = min(max(s, prev), (R)1);
    f[i + hi] = s - prev;
    prev = s;
  }
  if (!two) {
    R U = ldexpl(1, uu), np = ka * ldexpl(U, -b);
    V Zf(hi + 1, 1), Fc(2 * hi + 2, 1);
    NEED(2 * np < U);
    for (I y = v.lo + 1; y <= hi; y++) {
      R s = 0, B = be[ka][y - 1];
      for (I x = 0; x <= l; x++) s += bi1[x] * BE(ka - 1, y - 1 - x) * BE(ka - 1, y - 1 - x);
      Zf[y] = 1 / (1 + (U - 2 * np) * B * B / (B + np * s));
    }
#pragma omp parallel for schedule(dynamic)
    for (I i = -hi; i <= hi; i++) {
      R S = 0;
      for (I d = 0; d <= M; d++) {
        R s = 0;
        for (I y = 0; y <= min(cl(d) + i, hi - 1); y++) s += (A[d][y] - (y ? A[d][y - 1] : 0)) * Zf[max(y, y - i)];
        s *= v.th;
        if (cl(d) + i >= hi) s += ps[ka][d] * Zf[hi];
        S += min(s, ps[ka][d]);
      }
      Fc[i + hi] = S;
    }
    NEED(Fc[2 * hi] >= 1);
    for (I i = 2 * hi; i >= 0; i--) Fc[i] = min(Fc[i], Fc[i + 1]);
    for (I i = 0; i <= 2 * hi; i++) f[i] = Fc[i] - (i ? Fc[i - 1] : 0);
  }
  NEED(prev == 1);
  oT = T;
  oW = w;
  oV = Vg;
  oF = f;
  V cur(1, 1);
  rival = 0;
  for (I q = 1; q <= Rr; q++) {
    cur = conv(cur, f);
    if (q > e) {
      R s = 0;
      for (I x = 0; x <= q * hi; x++) s += cur[x];
      s *= ch(Rr, q) * ldexpl(1, v.h * (q - e));
      rival += s;
      if (verbose) printf("    rival q=%lld %.3f\n", q, lg(s));
    }
    if ((I)cur.size() > Rr * hi + 1) cur.resize(Rr * hi + 1);
  }
}

int main(int ac, char** av) {
  FILE* f = fopen(av[1], "r");
  mode = ac > 2 ? atoi(av[2]) : 0;
  auto rd = [&]() {
    I x;
    if (fscanf(f, "%lld", &x) != 1) exit(2);
    return x;
  };
  k = rd();
  ta = rd();
  t = rd();
  l = rd();
  lb = rd();
  m = rd();
  Rr = rd();
  b = rd();
  n = 2 * k;
  ka = lb / Rr;
  M = ka * l;
  Lev v[2];
  for (auto& x : v) {
    x.h = rd();
    x.K = rd();
    x.lo = rd();
    x.hi = rd();
    x.s = rd();
    x.eta = rd();
    x.top = rd();
    x.C.resize(x.K + 1);
    for (I i = 1; i <= x.K; i++)
      for (I q = 0; q <= 2 * (x.K - i); q++) x.C[i].push_back(rd());
  }
  for (I ns = rd(); ns--;) {
    Q = rd();
    rd();
    o = rd();
    c = rd();
  }
  I h1 = v[0].h, h2 = v[1].h;
  uu = h2;
  for (int i = 0; i < 2; i++) {
    I H = i ? h2 : h1 + h2;
    for (I q = 0; q < 3; q++)
      v[i].nz[q] = (q == 0 ? 1 : q == 1 ? ka : ka * (ka - 1) / 2) * ((1ULL << max(H - b * q, 0LL)) - 1);
    U64 d = (1ULL << v[i].h) - 1;
    v[i].th = ldexpl((R)(((1ULL << 32) + d - 1) / d), -32);
  }
  {
    R N = (1ULL << h2) - 1, q = (1ULL << (h2 - b)) - 1;
    v[1].c[0] = N * N;
    v[1].c[1] = ka * N * q;
    v[1].c[2] = ka * (ka - 1) * q * q;
    v[1].c[3] = ka * (ka - 1) * (ka - 2) * q;
    v[1].same = ka * q * q;
  }
  be.assign(ka + 1, V(M + 1, 1));
  for (I j = 0; j <= ka; j++) {
    V p = binom(j * l, 1, 2);
    iok = p;
    R s = 0;
    for (I x = 0; x < j * l; x++) {
      s += p[x];
      be[j][x] = min(s, (R)1);
    }
  }
  bi1 = binom(l, 1, 2);
  printf("%s Q %lld o %lld c %lld mode %d\n", av[1], Q, o, c, mode);
  taylor();
  tabG(v[1]);
  vector<I> st = {0};
  for (int i = ac - 1; i > 2; i--) st.push_back(atoi(av[i]) * Q / 1000);
  st.push_back(Q + 1);
  for (size_t i = 0; i + 1 < st.size(); i++) {
    V psi = law(st[i], st[i + 1] - 1);
    ps.assign(1, V(1, 1));
    for (I j = 1; j <= ka; j++) ps.push_back(conv(ps.back(), psi));
    R c1, r1, c2, r2;
    level(v[0], false, c1, r1);
    level(v[1], true, c2, r2);
    printf("  cover1 %.3f rival1 %.3f cover2 %.3f rival2 %.3f total %.3f bad %d\n", lg(c1), lg(r1), lg(c2), lg(r2),
           lg((c1 + r1 + c2 + r2) * (1 + ldexpl(1, -28))), bad);
    fflush(stdout);
  }
}
