// Builds the circuits for shared look-ups, runs them on basis states and compares the numbers of gates
// with the formulas: the network (full width, few entries) and the two products (full size). Layers are counted by
// placing each gate as early as possible. Comparisons and hash queries are not built. Also small exact checks of the
// two distributions of Lambda and of the identity for the walk.
//   c++ -O2 -o host host.cc; ./host > host.out
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
typedef vector<int> V;
typedef vector<char> State;

enum { NOT, CNOT, AND, ANDNOT, XOR, SWAP };  // a += 1; b += a; c += ab; c += a(1 + b); c += a + b; swap b, c if a

struct Gate {
  int k, a, b, c;
};

static vector<Gate> C;
static int nq, failed;
static mt19937 R(1);
static const int w = 1088;

static V reg(int n) {
  V v(n);
  for (int &x : v) x = nq++;
  return v;
}

static void invert(size_t a, size_t b) {
  while (b > a) {
    Gate g = C[--b];
    C.push_back(g);
  }
}

static void run(State &z) {
  for (Gate &g : C) switch (g.k) {
      case NOT:
        z[g.a] ^= 1;
        break;
      case CNOT:
        z[g.b] ^= z[g.a];
        break;
      case AND:
        z[g.c] ^= z[g.a] & z[g.b];
        break;
      case ANDNOT:
        z[g.c] ^= z[g.a] & !z[g.b];
        break;
      case XOR:
        z[g.c] ^= z[g.a] ^ z[g.b];
        break;
      default:
        if (z[g.a]) swap(z[g.b], z[g.c]);
    }
}

static int in_order(size_t e) {  // layers of the first e gates
  V l(nq);
  int d = 0;
  for (size_t i = 0; i < e; i++) {
    Gate g = C[i];
    int x = 1 + max({l[g.a], g.k ? l[g.b] : 0, g.k > 1 ? l[g.c] : 0});
    l[g.a] = x;
    if (g.k) l[g.b] = x;
    if (g.k > 1) l[g.c] = x;
    d = max(d, x);
  }
  return d;
}

static int commuting(
    size_t a) {  // layers of the commuting gates from a on: the first layer in which the qubits are free
  vector<bitset<8192>> u(nq);
  int d = 0;
  for (size_t i = a; i < C.size(); i++) {
    Gate g = C[i];
    auto m = u[g.a] | u[g.b];
    if (g.k > 1) m |= u[g.c];
    int x = (~m)._Find_first();
    if (x >= 8192) return 99999;
    u[g.a][x] = u[g.b][x] = 1;
    if (g.k > 1) u[g.c][x] = 1;
    d = max(d, x + 1);
  }
  return d;
}

static void report(int wrong, double bound, int layers, int most) {
  int bad = wrong || C.size() > bound || layers > most;
  failed += bad;
  printf("wrong %d, gates %zu <= %.0f, layers %d <= %d: %s\n", wrong, C.size(), bound, layers, most,
         bad ? "FAILED" : "passed");
  fflush(stdout);
}

// ---------- the network ----------
static vector<pair<int, int>> cmp;

static V merge(V a, V b) {
  if (a.empty()) return b;
  if (b.empty()) return a;
  if (a.size() + b.size() == 2) {
    cmp.push_back({a[0], b[0]});
    return {a[0], b[0]};
  }
  V x[4];
  for (size_t i = 0; i < a.size(); i++) x[i & 1].push_back(a[i]);
  for (size_t i = 0; i < b.size(); i++) x[2 + (i & 1)].push_back(b[i]);
  V v = merge(x[0], x[2]), u = merge(x[1], x[3]), r{v[0]};
  size_t i = 0;
  for (; i < u.size() && i + 1 < v.size(); i++)
    cmp.push_back({u[i], v[i + 1]}), r.push_back(u[i]), r.push_back(v[i + 1]);
  r.insert(r.end(), u.begin() + i, u.end());
  r.insert(r.end(), v.begin() + i + 1, v.end());
  return r;
}

static V sorted(V a) {
  if (a.size() < 2) return a;
  V l = sorted(V(a.begin(), a.begin() + a.size() / 2));
  return merge(l, sorted(V(a.begin() + a.size() / 2, a.end())));
}

static long B(long i, long j) {
  return !j ? 0 : i == 1 ? j : B(i / 2, (j + 1) / 2) + B(i / 2, j / 2) + (i + j - 1) / 2;
}

static void network(int om, int n1, int c) {
  // a position: key (control bit, 27 address bits, 1 for a query), block, copy, value of c bits, register that records
  // the fetched value
  const int b = 29, P = 1 << om, N = P + n1, W = b + 2 * w + 2 * c, blk = b, cpy = b + w, val = b + 2 * w,
            out = val + c;
  C.clear();
  cmp.clear();
  nq = N * W;
  auto q = [&](int p, int i) { return p * W + i; };
  vector<V> T(n1, V(w + c));
  for (V &r : T)
    for (int &x : r) x = R() & 1;
  V address(n1);
  for (int e = 0, a = 0; e < n1; e++) address[e] = a, a += 1 + R() % 1000;
  for (int e = 0; e < n1; e++) {
    int key = 1 << 28 | address[e] << 1;
    for (int i = 0; i < b; i++)
      if (key >> (28 - i) & 1) C.push_back({NOT, q(P + e, i)});
    for (int i = 0; i < w + c; i++)
      if (T[e][i] ^ (e ? T[e - 1][i] : 0)) C.push_back({NOT, q(P + e, i < w ? blk + i : val + i - w)});
  }
  size_t loaded = C.size();
  V x(P), y(n1);
  for (int i = 0; i < N; i++) (i < P ? x[i] : y[i - P]) = i;
  x = sorted(x);
  size_t ns = cmp.size();
  V o = merge(x, y), bit;
  for (auto [s, t] : cmp) {
    int g = nq++, d = nq++;
    bit.push_back(g);
    for (int i = 0; i < b; i++) {
      int e = nq++, f = nq++;
      C.insert(C.end(), {{XOR, q(s, i), q(t, i), e},
                         {ANDNOT, e, d, f},
                         {AND, f, q(s, i), g},
                         {CNOT, f, d},
                         {SWAP, g, q(s, i), q(t, i)}});
    }
  }
  auto move = [&](size_t j, int at, int l) {
    for (int i = 0; i < l; i++) C.push_back({SWAP, bit[j], q(cmp[j].first, at + i), q(cmp[j].second, at + i)});
  };
  auto prefix = [&](int at, int l) {
    auto add = [&](int f, int t) {
      for (int i = 0; i < l; i++) C.push_back({CNOT, q(o[f], at + i), q(o[t], at + i)});
    };
    int d = 1;
    for (; d < N; d *= 2)
      for (int i = 2 * d - 1; i < N; i += 2 * d) add(i - d, i);
    for (; d; d /= 2)
      for (int i = 3 * d - 1; i < N; i += 2 * d) add(i - d, i);
  };
  size_t keys = C.size();
  for (size_t j = ns; j < cmp.size(); j++) move(j, val, c);
  prefix(val, c);
  for (size_t j = cmp.size(); j--;) move(j, val, c);
  size_t m = C.size();
  for (int p = 0; p < P; p++)
    for (int i = 0; i < c; i++) C.push_back({CNOT, q(p, val + i), q(p, out + i)});
  invert(keys, m);
  size_t s = C.size();
  for (size_t j = 0; j < cmp.size(); j++) move(j, blk, w);
  for (int p = 0; p < N; p++)
    for (int i = 0; i < w; i++) C.push_back({ANDNOT, q(p, blk + i), q(p, 28), q(p, cpy + i)});
  prefix(cpy, w);
  m = C.size();
  for (int p = 0; p < N; p++)
    for (int i = 0; i < w; i++) C.push_back({AND, q(p, cpy + i), q(p, 28), q(p, blk + i)});
  invert(s, m);
  invert(loaded, keys);
  int wrong = 0;
  for (int it = 0; it < 4; it++) {
    State z(nq);
    V e(P), kind(P);  // kind 0: missing query, all qubits 0; 1: control bit 0; otherwise in the table
    for (int p = 0; p < P; p++) {
      e[p] = it == 3 ? 0 : R() % n1;
      kind[p] = R() % 5;
      if (!kind[p]) continue;
      int key = kind[p] > 1 ? 1 << 28 | address[e[p]] << 1 | 1 : (R() % (1 << 28) | 1);
      for (int i = 0; i < b; i++) z[q(p, i)] = key >> (28 - i) & 1;
      for (int i = 0; i < w; i++) z[q(p, blk + i)] = R() & 1;
    }
    State ex = z;
    for (size_t i = 0; i < loaded; i++) ex[C[i].a] ^= 1;
    for (int p = 0; p < P; p++)
      if (kind[p] > 1)
        for (int i = 0; i < w + c; i++) ex[q(p, i < w ? blk + i : out + i - w)] ^= T[e[p]][i];
    run(z);
    wrong += z != ex;
  }
  printf("network, 2^%d queries, %d entries, c = %d (with %d gates that record the values): ", om, n1, c, P * c);
  report(wrong,
         P * c + (om * om - om + 4) * P / 4. * (290 + 2 * w + 2 * c) + B(P, n1) * (290. + 2 * w + 4 * c) +
             N * (7. * w + 4 * c) + n1 * (29. + w + c),
         in_order(C.size()), 13000);
}

// ---------- the products ----------
static vector<V> sums(const V &x, int s) {  // all sums of each s bits
  vector<V> S;
  for (size_t g = 0; g < x.size(); g += s) {
    int n = min<int>(s, x.size() - g);
    V t = reg(1 << n);
    for (int i = 0; i < n; i++)
      for (int m = 0; m < 1 << i; m++)
        C.push_back({CNOT, t[m], t[m | 1 << i]}), C.push_back({CNOT, x[g + i], t[m | 1 << i]});
    S.push_back(t);
  }
  return S;
}

static vector<V> sums11(const V &x) {  // the same for eleven bits, from the sums of six and of five bits
  vector<V> S;
  for (size_t g = 0; g < x.size(); g += 11) {
    auto h = sums(V(x.begin() + g, x.begin() + g + 11), 6);
    V t = reg(2048);
    for (int i = 0; i < 64; i++) t[i] = h[0][i];
    for (int j = 1; j < 32; j++) t[64 * j] = h[1][j];
    for (int s = 0; s < 2; s++)
      for (int d = 0; d < 63; d++)
        for (int j = 1; j < 32; j++) {
          int i = 1 + (d + j) % 63;
          C.push_back({CNOT, s ? t[i] : t[64 * j], t[64 * j + i]});
        }
    S.push_back(t);
  }
  return S;
}

static V copies(int x, int n) {
  V v = reg(n);
  for (int i = 0; i < n; i++) C.push_back({CNOT, i ? v[(i - 1) / 2] : x, v[i]});
  return v;
}

static void slots(int len, int c) {  // rows of len = k + l_A bits
  int J = (len + w - 1) / w, used = len - (J - 1) * w, ng = (c + 5) / 6, nt = (J + c - 1) / c;
  C.clear();
  nq = 0;
  V in = reg(c), ind = reg(nt), ans = reg(w), name(nt * w * ng);
  int last = nq++;
  for (size_t i = 0; i < name.size(); i++) name[i] = R() % (1 << min<int>(6, c - i % ng * 6));
  vector<vector<V>> S;
  for (int t : ind) {
    V l = reg(c);
    for (int i = 0; i < c; i++) C.push_back({AND, t, in[i], l[i]});
    S.push_back(sums(l, 6));
  }
  V cp = copies(last, ng);
  size_t e = C.size();
  for (int t = 0; t < nt; t++)
    for (int x = 0; x < w; x++)
      for (int g = 0; g < ng; g++) {
        int s = S[t][g][name[(t * w + x) * ng + g]];
        if (t == nt - 1 && x >= used)
          C.push_back({ANDNOT, s, cp[g], ans[x]});
        else
          C.push_back({CNOT, s, ans[x]});
      }
  int layers = 2 * in_order(e) + commuting(e), wrong = 0;
  invert(0, e);
  for (int it = 0; it < 4; it++) {
    State z(nq);
    int b = it ? R() % J : J - 1, t = b / c;
    z[ind[t]] = 1;
    z[last] = b == J - 1;
    for (int q : in) z[q] = R() & 1;
    State ex = z;
    for (int x = 0; x < (b == J - 1 ? used : w); x++)
      for (int i = 0; i < c; i++) ex[ans[x]] ^= z[in[i]] & name[(t * w + x) * ng + i / 6] >> i % 6 & 1;
    run(z);
    wrong += z != ex;
  }
  printf("slots, %d bits, c = %d: ", len, c);
  report(wrong, nt * (1346. * ng + 2 * c), layers, 2 * (352 + 128 + 10) + w);
}

static void key(int k, int c) {
  int J = (k + w - 1) / w, used = k - (J - 1) * w, ng = c / 11;
  C.clear();
  nq = 0;
  V in = reg(c), ind = reg(J), ans = reg(w), la = reg(c), number = reg(8), seen = reg(8), name(J * w * ng), T(c * c),
    map(J);
  for (int &x : name) x = R() % 2048;
  for (int &x : T) x = R() & 1;
  for (int &x : map) x = R() % 256;
  for (int d = 0; d < J; d++)
    for (int i = 0; i < 8; i++)
      if (map[(d + i) % J] >> i & 1) C.push_back({CNOT, ind[(d + i) % J], number[i]});
  for (int d = 0; d < c; d++)
    for (int i = 0; i < c; i++)
      if (T[i * c + (i + d) % c]) C.push_back({CNOT, in[(i + d) % c], la[i]});
  auto S = sums11(la);
  vector<V> cp;
  for (int b : ind) cp.push_back(copies(b, 32));
  size_t e = C.size();
  for (int i = 0; i < 8; i++) C.push_back({CNOT, number[i], seen[i]});
  for (int b = 0; b < J; b++)
    for (int x = 0; x < (b == J - 1 ? used : w); x++)
      for (int g = 0; g < ng; g++) C.push_back({AND, cp[b][x % 32], S[g][name[(b * w + x) * ng + g]], ans[x]});
  int layers = 2 * in_order(e) + commuting(e), wrong = 0;
  invert(0, e);
  for (int it = 0; it < 3; it++) {
    State z(nq);
    int b = it ? R() % J : J - 1;
    z[ind[b]] = 1;
    for (int q : in) z[q] = R() & 1;
    State ex = z;
    V v(c);
    for (int i = 0; i < c; i++)
      for (int j = 0; j < c; j++) v[i] ^= T[i * c + j] & z[in[j]];
    for (int i = 0; i < 8; i++) ex[seen[i]] = map[b] >> i & 1;
    for (int x = 0; x < (b == J - 1 ? used : w); x++)
      for (int i = 0; i < c; i++) ex[ans[x]] ^= v[i] & name[(b * w + x) * ng + i / 11] >> i % 11 & 1;
    run(z);
    wrong += z != ex;
  }
  printf("key, k = %d, c = %d: ", k, c);
  report(wrong, 2. * c * c + (J * w + 8192.) * ng + 80 * J, layers, 2 * (352 + 256 + 5) + 7128);
}

// ---------- exact checks for c = 3 ----------
static void small() {
  auto par = [](int x) { return __builtin_parity(x); };
  int worst = 0;
  for (int Y = 1; Y < 64; Y++) {
    int n = 0;  // three blocks, two columns, one row in a block
    for (int S = 0; S < 64; S++) {
      int ok = 1;
      for (int T = 0; T < 8; T++) {
        int p = 0;
        for (int i = 0; i < 2; i++)
          for (int b = 0, v = S >> 3 * i & 7; b < 3; b++, v = v & 4 ? 2 * v ^ 11 : 2 * v)
            p ^= Y >> (3 * i + b) & par(T & v);
        ok &= !p;
      }
      n += ok;
    }
    worst = max(worst, n);
  }
  printf("slots: a coefficient is preserved with probability at most %d/64 <= 8/64\n", worst);
  failed += worst > 8;
  worst = 0;
  for (int Y = 1; Y < 64; Y++) {
    int n = 0;  // three rows, two columns
    for (int S = 0; S < 64; S++)
      for (int m = 0; m < 512; m++) {
        int ok = 1;
        for (int u = 0; u < 3; u++)
          for (int v = 0; v < 3; v++) {
            int p = 0;
            for (int i = 0; i < 3; i++) p ^= m >> (3 * i + v) & par(S >> 2 * u & Y >> 2 * i & 3);
            ok &= !p;
          }
        n += ok;
      }
    worst = max(worst, n);
  }
  printf("key: a coefficient is preserved with probability at most %d/32768 <= 8192/32768\n", worst);
  failed += worst > 8192;
  int bad = 0;
  for (int it = 0; it < 100000; it++) {
    int n = 1 + R() % 12, total = 0, sum = 0, r = R() % 21 - 10;
    V x(n);
    for (int &y : x) total += y = 10 * (int)(R() % 3) - 10 - r;
    for (int i = 0; i < n; i++) {
      int s = 0, m = 999;
      for (int j = 0; j < n; j++) m = min(m, s += x[(i + j) % n]);
      sum += max(m, 0);
    }
    bad += sum != max(total, 0);
  }
  printf("walk: the identity for cyclic shifts fails for %d of 100000 sequences\n", bad);
  failed += bad;
}

int main() {
  network(0, 200, 78);
  network(1, 1, 44);
  network(4, 300, 341);
  network(7, 100, 66);
  network(8, 37, 55);
  slots(63828, 78);
  slots(63828, 215);
  slots(108400, 48);
  slots(182398, 84);
  slots(182398, 341);
  key(63744, 66);
  key(63744, 209);
  key(108288, 77);
  key(182272, 66);
  key(182272, 341);
  small();
  puts(failed ? "FAILED" : "all checks passed");
  return failed;
}
