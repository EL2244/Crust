/* A second implementation of ShannonKEM, for making test vectors. It is not constant-time, and it needs a
   little-endian machine. vectors.c includes this file.

   L is the id of the set, kb is k / 8, klen the length of the shared key and Kc the length of the chain. A word is a
   secret vector, a row of the message code an inner block, and a column a component. mar is the reliability of a row,
   and the cost of a pattern is the sum of its lengths plus eta times the greatest. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef u64 v8 __attribute__((vector_size(64))); /* one lane for each of 8 sponges */
typedef unsigned __int128 u128;
typedef short v32 __attribute__((vector_size(64))); /* one lane for each value of five bits */
#define FOR(i, n) for (int i = 0; i < (int)(n); i++)
#define BIT(s, n) ((s)[(n) >> 3] >> ((n) & 7) & 1)
#define FLIP(s, n) ((s)[(n) >> 3] ^= 1 << ((n) & 7))

enum { G = 232, HEAD = 32 + G };
static u8 L;
static int k, kb, ta, tb, la, lb, m, mb, Kc, R, M, nc, nf, pklen, ctlen, klen;
static int bb, bp, kap, slots;
static u128 cutla; /* b, its p, kappa, 2^b lb, and la ones */
static long lim[4] = {0, 0, 0, 5};
static const char *TEST[4] = {"B", "o", "c", "mu"};

static void die(const char *s) {
  fprintf(stderr, "error: %s\n", s);
  exit(1);
}
static void *mem(size_t n) {
  void *p = aligned_alloc(64, n = (n + 127) / 64 * 64);
  return memset(p, 0, n);
}
static void hex(const char *pre, const u8 *s, int n) {
  printf("%s", pre);
  FOR (i, n) printf("%02x", s[i]);
}

/* ---- Keccak, eight at a time ---- */
static void perm(v8 *s) {
  static const int ROT[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                              25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
  static u64 RC[24];
  if (!RC[0]) {
    u8 x = 1;
    FOR (r, 24)
      FOR (j, 7) {
        if (x & 1) RC[r] |= 1ULL << ((1 << j) - 1);
        x = x << 1 ^ (x >> 7) * 0x71;
      }
  }
  v8 a[25], b[25], c[5];
#define ALL(i, n) _Pragma("GCC unroll 25") FOR (i, n)
  ALL (i, 25) a[i] = s[i];
  FOR (r, 24) {
    ALL (x, 5) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    ALL (i, 25) {
      v8 e = c[(i + 1) % 5], t = a[i] ^ c[(i + 4) % 5] ^ (e << 1 | e >> 63);
      b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = i ? t << ROT[i] | t >> (64 - ROT[i]) % 64 : t;
    }
    ALL (i, 25) a[i] = b[i] ^ (~b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5]);
    a[0] ^= RC[r];
  }
  ALL (i, 25) s[i] = a[i];
}
/* lane j absorbs n bytes at in + j step (step 0: lane 0 only); the first squeeze permutes */
static void absorb(v8 *s, int rate, const u8 *in, int step, long n) {
  memset(s, 0, 25 * 64);
  for (long o = 0;; o += rate) {
    int last = n - o < rate;
    FOR (j, step ? 8 : 1) {
      u64 w[21] = {0};
      memcpy(w, in + j * step + o, last ? n - o : rate);
      if (last) ((u8 *)w)[n - o] ^= 0x1f, ((u8 *)w)[rate - 1] ^= 0x80;
      FOR (i, rate / 8) s[i][j] ^= w[i];
    }
    if (last) return;
    perm(s);
  }
}
/* n bytes of X(d, a | b | c); the id L follows d */
static void X(int d, u8 *out, long n, const void *a, long na, const void *b, long nb, const void *c, long nc) {
  int h = 1 + (d == 10 || d == 17 || d == 18 || d == 20 || d == 22 || d == 26 || d == 30);
  u8 *in = mem(h + na + nb + nc);
  v8 s[25];
  in[0] = d;
  in[1] = L;
  memcpy(in + h, a, na);
  if (nb) memcpy(in + h + na, b, nb);
  if (nc) memcpy(in + h + na + nb, c, nc);
  absorb(s, 136, in, 0, h + na + nb + nc);
  free(in);
  for (long o = 0; o < n; o += 8) {
    if (o % 136 == 0) perm(s);
    u64 w = s[o % 136 / 8][0];
    memcpy(out + o, &w, n - o < 8 ? n - o : 8);
  }
}
/* Tree(d, p, s) */
static u8 leaves[8][64];
static void tree(int d, u8 *out, int n, const u8 *p, int np, const u8 *s, long ns) {
  long w = (ns + 63) / 64;
  u8 *x = mem(7 + 8 * w), *y = mem(64 * w), h[7] = {L};
  memcpy(y, s, ns);
  FOR (l, 8) {
    x[0] = L;
    x[1] = l + 1;
    FOR (i, w) memcpy(x + 7 + 8 * i, y + 64L * i + 8 * l, 8);
    X(d, leaves[l], 64, x, 7 + 8 * w, 0, 0, 0, 0);
  }
  X(d, out, n, h, 7, p, np, leaves, 512);
  free(x);
  free(y);
}

/* ---- the matrix and the slot strings ---- */
static v8 *rows(const u8 *seed, const u32 *i) { /* eight long rows, k + 128 bits each */
  static __thread v8 out[4200];
  if (k > 64 * 4150) die("k too large");
  u8 in[8][46];
  v8 s[25];
  FOR (r, 8) in[r][0] = 26, in[r][1] = L, memcpy(in[r] + 2, seed, 40), memcpy(in[r] + 42, i + r, 4);
  absorb(s, 136, *in, 46, 46);
  for (int o = 0; o < k / 64 + 2; o += 17) perm(s), memcpy(out + o, s, 17 * 64);
  return out;
}

/* ---- words and keys ---- */
static void places(int t, int *p) { /* replaces t ranks by places; s holds the places taken, in order */
  int s[1024];
  FOR (j, t) {
    int a = 0, y = p[j];
    while (a < j && s[a] <= y) a++, y++;
    memmove(s + a + 1, s + a, 4 * (j - a));
    p[j] = s[a] = y;
  }
}
static int group(int t, int i) { return i == t / 8 - 1 ? 8 + t % 8 : 8; } /* gs */
static void ranks(const u8 *in, int t, int *p) { /* the ranks from 8 t bytes; products byte by byte */
  FOR (i, t / 8) {
    int gs = group(t, i);
    u8 x[120];
    memcpy(x, in + 64 * i, 8 * gs);
    for (int j = 8 * i; j < 8 * i + gs; j++) {
      u32 c = 0;
      FOR (b, 8 * gs) c += x[b] * (2 * k - j), x[b] = c, c >>= 8;
      p[j] = c;
    }
  }
}
static void measure(const int *p, long *st) { /* the four numbers of the check */
  static u8 mu[1 << 20], who[1 << 18];
  static int head[1 << 20], at[1 << 18], next[1 << 18];
  int many = 0;
  st[0] = 2 * k;
  st[1] = st[2] = st[3] = 0;
  FOR (n, la * ta) {
    int u = mu[p[n]]++;
    st[0] += u < 40 ? 1L << u : 0;
    if (u >= st[3]) st[3] = u + 1;
  }
  FOR (i, la) { /* list the holders of shared places, chained by place */
    int share[256] = {0}, from = many;
    FOR (j, ta) at[many + 1] = p[i * ta + j], many += mu[p[i * ta + j]] > 1;
    if (many - from > st[1]) st[1] = many - from;
    for (int n = from + 1; n <= many; n++) {
      who[n] = i;
      next[n] = head[at[n]];
      head[at[n]] = n;
      for (int h = next[n]; h; h = next[h])
        if (++share[who[h]] > st[2]) st[2]++;
    }
  }
  FOR (n, many) head[at[n + 1]] = 0;
  memset(mu, 0, 2 * k);
}
static int fails(const long *st) {
  int f = 0;
  FOR (t, 4) f |= (st[t] > lim[t]) << t;
  return f;
}
typedef struct {
  u8 az[120], seed[40], name[64], *pk;
  int try, *p;
  long first[4], last[4];
  u128 *T;
} Key;
static void expand(Key *K, int n) { /* n = 1 or 8 keys; try = -1: none passes */
  int nb = (la * ta + 16) / 17, open = n;
  u64 *x = mem(8 * 136L * nb);
  v8 s[25];
  u8 in[8][82];
  FOR (j, n) {
    in[j][0] = 16;
    in[j][1] = L;
    memcpy(in[j] + 2, K[j].az, 80);
    K[j].try = -1;
    if (!K[j].p) K[j].p = mem(4 * la * ta);
  }
  absorb(s, 136, *in, n > 1 ? 82 : 0, 82);
  perm(s);
  FOR (j, n)
    FOR (i, 5) {
      u64 w = s[i][j];
      memcpy(K[j].seed + 8 * i, &w, 8);
    }
  for (int r = 0; r < 100 && open; r++) {
    FOR (b, nb) {
      perm(s);
      FOR (j, n)
        FOR (i, 17) x[17L * (j * nb + b) + i] = s[i][j];
    }
#pragma omp parallel for if (k > 9999)
    FOR (j, n)
      if (K[j].try < 0)
        FOR (i, la) ranks((u8 *)(x + 17L * j * nb + ta * i), ta, K[j].p + i * ta), places(ta, K[j].p + i * ta);
    FOR (j, n)
      if (K[j].try < 0) {
        measure(K[j].p, K[j].last);
        if (!r) memcpy(K[j].first, K[j].last, sizeof K->last);
        if (!fails(K[j].last)) K[j].try = r, open--;
      }
  }
  free(x);
}
static int public(Key *K) { /* pk and the table from a, with the key check; 0 is an error */
  expand(K, 1);
  if (K->try < 0) return 0;
  int *at = mem(4 * la * ta), end[256], n = 0;
  u64 *bit = mem(8 * la * ta);
  free(K->pk);
  K->pk = mem(pklen);
  memcpy(K->pk, K->seed, 40);
  u8 *y = K->pk + 40;
  free(K->T);
  K->T = mem(16L * slots);
  FOR (i, la) {
    FOR (j, ta) {
      int x = K->p[i * ta + j];
      if (x < k)
        FLIP(y + i * kb, x);
      else
        at[n] = (x - k) / 64, bit[n++] = 1ULL << (x - k) % 64;
    }
    end[i] = n;
  }
#pragma omp parallel for schedule(dynamic, 64)
  FOR (r, kb + slots / 8) {
    u32 id[8];
    FOR (j, 8) id[j] = 8 * r + j;
    v8 *A = rows(K->seed, id);
    int e = 0;
    if (r >= kb)
      FOR (j, 8) K->T[id[j] - k] = ((u128)A[k / 64 + 1][j] << 64 | A[k / 64][j]) & cutla;
    FOR (i, la) {
      v8 a = {0};
      for (; e < end[i]; e++) a ^= A[at[e]] & bit[e];
      FOR (j, 8)
        if (r < kb)
          y[i * kb + r] ^= __builtin_parityll(a[j]) << j;
        else
          K->T[id[j] - k] ^= (u128)__builtin_parityll(a[j]) << i;
    }
  }
  free(at);
  free(bit);
  tree(19, K->name, 64, 0, 0, K->pk, pklen);
  FOR (i, la) {
    long w = -k;
    FOR (j, kb) w += 2 * __builtin_popcount(y[i * kb + j]);
    if (w * w > 512L * k) return 0;
  }
  return 1;
}

static u64 st; /* the generator SplitMix64, without its last step */
static u32 rnd(u32 n) {
  u64 z = st += 0x9e3779b97f4a7c15;
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
  z = (z ^ z >> 27) * 0x94d049bb133111eb;
  return (z >> 32) * n >> 32;
}
static u8 tag[80], sent[64], got[64], cells[4096], keep[16];
static u32 r[32]; /* a pair is written as 2^h2 e1 + e2 */
static void unhex(const char *s, u8 *o) {
  FOR (i, strlen(s) / 2) sscanf(s + 2 * i, "%2hhx", o + i);
}

/* ---- parameters and message code ---- */
typedef uint16_t u16;
typedef struct {
  int h, p, K, s0, eta, most, nmax, C[12][72], wide[12], high[12], mono;
  u32 q, *lg, *ex, pt[32]; /* pt: the point of a row */
  u16 *raw[32], *d[32];
  u32 *ord[32], pad[32], f[32];
  int mar[32]; /* by row: scores before and after the clamps, symbols in order */
} Lev;
static Lev V[3];
static int clip, flo, extra;
static u32 PADS[32], Y1[8][4096], Y2[8][4096];
static u128 *CB, *U; /* CB: T_n + N_n */
static u32 gf(u32 a, u32 b, int h, u32 p) {
  u32 r = 0;
  while (b) {
    if (b & 1) r ^= a;
    b >>= 1;
    a <<= 1;
    if (a >> h) a ^= 1u << h | p;
  }
  return r;
}
static u32 slowmul(Lev *v, u32 a, u32 b) { return gf(a, b, v->h, v->p); }
static u32 fmul(Lev *v, u32 a, u32 b) { return a && b ? v->ex[v->lg[a] + v->lg[b]] : 0; }
static u32 fdiv(Lev *v, u32 a, u32 b) { return a ? v->ex[v->lg[a] + v->q - v->lg[b]] : 0; }
static const char *parameters = "parameters.txt";
static void set(u8 id) { /* loads a parameter set */
  static char s[4000];
  int found = 0, l, at;
  u8 of;
  if (L == id) return;
  FILE *f = fopen(parameters, "r");
  if (!f) die("no parameters.txt");
  while (fgets(s, sizeof s, f)) {
    if (sscanf(s, "set %2hhx%n", &of, &at) == 1 && of == id) {
      if (sscanf(s + at, "%d %d %d %d %d %d %d %d %d %ld %ld %ld %d", &k, &ta, &tb, &la, &lb, &m, &Kc, &R, &clip, lim,
                 lim + 1, lim + 2, &klen) != 13)
        die("bad line");
      L = id;
      bb = 8;
      bp = 27;
      kb = k / 8;
      mb = (m + 7) / 8;
      nc = la * lb;
      nf = -nc & 7;
      M = nc / R;
      pklen = 40 + la * kb;
      ctlen = HEAD + lb * kb + (nc + 7) / 8;
      flo = M / 8;
      if (k % 64 || lb % R || lb < 5 * R || lb > 6 * R || R > 24 || ta < 8 || ta > 1000 || tb < 8 || tb > 1000 ||
          m > 264 || Kc < 1 || Kc > 65536 || la > 128 || nc > 32000)
        die("bad set");
      kap = lb / R;
      slots = lb << bb;
      cutla = ~(u128)0 >> (128 - la);
      free(CB);
      free(U);
      CB = mem(16L * slots);
      U = 0;
      FOR (j, kap)
        FOR (a, 1 << bb) Y1[j][a] = gf(a, j + 1, bb, bp), Y2[j][a] = gf(Y1[j][a], j + 1, bb, bp);
      found = 1;
    } else if (sscanf(s, "level %2hhx %d%n", &of, &l, &at) == 2 && of == id) {
      Lev *v = V + l;
      free(v->lg);
      free(v->ex);
      FOR (i, 32) free(v->raw[i]), free(v->d[i]), free(v->ord[i]);
      memset(v, 0, sizeof *v);
      found |= 1 << l;
      if (sscanf(s + at, "%d %d %d %d %d %d", &v->h, &v->p, &v->K, &v->s0, &v->eta, &v->most) != 6) die("bad line");
      int a = 1, x = 0;
      char *t = strchr(s, ':'), *e;
      for (; *t; t++)
        if (*t == ';')
          a++, x = 0;
        else if (*t >= '0' && *t <= '9')
          v->C[v->nmax = a][x++] = strtol(t, &e, 10), t = e - 1;
      v->mono = 1;
      FOR (i, 12)
        FOR (j, 71)
          if (v->C[i][j] < v->C[i][j + 1]) v->mono = 0;
      FOR (i, 12)
        FOR (j, 72)
          if (v->C[i][j]) {
            v->wide[i] = j + 1;
            if (v->C[i][j] > v->high[i]) v->high[i] = v->C[i][j];
          }
      FOR (p, v->p) {
        int split = 0;
        for (u32 g = 2; g < 2u << v->h / 2 && !split; g++) {
          u32 y = 1u << v->h | p; /* trial division */
          while (y && __builtin_clz(y) <= __builtin_clz(g)) y ^= g << (__builtin_clz(g) - __builtin_clz(y));
          split = !y;
        }
        if (!split) die("p is not the least");
      }
      v->q = (1u << v->h) - 1;
      v->lg = mem(4 * v->q + 4);
      v->ex = mem(12 * v->q + 12);
      for (u32 g = 2;; g++) {
        u32 y = 1, o = 0;
        do v->ex[o] = y, v->lg[y] = o++, y = slowmul(v, y, g);
        while (y > 1 && o < v->q);
        if (y == 1 && o == v->q) break;
        if (g > 200) die("x^h + p is not irreducible");
      }
      FOR (i, 2 * v->q) v->ex[v->q + i] = v->ex[i];
      FOR (i, R) v->raw[i] = mem(2L << v->h), v->d[i] = mem(2L << v->h), v->ord[i] = mem(4L << v->h);
    }
  }
  fclose(f);
  if (found != 7) die("no such set");
  extra = V[1].h * V[1].K + V[2].h * V[2].K - m;
  if (extra < 0 || m + extra > 512 || V[1].h != 8 || V[2].h != 16 || V[1].K > R - 2 || V[2].K > R - 2 ||
      V[1].nmax > 10 || V[2].nmax > 10)
    die("bad levels");
  u32 w[9] = {1};
  FOR (j, 8) w[j + 1] = slowmul(V + 2, w[j], 0x41cd);
  if (w[8] ^ w[4] ^ w[3] ^ w[1] ^ w[0]) die("omega is not a root");
  FOR (i, R) {
    V[1].pt[i] = i;
    FOR (j, 5)
      if (i >> j & 1) V[2].pt[i] ^= w[j];
  }
}
static void values(int l, const u8 *msg, u32 *val) { /* P(i), by slow multiplication */
  Lev *v = V + l;
  int o = l == 1 ? 0 : V[1].h * V[1].K;
  u32 c[32] = {0};
  FOR (x, v->h * v->K) c[x / v->h] |= (u32)BIT(msg, o + x) << x % v->h;
  FOR (i, R) {
    u32 y = 0;
    for (int j = v->K; j--;) y = slowmul(v, y, v->pt[i]) ^ c[j];
    val[i] = y;
  }
}
static void unvalues(int l, const u32 *val, u8 *msg) { /* adds the coefficients to msg */
  Lev *v = V + l;
  int K = v->K, o = l == 1 ? 0 : V[1].h * V[1].K;
  u32 c[33] = {0}, b[33] = {1}, w[32];
  FOR (j, K) {
    u32 y = 0, z = 0;
    for (int i = K; i--;) y = fmul(v, y, v->pt[j]) ^ c[i], z = fmul(v, z, v->pt[j]) ^ b[i];
    u32 q = fdiv(v, val[j] ^ y, z);
    FOR (i, K) c[i] ^= fmul(v, q, b[i]);
    for (int i = K; i >= 0; i--) b[i] = fmul(v, b[i], v->pt[j]) ^ (i ? b[i - 1] : 0);
  }
  FOR (x, v->h * K)
    if (c[x / v->h] >> x % v->h & 1) FLIP(msg, o + x);
  values(l, msg, w);
  if (memcmp(w, val, 4 * R)) die("values are not those of a polynomial");
}
static void numbers(const u8 *msg, u32 *r) {
  u32 a[32];
  u8 s[64] = {0};
  memcpy(s, msg, mb);
  values(1, s, a);
  values(2, s, r);
  FOR (i, R) r[i] |= a[i] << V[2].h;
}
static u8 OLD[4096];
static u32 valid, version; /* valid: the rows for which raw1 last ran */
static void rowdata(const u8 *tag) { /* pads and multipliers */
  valid = 0;
  FOR (i, R) {
    u32 n = slots + i, w[3];
    X(18, (u8 *)w, 12, tag, 80, &n, 4, 0, 0);
    PADS[i] = w[0];
    V[2].pad[i] = w[0] & V[2].q;
    V[1].pad[i] = w[0] >> V[2].h & V[1].q;
    V[1].f[i] = 1 + w[1] % V[1].q;
    V[2].f[i] = 1 + w[2] % V[2].q;
  }
}
static u128 mask(const u8 *tag, u32 n) {
  u128 w[8];
  u32 z = n / 64 * 8 + n % 8;
  X(18, (u8 *)w, 128, tag, 80, &z, 4, 0, 0);
  return w[n / 8 % 8] & cutla;
}
static void book(const u8 *tag, const u128 *T) { /* adds all masks, eight at a time */
  valid = 0;
  version++;
  FOR (z, slots / 64) {
    u8 in[8][86];
    v8 s[25];
    FOR (j, 8) {
      u32 n = 8 * z + j;
      in[j][0] = 18;
      in[j][1] = L;
      memcpy(in[j] + 2, tag, 80);
      memcpy(in[j] + 82, &n, 4);
    }
    absorb(s, 136, *in, 86, 86);
    perm(s);
    FOR (j, 64) CB[64 * z + j] = T[64 * z + j] ^ (((u128)s[j / 8 * 2 + 1][j % 8] << 64 | s[j / 8 * 2][j % 8]) & cutla);
  }
}
static void kept(void) { /* T_n + N_n of a decode line */
  u8 two = 2;
  u128 w;
  memcpy(&w, keep, 16);
  valid = 0;
  version++;
  if (!U) U = mem(16L * slots), X(0, (u8 *)U, 16L * slots, &L, 1, &two, 1, 0, 0);
  FOR (n, slots) CB[n] = U[n] & w & cutla;
}
static u32 slot(u32 r, int c) {
  u32 q = (1 << bb) - 1, y = c + 1;
  return (r & q) ^ gf(r >> bb & q, y, bb, bp) ^ gf(r >> 2 * bb, gf(y, y, bb, bp), bb, bp);
}
static void slotsof(int i, u32 w, u32 *n) { /* the numbers of the slots of a pair in row i */
  u32 r = slowmul(V + 1, V[1].f[i], w >> V[2].h) << V[2].h | slowmul(V + 2, V[2].f[i], w & V[2].q);
  FOR (c, kap) n[c] = (kap * i + c) << bb | slot(r, c);
}
static u128 column(const u8 *g, int j) {
  int o = j * la;
  u128 w;
  memcpy(&w, g + o / 8, 16);
  if (o % 8) w = w >> o % 8 | (u128)g[o / 8 + 16] << (128 - o % 8);
  return w & cutla;
}
static int weight(u128 w) { return __builtin_popcountll(w) + __builtin_popcountll(w >> 64); }

/* ---- scores and orders ---- */
typedef v32 List[128];
static List *lists(const u8 *g, int i) { /* the distances of all slots in the columns of row i */
  static __thread List D[8];
  static __thread u128 was[8];
  static __thread u32 ver[8], at[8];
  FOR (c, kap) {
    u128 w = column(g, kap * i + c);
    if (w == was[c] && ver[c] == version && at[c] == (u32)i) continue;
    was[c] = w;
    ver[c] = version;
    at[c] = i;
    FOR (a, 1 << bb) D[c][a / 32][a % 32] = weight(w ^ CB[(kap * i + c) << bb | a]);
  }
  return D;
}
static inline __attribute__((always_inline)) void sumsn(const int n, List *D, u32 hi, v32 *o) {
  const v32 lane = {0,  1,  2,  3,  4,  5,  6,  7,  8,  9,  10, 11, 12, 13, 14, 15,
                    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31};
  v32 x[8];
  int s[8];
  ALL (c, n) s[c] = Y1[c][hi & ((1 << bb) - 1)] ^ Y2[c][hi >> bb], x[c] = lane ^ (short)(s[c] & 31), s[c] >>= 5;
  FOR (a, 1 << (bb - 5)) {
    v32 t = {0};
    ALL (c, n) t += __builtin_shuffle(D[c][a ^ s[c]], x[c]);
    v32 lt = t < o[a];
    o[a] = (t & lt) | (o[a] & ~lt);
  }
}
static void sums(List *D, u32 hi, v32 *o) { /* lowers o[c0] to the distance of r = c0 + 2^b hi */
#define N(n)                                                                                                           \
  case n:                                                                                                              \
    sumsn(n, D, hi, o);                                                                                                \
    break;
  switch (kap) { N(1) N(2) N(3) N(4) N(5) N(6) N(7) N(8) }
#undef N
}
#ifdef __AVX512BW__
#include <immintrin.h>
/* The same minima in bytes, for h2 >= b: by[E] for r = 2^h2 E + .., left as it is where the byte sum reaches 255.
   c0 is replaced by the slot in column 0; the values of hi are grouped by bits 4, 5 of their shifts. */
#define SHIFT(c, hi) (Y1[c][(hi) & q] ^ Y2[c][(hi) >> bb] ^ Y1[0][(hi) & q] ^ Y2[0][(hi) >> bb])
static inline __attribute__((always_inline)) void kernel(const int n, __m512i (*B)[4][64], const u32 *his, int many,
                                                         __m512i *acc) {
  const __m512i lane = _mm512_broadcast_i32x4(_mm_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
  int nb = 1 << (bb - 6), in = V[2].h - bb, q = (1 << bb) - 1;
  FOR (z, many) {
    u32 hi = his[z], s[8];
    __m512i x[8], *p[8], best = acc[hi >> in];
    ALL (c, n) {
      u32 y = SHIFT(c, hi);
      x[c] = lane ^ _mm512_set1_epi8(y & 15);
      p[c] = B[c][y >> 4 & 3];
      s[c] = y >> 6;
    }
    FOR (a, nb) {
      __m512i t = B[0][0][a];
      ALL (c, n)
        if (c) t = _mm512_adds_epu8(t, _mm512_shuffle_epi8(p[c][a ^ s[c]], x[c]));
      best = _mm512_min_epu8(best, t);
    }
    acc[hi >> in] = best;
  }
}
static void quick(List *D, u16 *by) {
  static __m512i B[8][4][64], two[2][4096];
  static u32 *his, id;
  int n = kap, all = 1 << (V[1].h + V[2].h - bb), base = 0, q = (1 << bb) - 1;
  if (V[2].h < bb || n < 5 || n > 6 || getenv("PLAIN")) return;
  if (id != L) {
    u32 *at = mem(4 * 65538);
    id = L;
    free(his);
    his = mem(4 * all);
    FOR (pass, 2) {
      FOR (hi, all) {
        u32 y = 0;
        FOR (c, n) y = y << 2 | (SHIFT(c, hi) >> 4 & 3);
        if (pass)
          his[at[y]++] = hi;
        else
          at[y + 1]++;
      }
      if (!pass)
        FOR (y, 65536) at[y + 1] += at[y];
    }
    free(at);
  }
  FOR (c, n) {
    short *d = (short *)D[c], low = 999;
    FOR (a, 1 << bb)
      if (d[a] < low) low = d[a];
    base += low;
    FOR (v, 4)
      FOR (a, 1 << bb) ((u8 *)B[c][v])[a] = d[a ^ v << 4] - low;
  }
  FOR (j, 2) memset(two[j], 255, 64 << V[1].h);
#pragma omp parallel for if (all > 1 << 14)
  FOR (j, 2)
    if (n == 5)
      kernel(5, B, his + j * all / 2, all / 2, two[j]);
    else
      kernel(6, B, his + j * all / 2, all / 2, two[j]);
  FOR (E, 1 << V[1].h) {
    int low = 255;
    FOR (j, 128) {
      int y = ((u8 *)(two[j & 1] + E))[j / 2];
      if (y < low) low = y;
    }
    if (low < 255) by[E] = base + low;
  }
}
#else
static void quick(List *D, u16 *by) {}
#endif
static void raw1(const u8 *g, int i) { /* least distance for each upper symbol */
  int h1 = V[1].h, h2 = V[2].h, in = h2 > bb ? h2 - bb : 0;
  List *D = lists(g, i);
  u16 by[4096];
  memset(by, 0x7f, sizeof by);
  quick(D, by);
#pragma omp parallel for schedule(dynamic) if (h1 + h2 > 21)
  FOR (job, 1 << (h1 + h2 - bb - in))
    if (h2 < bb || by[job] == 0x7f7f) {
      List t;
      memset(t, 0x7f, 2 << bb);
      FOR (lo, 1 << in) sums(D, job << in | lo, t);
      FOR (a, 1 << bb) {
        u32 E = ((u32)job << (in + bb) | a) >> h2;
        if (t[a / 32][a % 32] < by[E]) by[E] = t[a / 32][a % 32];
      }
    }
  FOR (e, 1 << h1) V[1].raw[i][e] = by[fmul(V + 1, V[1].f[i], e)];
  valid |= 1u << i;
  for (int c = i * M; c < i * M + M; c++)
    if (BIT(g, c) != BIT(OLD, c)) FLIP(OLD, c);
}
static u16 *lower(const u8 *g, int i, u32 upper) { /* the distances of the pairs with this upper symbol, by f_2 e2 */
  static __thread u16 *t;
  int h2 = V[2].h, in = h2 > bb ? h2 - bb : 0;
  u32 r = fmul(V + 1, V[1].f[i], upper) << h2;
  List *D = lists(g, i);
  if (!t) t = mem(2 << 22);
  memset(t, 0x7f, 2 << (bb + in));
  FOR (lo, 1 << in) sums(D, r >> bb | lo, (v32 *)(t + (lo << bb)));
  return t + (r & ((1 << bb) - 1));
}
static void raw2(const u8 *g, int i, u32 upper, u16 *out) {
  int h2 = V[2].h, half = h2 / 2;
  u32 a[2048], b[2048];
  u16 *t = lower(g, i, upper);
  FOR (x, 1 << half) a[x] = fmul(V + 2, V[2].f[i], x);
  FOR (x, 1 << (h2 - half)) b[x] = fmul(V + 2, V[2].f[i], x << half);
  FOR (y, 1 << (h2 - half))
    FOR (x, 1 << half) out[y << half | x] = t[a[x] ^ b[y]];
}
static int MIN(int a, int b) { return a < b ? a : b; }
static int MAX(int a, int b) { return a > b ? a : b; }
static void order(int l, int i) { /* clamps, sort by score and then by e XOR pad, reliability */
  Lev *v = V + l;
  u16 *d = v->d[i];
  static __thread u32 at[32002];
  memset(at, 0, 4 * (M + 2));
  FOR (e, v->q + 1) at[1 + (d[e] = l == 1 ? MIN(MAX(v->raw[i][e], flo), clip) : v->raw[i][e])]++;
  FOR (s, M) at[s + 1] += at[s];
  FOR (y, v->q + 1) {
    u32 e = y ^ v->pad[i];
    v->ord[i][at[d[e]]++] = e;
  }
  v->mar[i] = MIN(d[v->ord[i][1]], v->s0) - MIN(d[v->ord[i][0]], v->s0);
}
static int len(u32 x) { return x ? 32 - __builtin_clz(x) : 0; }

/* ---- search over patterns.  any = 1: every pattern that is allowed under some order of rows with equal reliabilities;
   any = 0: the one order given by tie[].  prune = 0 visits every allowed pattern.
   Of equal sums the first pattern in the natural order wins: by place, 0 for erased, else 1 + the index. ---- */
typedef struct {
  int sum;
  u32 v[32];
} Cand;
static Cand best;
static u32 first[32];
static int tied, thr, prune, any, row[32], tie[32], gap[32], stop;
static long visits, budget = 1L << 30;
static u32 later[32], latermax[32], *ldelta[32];
static u16 *ds[32];
static Lev *S;
typedef struct {
  int ne, e[32], kp[32], s[12], n, C, ready;
  u32 E, lc[32][32], idx[32], base[32];
  long seen;
} Job;
static void leaf(Job *j, int sum, const u32 *val) {
  j->seen++;
  FOR (a, j->ne) {
    sum += S->d[row[j->e[a]]][val[a]] - ds[j->e[a]][0];
    if (prune && sum > thr) return;
  }
  if (sum > thr) return;
  Cand c = {sum, {0}};
  FOR (a, S->K) c.v[row[j->kp[a]]] = S->ord[row[j->kp[a]]][j->idx[j->kp[a]]];
  FOR (a, j->ne) c.v[row[j->e[a]]] = val[a];
  u32 pat[32] = {0};
  FOR (a, S->K) pat[j->kp[a]] = 1 + j->idx[j->kp[a]];
#pragma omp critical
  {
    int a = 0;
    while (a < R - 1 && pat[a] == first[a]) a++;
    if (sum < thr)
      tied = 0;
    else if (sum == thr && memcmp(&best, &c, sizeof c))
      tied = 1;
    if (sum < thr || (sum == thr && pat[a] < first[a])) best = c, thr = sum, memcpy(first, pat, sizeof pat);
  }
}
static void indices(Job *j, int a, int sl, int mx, int sum, const u32 *val) {
  if (a == j->n) {
    leaf(j, sum, val);
    return;
  }
  int p = j->s[a], rest = 0;
  u32 nv[32];
  for (int b = a + 1; b < j->n; b++) rest += gap[j->s[b]];
  for (u32 x = 1; x <= S->q; x++) {
    int w = len(x), t = sum + ds[p][x] - ds[p][0];
    if (w > S->most || sl + w + j->n - a - 1 + S->eta * MAX(mx, w) > j->C || (prune && t + rest > thr)) break;
    FOR (b, j->ne) nv[b] = val[b] ^ S->ex[ldelta[p][x] + j->lc[p][b]];
    j->idx[p] = x;
    indices(j, a + 1, sl + w, MAX(mx, w), t, nv);
  }
  j->idx[p] = 0;
}
static u32 logdiff[32][32], logtop[32];
static int
lagrange(Job *j,
         int sum) { /* values in the erased rows; with sum > 0 it stops as soon as the pattern with n = 0 is too far */
  u32 A[24] = {0};
  j->ready = 1;
  FOR (b, S->K)
    FOR (a, 24) A[a] += logdiff[j->kp[b]][a];
  FOR (fold, 2)
    FOR (a, 24) A[a] = (A[a] & S->q) + (A[a] >> S->h);
  FOR (b, j->ne) {
    int e = j->e[b];
    j->base[b] = 0;
    FOR (a, S->K) {
      int p = j->kp[a];
      u32 y = A[e] + 2 * S->q - A[p] - logdiff[p][e];
      y = (y & S->q) + (y >> S->h);
      j->lc[p][b] = y;
      if (logtop[p] < S->q) j->base[b] ^= S->ex[y + logtop[p]];
    }
    if (sum && (sum += S->d[row[e]][j->base[b]] - ds[e][0]) > thr) return 0;
  }
  return 1;
}
static void subsets(Job *j, int from, int n, u32 marked, int sum, int low) {
  u32 unmarked = ~marked & ((1u << R) - 1);
  int a = __builtin_ctz(marked), b = __builtin_ctz(marked & (marked - 1)), more = 0;
  int x = __builtin_popcount(unmarked & later[a]) + __builtin_popcount(unmarked & later[b]);
  for (int y = 1; n + y <= S->nmax; y++)
    more |= x - 2 * y < S->wide[n + y]; /* a further index lowers x by two at most */
  if (n) {
    j->C = S->C[n][x];
    j->n = n;
    if (!S->mono)
      for (int y = __builtin_popcount(unmarked & latermax[a]) + __builtin_popcount(unmarked & latermax[b]); y > x; y--)
        j->C = MAX(j->C, S->C[n][y]);
    if (j->C >= n + S->eta && (j->ready || lagrange(j, 0))) indices(j, 0, 0, 0, sum, j->base);
  }
  if (more)
    for (a = from; a < S->K; a++) {
      int p = j->kp[a];
      if (!(prune && low + gap[p] > thr)) j->s[n] = p, subsets(j, a + 1, n + 1, marked | 1u << p, sum, low + gap[p]);
    }
}
static u32 *sets(int ne, int *n) {
  static u32 *keep[32][32];
  static int size[32][32];
  if (keep[R][ne]) return *n = size[R][ne], keep[R][ne];
  int c = 0, cap = 1024;
  u32 *s = malloc(4 * cap);
  for (u32 w = 0; w < 1u << R; w++)
    if (__builtin_popcount(w) == ne) {
      if (c == cap) s = realloc(s, 4 * (size_t)(cap *= 2));
      s[c++] = w;
    }
  *n = size[R][ne] = c;
  return keep[R][ne] = s;
}
static int search(int l, int any_, int prune_) { /* returns 0 if it gave up */
  S = V + l;
  any = any_;
  prune = prune_;
  thr = 1 << 30;
  tied = visits = stop = 0;
  int sum = 0, n, top = 1 << MIN(S->most, S->h);
  FOR (i, R) {
    int a = i;
    for (; a && (S->mar[row[a - 1]] < S->mar[i] || (S->mar[row[a - 1]] == S->mar[i] && tie[row[a - 1]] > tie[i])); a--)
      row[a] = row[a - 1];
    row[a] = i;
  }
  FOR (a, R) {
    u32 *o = S->ord[row[a]];
    later[a] = latermax[a] = 0;
    FOR (b, R)
      later[a] |= (u32)(any ? S->mar[row[b]] < S->mar[row[a]] : b > a) << b,
          latermax[a] |= (u32)(any ? S->mar[row[b]] <= S->mar[row[a]] : b > a) << b;
    ds[a] = realloc(ds[a], 2 * top + 8);
    ldelta[a] = realloc(ldelta[a], 4 * top + 8);
    FOR (x, MIN(top + 1, S->q + 1)) ds[a][x] = S->d[row[a]][o[x]], ldelta[a][x] = S->lg[o[x] ^ o[0]];
    logtop[a] = o[0] ? S->lg[o[0]] : S->q;
    FOR (b, R) logdiff[a][b] = a == b ? 0 : S->lg[S->pt[row[a]] ^ S->pt[row[b]]];
    gap[a] = ds[a][1] - ds[a][0];
    sum += ds[a][0];
  }
  u32 *E = sets(R - S->K, &n);
  FOR (pass, 2)
#pragma omp parallel for schedule(dynamic, 32) if (n > 200 || S->h > 12)
    FOR (z, n)
      if (!stop) {
        Job j;
        int nk = 0;
        j.ne = j.seen = j.ready = 0;
        j.E = E[n - 1 - z];
        memset(j.idx, 0, sizeof j.idx);
        for (u32 u = j.E; u; u &= u - 1) j.e[j.ne++] = __builtin_ctz(u);
        for (u32 u = j.E ^ ((1u << R) - 1); u; u &= u - 1) j.kp[nk++] = __builtin_ctz(u);
        if (pass)
          subsets(&j, 0, 0, j.E, sum, sum);
        else if (lagrange(&j, prune ? sum : 0))
          leaf(&j, sum, j.base);
#pragma omp atomic
        visits += j.seen;
        if (any && visits > budget) stop = 1;
      }
  return !stop;
}

/* ---- is a given polynomial allowed?  Written apart from the search, row by row as in the paper. ---- */
enum {
  TRUE_,
  NOPAD,
  OTHERPAD,
  TIEF,
  TIEG,
  REVPAD,
  NOCUT,
  S0UP,
  S0DOWN,
  UNSORTED,
  RISING,
  XFIRST,
  XTWICE,
  XERASED,
  XINDEX,
  NOETA,
  LENLOW,
  NOMOST,
  CUP,
  CDOWN,
  RULES,
  NOCLIP = RULES,
  NOFLOOR,
  CLIP1,
  FLOOR1,
  ZEROBITS,
  ALLRULES
};
static const char *WRONG[] = {"",
                              "no-pad",
                              "other-pad",
                              "ties-by-(f e)+pad",
                              "ties-by-f(e+pad)",
                              "reversed-pad",
                              "no-cut",
                              "s0+2",
                              "s0-2",
                              "unsorted",
                              "rising",
                              "x-first-only",
                              "x-first-twice",
                              "marked=erased",
                              "marked=index",
                              "no-eta",
                              "length-1",
                              "no-most",
                              "C+1",
                              "C-1",
                              "no-clip",
                              "no-floor",
                              "clip+-1",
                              "floor+-1",
                              "dropped-bits-zero"};
static u32 caught[3];
typedef struct {
  int ways, n, x, cost, mixed, slack;
} Way; /* ways: erasures that give an allowed pattern; mixed: they differ in n, x or cost */
/* worst = 0: allowed under some order of equal reliabilities; 1: under every order */
static Way allowed(Lev *v, const int *ln, const int *mar, int worst, int rule) {
  Way w = {0, 0, 0, 0, 0, -999};
  int ns;
  u32 *E = sets(R - v->K, &ns), some = 0;
  FOR (i, R) some |= (u32) !!ln[i] << i;
  FOR (z, ns) {
    int n = 0, sl = 0, mx = 0, g1 = -9999, g2 = -9999, lo = 0, hi = 0, c;
    if (__builtin_popcount(some & ~E[z]) > v->nmax) continue;
    for (u32 u = some & ~E[z]; u; u &= u - 1)
      c = ln[__builtin_ctz(u)] - (rule == LENLOW), n++, sl += c, mx = MAX(mx, c);
    int cost = sl + (rule == NOETA ? 0 : v->eta * mx);
    if ((mx > v->most && rule != NOMOST) || cost > v->high[n] + 1) continue;
    FOR (i, R) {
      int er = E[z] >> i & 1;
      if (rule == XERASED ? er : rule == XINDEX ? !er && ln[i] : er || ln[i]) {
        if (mar[i] > g1)
          g2 = g1, g1 = mar[i];
        else if (mar[i] > g2)
          g2 = mar[i];
      }
    }
    if (rule == XFIRST) g2 = -9999;
    if (rule == XTWICE) g2 = g1;
    FOR (i, R)
      if (!(E[z] >> i & 1) && !ln[i]) lo += (mar[i] < g1) + (mar[i] < g2), hi += (mar[i] <= g1) + (mar[i] <= g2);
    c = v->C[n][lo];
    for (int x = lo; x <= hi; x++) c = worst ? MIN(c, v->C[n][x]) : MAX(c, v->C[n][x]);
    if (c) c += (rule == CUP) - (rule == CDOWN);
    if (n && (cost > c || !c)) continue;
    if ((w.ways++ && (w.n != n || w.x != lo || w.cost != cost)) || lo != hi) w.mixed = 1;
    w.n = n;
    w.x = lo;
    w.cost = cost;
    w.slack = MAX(w.slack, n ? c - cost : 999);
  }
  return w;
}
static u32 padof(int l, int i, int rule) {
  u32 q = V[l].q, p = V[l].pad[i];
  return rule == NOPAD ? 0 : rule == REVPAD ? p ^ q : rule == OTHERPAD ? PADS[i] >> (l == 1 ? 0 : V[2].h) & q : p;
}
static u32 indexof(int l, int i, u32 s, int rule) {
  u32 p = padof(l, i, rule), n = 0;
  u16 *d = V[l].d[i];
  if (rule == TIEF || rule == TIEG) {
    u32 f = V[l].f[i], y = rule == TIEF ? p : fmul(V + l, f, p), z = fmul(V + l, f, s) ^ y;
    FOR (e, V[l].q + 1) n += d[e] < d[s] || (d[e] == d[s] && (fmul(V + l, f, e) ^ y) < z);
    return n;
  }
  FOR (e, V[l].q + 1) n += d[e] < d[s] || (d[e] == d[s] && (e ^ p) < (s ^ p));
  return n;
}
static Way way(int l, const u32 *val, int worst, int rule) {
  Lev *v = V + l;
  int ln[32], mar[32], s0 = rule == NOCUT ? 9999 : v->s0 + 2 * (rule == S0UP) - 2 * (rule == S0DOWN);
  FOR (i, R) {
    ln[i] = len(indexof(l, i, val[i], rule));
    int g = MIN(v->d[i][v->ord[i][1]], s0) - MIN(v->d[i][v->ord[i][0]], s0);
    mar[i] = rule == UNSORTED ? -i : rule == RISING ? -g : g;
  }
  return allowed(v, ln, mar, worst, rule);
}
static int total(int l, const u32 *val) {
  int s = 0;
  FOR (i, R) s += V[l].d[i][val[i]];
  return s;
}
static Cand ANS[3];
/* one level on the stored scores.  how 0: one order, pruned; 1: returns 1 only if every way to break ties gives this answer; 2: one order, every pattern */
static int solve(int l, int how) {
  int ok = search(l, how == 1, how != 2);
  ANS[l] = best;
  if (how != 1) return 1;
  if (!ok || tied) return 0;
  if (total(l, best.v) != best.sum || !way(l, best.v, 0, 0).ways) die("search and rule disagree");
  return way(l, best.v, 1, 0).ways > 0;
}
static void score1(const u8 *g) { /* rows that did not change are not scored again */
  FOR (i, R) {
    int ch = !(valid >> i & 1);
    for (int c = i * M; c < i * M + M && !ch; c++) ch = BIT(g, c) != BIT(OLD, c);
    if (ch) raw1(g, i);
    order(1, i);
  }
}
static void score2(const u8 *g, const u32 *up) {
#pragma omp parallel for schedule(dynamic) if (V[2].h > 12)
  FOR (i, R) raw2(g, i, up[i], V[2].raw[i]), order(2, i);
}
static u8 MSG[64];
static int dropped; /* the number of ones among the dropped bits */
static void message(void) {
  memset(MSG, 0, 64);
  unvalues(1, ANS[1].v, MSG);
  unvalues(2, ANS[2].v, MSG);
  dropped = 0;
  FOR (x, extra)
    if (BIT(MSG, m + x)) FLIP(MSG, m + x), dropped++;
}
static long seen[3];
static int ties[3];
static int whole(const u8 *g, int how) { /* CB, pads and multipliers are set; the answer goes to MSG */
  score1(g);
  if (!solve(1, how)) return 0;
  seen[1] = visits;
  ties[1] = tied;
  score2(g, ANS[1].v);
  if (!solve(2, how)) return 0;
  seen[2] = visits;
  ties[2] = tied;
  message();
  return 1;
}
static int decode(const u128 *T, const u8 *tag, const u8 *g, u8 *msg,
                  int how) { /* 1: the answer is the same under every tie rule */
  rowdata(tag);
  book(tag, T);
  int forced = how && whole(g, 1);
  if (!forced) whole(g, 0);
  memcpy(msg, MSG, mb);
  return forced;
}

/* ---- Encrypt, Decaps ---- */
static void chain(const u8 *seed, const u8 *sm, u8 *o) { /* o = link_1 | share_1 | link_Kc | sigma */
  u8 x[54] = {0};
  memset(o + 78, 0, 26); /* x = j | link | share */
  FOR (j, Kc) {
    x[0] = j;
    x[1] = j >> 8;
    X(30, x + 2, 52, seed, 40, sm, 32 + mb, x, 28);
    if (!j) memcpy(o, x + 2, 52);
    FOR (i, 26) o[78 + i] ^= x[28 + i];
  }
  memcpy(o + 52, x + 2, 26);
}
/* the core ciphertext; sm = salt | message; own: compute the cells from the secret words and not from pk */
static void enc(const Key *K, const u8 *sm, int own, u8 *ct, u8 *inner) {
  int n = 40 + G + 8 * lb * tb + 1, p[1024];
  u8 *x = mem(n), *cells = ct + HEAD + lb * kb, *w = mem(kb);
  u32 r[32], sl[256];
  v8 *sum = mem(8 * kb);
  u8 ch[104];
  chain(K->seed, sm, ch);
  X(17, x, n, K->seed, 40, sm, 32 + mb, ch + 78, 26);
  memset(ct, 0, ctlen);
  memcpy(inner, x, 40);
  memcpy(ct, sm, 32);
  memcpy(ct + 32, x + 40, G);
  ct[ctlen - 1] = x[n - 1] & 0xff00 >> nf; /* the fill bits */
  numbers(sm + 32, r);
  rowdata(ct + 32);
  FOR (i, R) slotsof(i, r[i], sl + kap * i);
  FOR (j, lb) {
    u8 *z = ct + HEAD + j * kb;
    u32 id[1024] = {0};
    int h = 0;
    ranks(x + 40 + G + 8 * j * tb, tb, p);
    places(tb, p);
    memset(sum, 0, 8 * kb);
    memset(w, 0, kb);
    FOR (i, tb)
      if (p[i] >= k) id[h++] = p[i] - k, FLIP(w, p[i] - k);
    for (int i = 0; i < h; i += 8) {
      v8 *A = rows(K->seed, id + i), on = (v8)((v8){0, 1, 2, 3, 4, 5, 6, 7} < (u64)(h - i));
      FOR (c, k / 64) sum[c] ^= A[c] & on;
    }
    FOR (c, k / 64) {
      u64 t = 0;
      FOR (i, 8) t ^= sum[c][i];
      memcpy(z + 8 * c, &t, 8);
    }
    u32 one[8] = {k + sl[j]};
    v8 *B = rows(K->seed, one);
    u128 dn = ((u128)B[k / 64 + 1][0] << 64 | B[k / 64][0]) ^ mask(ct + 32, sl[j]);
    FOR (i, la) {
      int c = j * la + i, b = dn >> i & 1;
      if (own)
        FOR (e, ta) {
          int q = K->p[i * ta + e];
          b ^= q < k ? BIT(w, q) : BIT(z, q - k);
        }
      else
        FOR (e, h) b ^= BIT(K->pk + 40 + i * kb, id[e]);
      if (b) FLIP(cells, c);
    }
    FOR (i, tb)
      if (p[i] < k) FLIP(z, p[i]);
    FOR (c, kb) z[c] ^= B[c / 8][0] >> c % 8 * 8;
  }
  free(x);
  free(w);
  free(sum);
}

static void out(const Key *K, const u8 *secret, const u8 *ct, u8 *key) { /* ct is a core ciphertext */
  u8 dg[56];
  tree(24, dg, 56, K->name, 64, ct, ctlen);
  X(20, key, klen, secret, 40, ct, 32, dg, 56);
}
static void relabel(const Key *K, u8 *ct) {
  FOR (i, 64) ct[200 + i] ^= K->name[i];
}
static void encaps(const Key *K, const u8 *sm, u8 *ct, u8 *key) {
  u8 inner[40];
  enc(K, sm, 0, ct, inner);
  out(K, inner, ct, key);
  relabel(K, ct);
}
static int decaps(const Key *K, const u8 *in, u8 *key, int how) { /* 1: accepted; 2: Decode was forced */
  u8 *ct = mem(ctlen), *c2 = mem(ctlen), cells[4096] = {0}, sm[96], inner[40];
  memcpy(ct, in, ctlen);
  relabel(K, ct);
  memcpy(cells, ct + HEAD + lb * kb, (nc + 7) / 8);
  memcpy(sm, ct, 32);
  FOR (j, lb)
    FOR (i, la)
      FOR (e, ta) {
        int q = K->p[i * ta + e];
        if (q >= k && BIT(ct + HEAD + j * kb, q - k)) FLIP(cells, j * la + i);
      }
  int forced = decode(K->T, ct + 32, cells, sm + 32, how);
  enc(K, sm, 1, c2, inner);
  int same = !memcmp(ct, c2, ctlen);
  out(K, same ? inner : K->az + 80, ct, key);
  free(ct);
  free(c2);
  return same | forced << 1;
}
static int trip(const Key *K, const u8 *sm, u8 *ct,
                u8 *key) { /* Encaps, then Decaps: 1 if forced and the keys are equal */
  u8 k2[64];
  encaps(K, sm, ct, key);
  return decaps(K, ct, k2, 1) == 3 && !memcmp(key, k2, klen);
}
static int keygen(Key *K, u8 *ct) { /* the trial: bytes 0xb1, message bits from m on cleared */
  u8 sm[96], key[64];
  memset(sm, 0xb1, 96);
  if (m % 8) sm[31 + mb] &= (1 << m % 8) - 1;
  return public(K) && trip(K, sm, ct, key);
}
