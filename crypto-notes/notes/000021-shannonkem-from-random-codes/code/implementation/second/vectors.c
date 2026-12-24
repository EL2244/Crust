/* Makes the test vectors in ../vectors, whose README describes the lines.

       gcc -O3 -march=native -fopenmp vectors.c -o vectors -lm

       ./vectors kat ID         vector 0 (more for a toy set), then the flip, core, other, stored, row, tree, chain
                                and coins lines
       ./vectors kat ID I       vector I alone
       ./vectors tries ID       vectors at the bounds of the overlap test
       ./vectors sample ID      sample lines
       ./vectors count ID       the patterns and point lines
       ./vectors decode ID      decode lines; CPU=n allows n seconds for finding each case
       ./vectors limits ID      decode lines at and just over every entry of the tables C
       ./vectors ties ID        tie lines
       ./vectors check < FILE   decodes every decode or tie line again and compares the messages
       ./vectors replay < FILE  the same in one fast pass, printing the lines that differ

   ID is the id of a set, in hexadecimal. The sets are read from parameters.txt, or from the file given first with -p.
   Lines go to stdout, and what each line shows goes to stderr. PLAIN=1 switches the byte-wide scoring off. */
#include "kem.c"

/* ---- vectors ---- */
static void vec(u32 i, u8 c, u8 *o, int n) { X(0, o, n, &L, 1, &i, 4, &c, 1); }
static void veckey(u32 i, Key *K) {
  u8 s[48];
  vec(i, 0, s, 48);
  X(21, K->az, 120, &L, 1, s, 48, 0, 0);
}
static Key KEY;
static u8 *CT;
static int load(u32 i, u8 *key) {
  u8 sm[96];
  veckey(i, &KEY);
  vec(i, 1, sm, 32 + mb);
  if (m % 8) sm[31 + mb] &= (1 << m % 8) - 1;
  return keygen(&KEY, CT) && trip(&KEY, sm, CT, key);
}
static void refused(const char *pre) { /* ends a line with the output of Decaps for CT */
  u8 key[64];
  if (decaps(&KEY, CT, key, 0) & 1) die("changed ciphertext accepted");
  hex(pre, key, klen);
  puts("");
}
static int kat(u32 i, const char *why) {
  u8 key[64], h[16];
  long *a = KEY.first, *b = KEY.last;
  if (!load(i, key)) return 0;
  printf("%02x %u try=%d", L, i, KEY.try);
  X(13, h, 16, KEY.T, 16L * slots, 0, 0, 0, 0);
  hex(" table=", h, 16);
  X(13, h, 16, KEY.pk, pklen, 0, 0, 0, 0);
  hex(" pk=", h, 16);
  X(13, h, 16, CT, ctlen, 0, 0, 0, 0);
  hex(" ct=", h, 16);
  hex(" key=", key, klen);
  CT[ctlen - 1] ^= 1;
  refused(" refused=");
  fprintf(stderr, "- %02x %u: %s; the sum, o, c, mu are %ld %ld %ld %ld at try 0, %ld %ld %ld %ld at accepted try %d\n",
          L, i, why, a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], KEY.try);
  return 1;
}
static void coin(int d, const u8 *tie, int n, u32 i, u8 *c) {
  u8 in[200] = {d};
  u32 w[3] = {1, i, 0};
  X(0, c, 88, w, 12, 0, 0, 0, 0);
  memcpy(in + 1, tie, n);
  FOR (j, 48) in[1 + n + j] = j;
  X(10, c + 40, 48, in, 49 + n, c + 40, 48, 0, 0);
}
static int held(int x) {
  FOR (n, la * ta)
    if (KEY.p[n] == k + x) return 1;
  return 0;
}
static int loaded;
static void flip(const char *part, int bit) {
  FLIP(CT, bit);
  printf("flip %02x %s %d", L, part, bit);
  refused(" ");
  FLIP(CT, bit);
}
static int check(u8 *sk) { /* compares the check value of a stored key as Load does */
  static Key K;
  X(21, K.az, 120, &L, 1, sk, 48, 0, 0);
  public(&K);
  if (K.try < 0) return 0;
  return !memcmp(sk + 48, K.name, 32);
}
static void labels(void) { /* the core, other, stored, row, tree and chain lines */
  static Key K;
  u8 h[16], sk[80], *ct = mem(ctlen);
  int i = 1;
  relabel(&KEY, CT);
  X(13, h, 16, CT, ctlen, 0, 0, 0, 0);
  printf("core %02x", L);
  hex(" ", h, 16);
  refused(" ");
  while (veckey(i, &K), !keygen(&K, ct)) i++;
  relabel(&K, CT);
  printf("other %02x %d", L, i);
  refused(" ");
  free(ct);
  vec(0, 0, sk, 48);
  memcpy(sk + 48, KEY.name, 32);
  if (!check(sk)) die("stored key refused");
  printf("stored %02x", L);
  hex(" ", sk, 80);
  puts("");
  FOR (a, 4) {
    u32 i[8] = {0};
    int n = (k + la + 7) / 8;
    u8 *o = mem(n);
    i[a] = (u32[]){0, k - 1, k, k + slots - 1}[a];
    X(26, o, n, KEY.seed, 40, i + a, 4, 0, 0);
    v8 *A = rows(KEY.seed, i);
    FOR (c, n)
      if (o[c] != (u8)(A[c / 8][a] >> c % 8 * 8)) die("rows");
    X(13, h, 16, o, n, 0, 0, 0, 0);
    printf("row %02x %u", L, i[a]);
    hex(" ", h, 16);
    puts("");
    free(o);
  }
  tree(19, sk, 64, 0, 0, KEY.pk, pklen);
  printf("tree %02x", L);
  hex(" ", sk, 64);
  FOR (l, 8) hex(" ", leaves[l], 64);
  puts("");
  u8 ch[104];
  vec(0, 1, sk, 32 + mb);
  if (m % 8) sk[31 + mb] &= (1 << m % 8) - 1;
  chain(KEY.seed, sk, ch);
  printf("chain %02x", L);
  FOR (a, 4) hex(" ", ch + 26 * a, 26);
  puts("");
}
static void flips(void) {
  u8 key[64], c[176], o[120];
  int lo = 0, hi = k - 1, z = 8 * HEAD, cell = z + lb * k;
  if (!loaded && !load(0, key)) die("vector 0");
  while (held(lo)) lo++;
  while (held(hi)) hi--;
  struct {
    char *part;
    int bit;
  } f[] = {{"salt", 0},   {"tag", 256},         {"tag", 896},   {"tag", z - 1},
           {"z", z + lo}, {"z", cell - k + hi}, {"cell", cell}, {"cell", cell + nc - 1}};
  FOR (i, 8) flip(f[i].part, f[i].bit);
  FOR (i, nf) flip("fill", cell + nc + i);
  FOR (i, 6)
    flip("tag", (int[]){895, 1023, 1024, 1599, 1600, 1859}[i]); /* tag bytes 79, 95, 96; bytes 199, 200, 232 of ct */
  labels();
  int d = 25, n = 48;
  coin(d, &L, 1, 0, c);
  coin(d, &L, 1, 1, c + 88);
  X(d, o, n, &L, 1, c, 176, 0, 0);
  printf("coins %02x", L);
  hex(" ", o, n);
  coin(22, KEY.name, 64, 2, c);
  coin(22, KEY.name, 64, 3, c + 88);
  X(22, o, 32 + mb, KEY.name, 64, c, 176, 0, 0);
  if (m % 8) o[31 + mb] &= (1 << m % 8) - 1;
  hex(" ", o, 32 + mb);
  encaps(&KEY, o, CT, key);
  X(13, o, 16, CT + 32, G, 0, 0, 0, 0);
  hex(" ", o, 16);
  puts("");
}
/* replaces x (n bytes) by the least number that gives the s ranks y from j on and leaves at least x: s divisions, rounded up */
static void least(u8 *x, int n, int j, int s, const int *y) {
  while (s--) {
    u32 q = 2 * k - j - s, c = y[s];
    for (int b = n; b--;) c = c << 8 | x[b], x[b] = c / q, c %= q;
    for (int b = 0; c && !++x[b];) b++;
  }
}
static void sample(
    int t, int i,
    int kind) { /* kinds 6, 7: a bound of the first rank; 8, 9: of the last rank; 10: x ends as near to 2^(64 gs) as it can */
  static const char *KIND[] = {"zero", "ones",  "count", "carry", "carry", "carry",
                               "at",   "under", "at",    "under", "tight"};
  u8 in[8000], three = 3, *x = in + 64 * i, h[16];
  int gs = group(t, i), n = 8 * gs, p[1024], y[16] = {0}, s = (int[]){0, 0, 0, 1, 2, gs / 2, 1, 1, gs, gs, 0}[kind];
  X(0, in, 8 * t, &L, 1, &three, 1, 0, 0);
  /* carry: after s steps, words of 64 bits (kind 3) or 32 bits (kind 4) are 0 and all ones in turn, or all are 0 (kind 5), but for the lowest */
  FOR (b, n) x[b] = kind == 2 ? 64 * i + b : kind == 1 || (kind == 3 && b & 8) || (kind == 4 && b & 4) ? 255 : 0;
  st = (u64)L << 32 | t << 16 | i << 8 | (kind > 5 ? kind & ~1 : kind);
  FOR (j, s) y[j] = 1 + rnd(2 * k - 8 * i - j - 1);
  least(x, n, 8 * i, s, y);
  if (kind == 10) {
    int v = 0;
    FOR (j, gs) v += __builtin_ctz(2 * k - 8 * i - j);
    FOR (a, 8 * n - v) {
      u8 z[120];
      memcpy(z, x, n);
      FOR (j, gs) {
        u32 c = 0;
        FOR (b, n) c += z[b] * (2 * k - 8 * i - j), z[b] = c, c >>= 8;
      }
      if (!BIT(z, a + v)) FLIP(x, a);
    }
  }
  if (kind > 5 && kind & 1) {
    for (int b = 0; !x[b]--;) b++;
    y[s - 1]--;
    for (int j = s; j < gs; j++) y[j] = 2 * k - 8 * i - j - 1;
  }
  ranks(in, t, p);
  if (memcmp(p + 8 * i, y, 4 * (kind > 5 && s ? gs : s))) die("ranks");
  printf("sample %02x %d %s %d", L, t, KIND[kind], i);
  hex(" ", x, n);
  FOR (j, gs) printf("%c%d", j ? ',' : ' ', p[8 * i + j]);
  places(t, p);
  X(13, h, 16, p, 4 * t, 0, 0, 0, 0);
  hex(" ", h, 16);
  puts("");
}
static void samples(void) { /* both weights; first, second and last group; five cases only for some groups of 8 */
  FOR (z, L == 0x98 ? 6 : 2 - (ta == tb)) {
    int t = (int[]){ta, tb, 8, 15, 16, 23}[z], last = t / 8 - 1;
    FOR (i, last + 1)
      if (i < 2 || i == last) {
        int few = group(t, i) == 8 && (z > 1 || (i && i < last));
        FOR (kind, 11)
          if (!few || kind == 2 || kind == 3 + (z + i) % 3 || kind > 7) sample(t, i, kind);
      }
  }
}

static void kats(void) {
  int toy = k < 9999;
  fprintf(stderr, "- %02x: pk %d, ct %d bytes, M = %d, %d bits dropped\n", L, pklen, ctlen, M, extra);
  for (int i = 0, n = 0; n < (toy ? 6 : 1) && i < (toy ? 8 : 1); i++)
    if (kat(i, "plain"))
      n++;
    else
      fprintf(stderr, "- %02x %d left out: %s fails\n", L, i, public(&KEY) ? "decoding" : "the key check");
  if (!toy) CT[ctlen - 1] ^= 1, loaded = 1;
  flips();
}
static void bounds(void) {
  static Key K[8];
  int got = 0;
  char why[60];
  if (k < 9999) { /* toys: one over each bound at the first sample, and accepted exactly at each bound */
    for (int i = 8; i < 20000 + 2000000 / la / ta * 8 && got != 255; i += 8) {
      FOR (j, 8) veckey(i + j, K + j);
      expand(K, 8);
      FOR (j, 8)
        if (K[j].try >= 0)
          FOR (t, 8)
            if (!(got >> t & 1) &&
                (t < 4 ? fails(K[j].first) == 1 << t && K[j].first[t] == lim[t] + 1 : K[j].last[t - 4] == lim[t - 4])) {
              sprintf(why, t < 4 ? "try 0 fails only %s, by 1" : "accepted exactly at %s", TEST[t % 4]);
              got |= kat(i + j, why) << t;
              break;
            }
    }
    FOR (t, 8)
      if (!(got >> t & 1)) fprintf(stderr, "- %02x: NOT FOUND: %s %s\n", L, t < 4 ? "one over" : "at", TEST[t % 4]);
    return;
  }
  for (int i = 2; got != 3; i += 8) {
    FOR (j, 8) veckey(i + j, K + j);
    expand(K, 8);
    FOR (j, 8) {
      if (K[j].try == 1 && !(got & 1))
        got |= kat(i + j, "second sample");
      else if (!K[j].try && K[j].last[3] == lim[3] && !(got & 2))
        got |= kat(i + j, "accepted exactly at mu") << 1;
    }
  }
}
static long tuples(Lev *v, int n, int C, int sl, int mx) {
  if (!n) return sl + v->eta * mx <= C;
  long s = 0;
  for (int w = 1; w <= MIN(v->most, v->h) && sl + w <= C; w++) s += tuples(v, n - 1, C, sl + w, MAX(mx, w)) << (w - 1);
  return s;
}
static long binom(int n, int r) {
  long b = 1;
  if (r < 0 || r > n) return 0;
  FOR (i, r) b = b * (n - i) / (i + 1);
  return b;
}
static long patterns(int l) { /* by a formula: positions a < b of the first two marked rows */
  Lev *v = V + l;
  long s = binom(R, v->K);
  for (int n = 1; n <= MIN(v->nmax, v->K); n++) {
    int mk = R - v->K + n;
    FOR (b, R)
      FOR (a, b) {
        int x = R - 1 - a - (mk - 1) + R - 1 - b - (mk - 2);
        if (binom(R - 1 - b, mk - 2) && v->C[n][x])
          s += binom(R - 1 - b, mk - 2) * binom(mk, n) * tuples(v, n, v->C[n][x], 0, 0);
      }
  }
  return s;
}
static const char *LINE = "decode";
static void line(int l, const char *kind) {
  printf("%s %02x %d %s", LINE, L, l, kind);
  hex(" ", tag, 80);
  hex(" ", MSG, mb);
  hex(" ", cells, (nc + 7) / 8);
  hex(" ", keep, 16);
  puts("");
}
static int dist(int i, u32 w) {
  u32 n[8];
  int s = 0;
  slotsof(i, w, n);
  FOR (c, kap) s += weight(column(cells, kap * i + c) ^ CB[n[c]]);
  return s;
}
static int apart(int i, u32 w, u32 y) {
  u32 n[8], o[8];
  int s = 0;
  slotsof(i, w, n);
  slotsof(i, y, o);
  FOR (c, kap) s += weight(CB[n[c]] ^ CB[o[c]]);
  return s;
}
static int shared(int i, u32 w, u32 y) {
  u32 n[8], o[8];
  int s = 0;
  slotsof(i, w, n);
  slotsof(i, y, o);
  FOR (c, kap) s += n[c] == o[c];
  return s;
}
static void differ(int i, u32 w, u8 *o) {
  u32 n[8];
  slotsof(i, w, n); /* 1 where row i differs from the bits of the pair */
  FOR (c, kap) {
    u128 x = column(cells, kap * i + c) ^ CB[n[c]];
    FOR (a, la) o[c * la + a] = x >> a & 1;
  }
}
static void confirm(void) { /* every pattern, under several orders; spot checks of scores by plain counting */
  u8 was[64];
  u64 s = st;
  if (!whole(cells, 1)) die("not forced");
  memcpy(was, MSG, sizeof MSG);
  FOR (t, R > 19 ? 2 : 3) {
    FOR (i, R) tie[i] = t == 0 ? i : t == 1 ? -i : rnd(1 << 20);
    whole(cells, 2);
    if (memcmp(was, MSG, sizeof MSG)) die("plain decoder disagrees");
    if (seen[1] != patterns(1) || seen[2] != patterns(2)) die("pattern count");
  }
  FOR (i, R) {
    tie[i] = 0;
    FOR (t, 20) {
      u32 e = rnd(V[2].q + 1);
      if (dist(i, ANS[1].v[i] << V[2].h | e) != V[2].d[i][e]) die("score 2");
    }
    if (V[2].d[i][V[2].ord[i][0]] != V[1].raw[i][ANS[1].v[i]]) die("score 1");
    int many = V[2].h < 13 ? 8 : !rnd(R / 2);
    FOR (t, many) {
      u32 e = rnd(V[1].q + 1);
      int b = 9999;
      FOR (y, V[2].q + 1) b = MIN(b, dist(i, e << V[2].h | y));
      if (b != V[1].raw[i][e]) die("score 1");
    }
  }
  st = s;
}

/* ---- making rows with chosen scores ---- */
static u32 SV[3][32];
static u16 *nat[3], *tmp2;
static int sig, deep, shortest;
static long deadline = 1L << 60;
static void newtag(void) {
  FOR (i, 80) tag[i] = rnd(256);
  rowdata(tag);
}
static void newmsg(void) { /* message and clean entries */
  u8 o[1024];
  memset(sent, 0, 64);
  memset(cells, 0, 4096);
  FOR (i, m)
    if (rnd(2)) FLIP(sent, i);
  numbers(sent, r);
  values(1, sent, SV[1]);
  values(2, sent, SV[2]);
  FOR (i, R) {
    differ(i, r[i], o);
    FOR (c, M)
      if (o[c]) FLIP(cells, i * M + c);
  }
}
static void fresh(void) {
  newtag();
  newmsg();
}
static void scramble(int i) {
  for (int c = i * M; c < i * M + M; c++)
    if (rnd(2)) FLIP(cells, c);
}
/* moves row i so that word j lies at distance T[j], or one more if parity asks for it; returns the sum of squared misses */
static int plant(int i, int W, const u32 *w, const int *T) {
  static u64 ag[32000];
  int e[64], s = 0;
  u64 all = ~0ULL >> (64 - W);
  u8 df[1024];
  FOR (j, W) e[j] = dist(i, w[j]) - T[j] - (((T[j] - T[0]) ^ apart(i, w[j], w[0])) & 1);
  FOR (c, M) ag[c] = 0;
  FOR (j, W) {
    differ(i, w[j], df);
    FOR (c, M) ag[c] |= (u64)!df[c] << j;
  }
#define DO(c)                                                                                                          \
  do {                                                                                                                 \
    FOR (j, W) e[j] += ag[c] >> j & 1 ? 1 : -1;                                                                        \
    ag[c] ^= all;                                                                                                      \
    FLIP(cells, i *M + (c));                                                                                           \
  } while (0)
  FOR (round, 8) {
    for (;;) {
      int b = -1, bd = 99999, o = rnd(M);
      FOR (z, M) {
        int c = (z + o) % M, d = W;
        FOR (j, W) d += (ag[c] >> j & 1 ? 2 : -2) * e[j];
        if (d < bd) bd = d, b = c;
      }
      if (bd >= 0) {
        if (e[0] & 1) DO(b);
        break;
      }
      DO(b);
    }
    u64 up = 0, dn = 0;
    int bd = 0, b1 = 0, b2 = 0;
    FOR (j, W) up |= (u64)(e[j] < 0) << j, dn |= (u64)(e[j] > 0) << j;
    if (!(up | dn)) return 0;
    FOR (a, M)
      FOR (b, a) {
        u64 u = ag[a] & ag[b], d = ~(ag[a] | ag[b]) & all;
        int t = __builtin_popcountll(u | d) + 2 * __builtin_popcountll((u & dn) | (d & up)) -
                2 * __builtin_popcountll((u & up) | (d & dn)) + 3 * ((u | d) & ~(up | dn) & 3 ? 1 : 0);
        if (t < bd) bd = t, b1 = a, b2 = b;
      }
    if (!bd) break;
    DO(b1);
    DO(b2);
  }
  FOR (j, W) s += e[j] * e[j];
  return s;
}
static void evalrow(int l, int i) {
  if (l == 1)
    raw1(cells, i);
  else
    raw2(cells, i, SV[1][i], V[2].raw[i]);
  order(l, i);
}
static int low2(int i, u32 upper) {
  int b = 9999;
  tmp2 = lower(cells, i, upper);
  FOR (e, V[2].q + 1) b = MIN(b, tmp2[e]);
  return b;
}
/* one step away from the numbers with these upper symbols that are nearer than goal; the distance of stay does not change */
static int push(int i, u32 stay, int goal, const u32 *up, int nu) {
  static double sc[32000];
  u8 df[1024];
  int bad = 0, n = 0, b[2] = {-1, -1};
  FOR (c, M) sc[c] = rnd(1000) * 1e-3;
  FOR (a, nu) {
    u32 w;
    if (low2(i, up[a]) < goal + 2)
      FOR (e, V[2].q + 1)
        if (tmp2[e] < goal + 2 && (w = up[a] << V[2].h | fdiv(V + 2, e, V[2].f[i])) != stay && n++ < 3000) {
          double y = pow(2, MIN(goal + 1 - tmp2[e], 8));
          bad += tmp2[e] < goal;
          differ(i, w, df);
          FOR (c, M) sc[c] += df[c] ? -y : y;
        }
  }
  if (!bad) return 0;
  differ(i, stay, df);
  FOR (c, M) {
    int s = df[c];
    if (b[s] < 0 || sc[c] > sc[b[s]]) b[s] = c;
  }
  FOR (s, 2)
    if (b[s] >= 0) FLIP(cells, i * M + b[s]);
  return bad;
}
static u32 sym(int l, u32 w) { return l == 1 ? w >> V[2].h : w & V[2].q; }
static u32 other(int l, int i, const u32 *w, int n,
                 int par) { /* a number with a new symbol; par: parity of its distance less that of the sent one */
  for (u32 t = 0;; t++) {
    u32 y = (l == 1 ? rnd(V[1].q + 1) : SV[1][i]) << V[2].h | rnd(V[2].q + 1);
    int ok = 1;
    FOR (j, n) ok &= sym(l, y) != sym(l, w[j]);
    if (ok && (t > 99 || (apart(i, y, w[0]) & 1) == (par & 1))) return y;
  }
}
enum { TIEHI = 1, TIELO = 2, CUT = 4 };
/* sent symbol at an index in lo..hi, reliability in glo..ghi; top, after: numbers to put first, or delta behind the sent one (0: none) */
static int genrow(int l, int i, int lo, int hi, int glo, int ghi, u32 top, u32 after, int delta, int flag) {
  Lev *v = V + l;
  u32 s = SV[l][i], w[64];
  int T[64];
  if (clock() > deadline) return 0;
  FOR (attempt, 30) {
    int tgt = flag & TIEHI   ? hi
              : flag & TIELO ? lo
                             : lo + rnd((hi - lo) / (deep ? 6 : 2) + 1) + (hi - lo) / (deep ? 8 : 4),
        W = 1, t0, g = glo + (ghi > glo + 9 ? 8 + rnd(sig) : 0), jb = 0,
        solo = !tgt && (flag & CUT || g >= v->s0 - M / 4);
    w[0] = r[i];
    scramble(i);
    if (!tgt)
      t0 = solo ? v->s0 - g : (M / 2 - g) / 2 + rnd(sig) / 2 + attempt / 3;
    else
      for (t0 = M / 4 + attempt / 2;; t0++) {
        int N = 0;
        while (N <= (int)v->q && nat[l][N] < t0) N++;
        jb = MAX(tgt - N, g || top);
        double c = M - 2 * t0, ct = M - 2 * (MIN(t0, v->s0) - g);
        if (jb <= 30 && jb <= (int)v->q / 2 && c * c * (jb + !!after + !!flag) + ct * ct <= 0.47 * M * M) break;
        if (t0 > M) return 0;
      }
    if (l == 1 && !solo && t0 + g + 3 * sig < nat[1][0]) t0 += rnd(2 * sig); /* different reliabilities at level 2 */
    T[0] = t0;
    if (flag & 3) {
      u32 a = s ^ v->pad[i], b = s ^ padof(l, i, OTHERPAD), ok = (flag & TIEHI ? ~a & s & b : a & ~s & ~b) & v->q;
      if (!ok) return 0;
      FOR (z, 200) {
        int t = rnd(v->h);
        if (!(ok >> t & 1)) continue;
        u32 e = s ^ (1 << t | rnd(1 << t));
        w[1] = l == 1 ? e << V[2].h | rnd(V[2].q + 1) : SV[1][i] << V[2].h | e;
        if (!(apart(i, w[1], w[0]) & 1)) {
          W = 2;
          break;
        }
      }
      if (W < 2) return 0;
      T[1] = t0;
      if (flag & TIELO) jb--;
    }
    if (after) w[W] = after, T[W++] = t0 + delta;
    int it = W; /* the first word, or for index 0 the second */
    if (!tgt && !solo && !flag) T[W] = t0 + g, w[W] = other(l, i, w, W, g), W++;
    FOR (j, jb)
      T[W] = j ? t0 - 1 : MIN(tgt > 1 + !!(flag & TIELO) ? t0 - 1 : t0, v->s0) - g,
      w[W] = !j && top ? top : other(l, i, w, W, T[W] - t0), W++;
    FOR (step, flag & CUT ? 150 : 14) {
      if (plant(i, W, w, T) > 4 * W) break;
      evalrow(l, i);
      int x = indexof(l, i, s, 0), mg = v->mar[i];
      if (!step && deep > attempt / 4 && tgt > jb + 1 &&
          tgt < (k > 9999 ? 20 : 56)) { /* draw the nearest numbers and the sent one closer */
        int dp = deep - attempt / 4, want = it + tgt - !!(flag & TIELO);
        FOR (j, W) T[j] -= dp;
        for (int y = 0; W < want; y++) {
          u32 e = v->ord[i][y], b = 0, ok = 1;
          FOR (j, W) ok &= sym(l, w[j]) != e;
          if (!ok) continue;
          if (l == 1) {
            low2(i, e);
            FOR (z, V[2].q + 1)
              if (tmp2[z] < tmp2[b]) b = z;
            b = fdiv(V + 2, b, V[2].f[i]);
          }
          w[W] = l == 1 ? e << V[2].h | b : SV[1][i] << V[2].h | e;
          T[W] = W == it ? MIN(T[0] - 2, v->s0) - g : T[0] - 2;
          W++;
        }
        continue;
      }
      if (flag & CUT && v->d[i][v->ord[i][x == 0]] < v->s0 + 2) {
        u32 up[4096];
        int nu = 0;
        if (l == 2)
          up[nu++] = SV[1][i];
        else
          FOR (e, v->q + 1)
            if (e != s && v->raw[i][e] < v->s0 + 4 && nu < 4096) up[nu++] = e;
        push(i, r[i], v->s0 + 2, up, nu);
        continue;
      }
      if (x >= lo && x <= hi && mg >= glo && mg <= ghi && (!top || v->ord[i][0] == sym(l, top))) {
        if (!(flag & 3)) return 1;
        int a = len(indexof(l, i, s, NOPAD)) - len(x), b = len(indexof(l, i, s, OTHERPAD)) - len(x);
        if (flag & TIEHI ? a > 0 && b > 0 : a < 0 && b < 0) return 1;
        break;
      }
      if (x < lo || x > hi) {
        int d = v->raw[i][v->ord[i][tgt]] - v->raw[i][s];
        if (x < lo ? d < 1 : d > -1) d = x < lo ? 1 : -1;
        FOR (j, it) T[j] += d;
      } else if (!tgt) {
        if (solo || mg < glo)
          T[0] -= glo - mg;
        else if (it < W)
          T[it] -= mg - glo;
      } else if (it < W)
        T[it] -= mg < glo || mg > ghi ? glo - mg : 1;
      else
        break;
    }
  }
  return 0;
}
static void note(int l, const char *kind,
                 const char *more) { /* confirm, print, and list the wrong rules that give another answer */
  int in = 0;
  confirm();
  in = !memcmp(ANS[l].v, SV[l], 4 * R);
  Way w = way(l, SV[l], 0, 0);
  line(l, kind);
  fprintf(stderr, "- decode %02x %d %s: %s; sent %s, sum %d, allowed by %d erasures; answer: sum", L, l, kind, more,
          in ? "found" : "not found", total(l, SV[l]), w.ways);
  fprintf(stderr, " %d (%d erasures)", ANS[l].sum, way(l, ANS[l].v, 0, 0).ways);
  if (in || (!w.ways && total(l, SV[l]) < ANS[l].sum)) {
    fprintf(stderr, "; catches");
    for (int t = 1; t < RULES; t++)
      if (!way(l, SV[l], !in, t).ways == in) fprintf(stderr, " %s", WRONG[t]), caught[l] |= 1 << t;
  }
  fprintf(stderr, "\n");
}
static int fits(Lev *v, int n, int cost, int mx) {
  int s = cost - v->eta * mx;
  return s >= mx + n - 1 && s <= mx * n;
}
static int near(Lev *v, int n, int C,
                int up) { /* the greatest cost <= C, or the least cost > C, that lengths can have; 0: none */
  for (int c = C + up; c > 0 && c < 999; c += up ? 1 : -1)
    for (int mx = 1; mx <= MIN(v->most, v->h); mx++)
      if (fits(v, n, c, mx)) return c;
  return 0;
}
static void rival(int l, u32 zero, int deg,
                  u32 *q) { /* sent + Z q, Z zero on the rows of the mask, nonzero elsewhere */
  Lev *v = V + l;
  for (int ok = 0; !ok;) {
    u32 c[32];
    ok = 1;
    FOR (j, deg) c[j] = rnd(v->q + 1);
    FOR (i, R) {
      u32 y = 0;
      for (int j = deg; j--;) y = fmul(v, y, v->pt[i]) ^ c[j];
      if (!y) ok = 0;
      FOR (j, R)
        if (zero >> j & 1) y = fmul(v, y, v->pt[i] ^ v->pt[j]);
      q[i] = SV[l][i] ^ y;
    }
  }
}
static u32 number(int l, int i, u32 e) { return l == 1 ? e << V[2].h | SV[2][i] : SV[1][i] << V[2].h | e; }
static int finish(int l) { /* the cheap level first; then both levels must be forced */
  if (l == 2) {
    score2(cells, SV[1]);
    if (!solve(2, 1)) return 0;
  }
  return whole(cells, 1) && (l == 1 || !memcmp(ANS[1].v, SV[1], 4 * R));
}

/* ---- cases ---- */
enum { PLAIN, PAD, PADIDLE, ORD, MOST };
static long work;
static int want; /* want: a wrong rule that the case must catch */
static int shape(int l, const char *kind, int n, int x, int cost, int over, int sp, int tries) {
  Lev *v = V + l;
  int K = v->K, unmarked = K - n, mk = R - unmarked, ln[32], mar[32], o[32], flag[32], p1 = 0, p2 = 0, ok = 0,
      evals = 0,
      cap = sp == MOST || (n == 1 && cost == (v->most + 1) * (v->eta + 1)) ? v->most + 1 : MIN(v->most, v->h);
  char s[300];
  FOR (t, 3000) { /* plan: lengths by position in the order of rows */
    int mx = sp == MOST ? cap : 1 + rnd(cap), a2 = rnd(x / 2 + 1), a1 = x - a2, c[32],
        left = cost - v->eta * mx - mx - (n - 1), rest = mk - 2, ch[32], mix = rnd(2) | (sp == PADIDLE);
    if (!fits(v, n, cost, mx) || (shortest && (mx > shortest || fits(v, n, cost, mx - 1))) || a1 > unmarked) continue;
    FOR (j, mk)
      c[j] = j ? j < n ? 1 : MIN(v->h, mx + (tries < 3 && !over ? 1 : rnd(2)) + rnd(1 + evals / 30)) : mx, ch[j] = j;
    while (left) {
      int j = 1 + rnd(n - 1);
      if (c[j] < mx) c[j]++, left--;
    }
    FOR (j, mk) {
      int z = rnd(j + 1), y = ch[z];
      ch[z] = ch[j];
      ch[j] = y;
    }
    p1 = unmarked - a1;
    p2 = p1 + 1 + a1 - a2;
    int u = 0, cand[32], nca = 0;
    FOR (p, R) {
      int marked = p == p1 || p == p2;
      if (p > p2) {
        marked = mix ? (int)rnd(rest + a2) < rest : !a2;
        if (marked)
          rest--;
        else
          a2--;
      }
      ln[p] = marked ? c[ch[u]] : 0;
      mar[p] = 2 * (R - p);
      flag[p] = 0;
      if (sp == PAD       ? marked && ch[u] < n && ln[p] <= 3 + evals / 40 && ln[p] > over
          : sp == PADIDLE ? !marked && p == R - 1
                          : !marked && (p + 1 - 2 * over == p1 || p + 1 - 2 * over == p2))
        cand[nca++] = p;
      u += marked;
    }
    if (++evals > (want ? 40 : 200)) break;
    work++;
    Way w = allowed(v, ln, mar, 0, 0);
    if (over ? w.ways : !w.ways || w.mixed || w.n != n || w.x != x || w.cost != cost) continue;
    if (want == RISING) {
      int neg[32];
      FOR (p, R) neg[p] = p;
      if (!allowed(v, ln, neg, 0, 0).ways == over) continue;
    }
    if (want >= XFIRST && !allowed(v, ln, mar, 0, want).ways == over) continue;
    if (sp == MOST && !allowed(v, ln, mar, 0, NOMOST).ways) continue;
    if (sp && sp != MOST) {
      if (!nca) continue;
      int p = cand[rnd(nca)], d = over ? -1 : 1;
      if (sp == ORD)
        mar[p] -= 3 * d;
      else
        ln[p] += d;
      if (!allowed(v, ln, mar, 0, 0).ways == over) continue;
      if (sp != ORD) ln[p] -= d;
      flag[p] = sp == ORD ? CUT : over ? TIELO : TIEHI;
    }
    ok = 1;
    break;
  }
  if (!ok) return -1;
  deep = tries > 3 ? rnd(sig + 1) : 0;
  fresh();
  FOR (i, R) {
    int j = rnd(i + 1);
    o[i] = o[j];
    o[j] = i;
  }
  if (sp == ORD || want == UNSORTED)
    FOR (t, 60) { /* place the rows so that their own order gives another answer */
      FOR (p, R) mar[p] = -o[p];
      if (!allowed(v, ln, mar, 0, 0).ways != over) break;
      FOR (i, R) {
        int j = rnd(i + 1);
        o[i] = o[j];
        o[j] = i;
      }
    }
  u32 q[32] = {0}, zero = 0, top = 0, aft = 0;
  int riv = over && l == 1, base = 0, mxg = -1, done = 0, gain = 0, hi = 0, lo = 0, up = 0, del = 0;
  if (riv) {
    FOR (p, R)
      if (!ln[p]) zero |= 1u << o[p];
    rival(1, zero, n, q);
  }
  for (int p = R; p--;) {
    int i = o[p], below = p < R - 1 && flag[p + 1] & CUT;
    if (p == R - 1 || l == 2 || !ln[p] != !ln[p + 1] || flag[p] & CUT || below)
      base = MAX(mxg + 1, !ln[p] && !(flag[p] & 3));
    if (p < p1 && !flag[p]) base = MAX(base, l == 1 ? (v->s0 - flo) / 2 : MIN(v->s0 / 2, v->s0 - 2 * p1 - 6));
    up = base + ((over ? below : flag[p] & CUT) || (!ln[p] && flag[p] & 3) ? 0
                 : l == 2                                                  ? 1
                 : p < p1 && !flag[p]                                      ? 999
                                                                           : 2);
    top = riv && ln[p] && done < n ? number(1, i, q[i]) : 0;
    aft = riv && ln[p] && done >= n ? number(1, i, q[i]) : 0;
    lo = ln[p] ? 1 << (ln[p] - 1) : 0;
    hi = (1 << ln[p]) - 1;
    del = gain / (R - K) + 2;
    if (!genrow(l, i, lo, hi, base, up, top, aft, del, flag[p])) return 0;
    if (top) gain += v->d[i][SV[l][i]] - v->d[i][q[i]];
    done += !!ln[p];
    mxg = MAX(mxg, v->mar[i]);
  }
  Way w = way(l, SV[l], 0, 0);
  if (over ? w.ways : w.mixed || w.n != n || w.x != x || w.cost != cost) return 0;
  if (sp == ORD &&
      (!way(l, SV[l], over, over ? S0UP : S0DOWN).ways == over || !way(l, SV[l], over, UNSORTED).ways == over))
    return 0;
  if (want && !way(l, SV[l], over, want).ways == over) return 0;
  if (sp == ORD && over && !way(l, SV[l], 1, NOCUT).ways) return 0;
  if ((sp == PAD || sp == PADIDLE) &&
      (!way(l, SV[l], over, NOPAD).ways == over || !way(l, SV[l], over, OTHERPAD).ways == over))
    return 0;
  if (!solve(l, 1)) return 0;
  int in = 0;
  in = !memcmp(ANS[l].v, SV[l], 4 * R);
  if (over ? total(l, SV[l]) >= ANS[l].sum : !in) return 0;
  for (int t = 0; !finish(l); t++)
    if (t == 4 || sp == ORD || !genrow(l, o[0], lo, hi, base, up, top, aft, del, flag[0])) return 0;
  in = 0;
  in = !memcmp(ANS[l].v, SV[l], 4 * R);
  if (over ? !memcmp(MSG, sent, mb) || total(l, SV[l]) >= ANS[l].sum : !in) return 0;
  int z = sprintf(s, "n = %d, x = %d, cost %d, C = %d; row:length/reliability", n, x, cost, v->C[n][x]);
  FOR (p, R) z += sprintf(s + z, " %d:%d/%d", o[p], ln[p], v->mar[o[p]]);
  note(l, kind, s);
  return 1;
}
enum { EVEN, CLIP, FLOOR, SHARE1, SHARE2 };
/* a difference of pairs that leaves s slots of row i as they are; level 1: in the upper symbol too (up, if not 0); 0: none */
static u32 sharer(int l, int i, int s, u32 up) {
  int h2 = V[2].h, bits = h2 + (l == 1) * V[1].h;
  if (bits <= s * bb || kap <= s || (up && h2 < bb)) return 0;
  FOR (t, 999) {
    u32 c = rnd(kap), d = rnd(kap), y = rnd(1 << (bits - s * bb));
    if (up) y = fmul(V + 1, V[1].f[i], up) << (h2 - bb) | rnd(1 << (h2 - bb));
    if (s == 2) {
      if (c == d) continue;
      y = y << bb | gf(y, (c + 1) ^ (d + 1), bb, bp);
    }
    y = y << bb | slot(y << bb, c);
    if (y >> (l == 1) * h2) return fdiv(V + 1, y >> h2, V[1].f[i]) << h2 | fdiv(V + 2, y & V[2].q, V[2].f[i]);
  }
  return 0;
}
static int
sharing(int s, const int *o, u32 *q,
        u32 *w) { /* level 1: a rival whose pairs share s slots with the sent pairs in K rows, and one in others */
  Lev *v = V + 1;
  u32 d[32];
  FOR (a, v->K)
    if (!(d[a] = sharer(1, o[R - 1 - a], s, 0))) return -1;
  FOR (i, R) {
    u32 y = 0;
    FOR (a, v->K) {
      u32 z = d[a] >> V[2].h;
      FOR (b, v->K)
        if (a != b) z = fdiv(v, fmul(v, z, i ^ o[R - 1 - b]), o[R - 1 - a] ^ o[R - 1 - b]);
      y ^= z;
    }
    if (!y) return 0;
    q[i] = SV[1][i] ^ y;
    u32 x = sharer(1, i, 1, y);
    w[i] = r[i] ^ (x ? x : y << V[2].h);
  }
  FOR (a, v->K) w[o[R - 1 - a]] = r[o[R - 1 - a]] ^ d[a];
  return 1;
}
static int clamp(int d) { return MIN(MAX(d, flo), clip); }
static int duel(int kind, int win) { /* level 1: two polynomials whose sums differ by one; X has two clamped rows */
  u32 q[32], qw[32], *Xp = win ? SV[1] : q, *Yp = win ? q : SV[1];
  int o[32], D = 0, sp = kind == CLIP || kind == FLOOR ? 2 : 0, nb = sp ? MAX(V[1].K - 2, 0) : R / 2;
  char s[200];
  fresh();
  FOR (i, R) {
    int j = rnd(i + 1);
    o[i] = o[j];
    o[j] = i;
  }
  FOR (again, 20) {
    D = 0;
    if (kind >= SHARE1) {
      int z = sharing(kind - FLOOR, o, q, qw);
      if (z < 1) return z;
    } else {
      rival(1, 0, V[1].K, q);
      FOR (i, R) qw[i] = number(1, i, q[i]);
    }
    FOR (p, R) {
      int i = o[p], T[2], wt = apart(i, r[i], qw[i]);
      u32 w[2] = {win ? r[i] : qw[i], win ? qw[i] : r[i]};
      scramble(i);
      if (p < sp && kind == CLIP) {
        T[0] = MIN(V[1].s0, nat[1][0]) - 2 - rnd(3);
        plant(i, 1, w + 1, T);
        int t = 0;
        while (push(i, w[1], clip + 1, Xp + i, 1))
          if (++t > 300) return 0;
      } else {
        int d = p < sp        ? 0
                : p < sp + nb ? (kind == CLIP ? 1 : -1) * (2 + (int)rnd(3))
                              : ((win ? -1 : 1) - D) / (R - p),
            e = rnd(3) + shared(i, w[0], w[1]) * (la / 8 + rnd(la / 8));
        if (p < sp)
          T[0] = flo - 1 - rnd(3), T[1] = wt - T[0] + 2 * e;
        else
          T[0] = (wt + d + 1) / 2 + e, T[1] = T[0] - d;
        plant(i, 2, w, T);
      }
      D += clamp(low2(i, Xp[i])) - clamp(low2(i, Yp[i]));
    }
    if (D == (win ? -1 : 1)) break;
  }
  if (D != (win ? -1 : 1) || !finish(2) || !way(1, q, 1, 0).ways) return 0;
  if (sp) {
    int *c = kind == CLIP ? &clip : &flo, d = win ? 1 : -1;
    *c += d;
    score1(cells);
    int f = solve(1, 1) && !memcmp(ANS[1].v, q, 4 * R);
    *c -= d;
    if (!f) return 0;
    if (win == (kind == CLIP)) {
      int was = *c;
      *c = win ? M : 0;
      score1(cells);
      f = solve(1, 1) && memcmp(ANS[1].v, SV[1], 4 * R);
      *c = was;
      if (!f) return 0;
      caught[1] |= 1 << (win ? NOCLIP : NOFLOOR);
    }
    caught[1] |= 1 << (kind == CLIP ? CLIP1 : FLOOR1);
    sprintf(s, "a rival is one behind and wins if the clamp is %d, not %d", *c + d, *c);
  } else {
    int z = sprintf(s, "a rival is one behind");
    if (kind >= SHARE1) {
      z += sprintf(s + z, "; slots shared by row:");
      score1(cells);
      FOR (i, R) {
        z += sprintf(s + z, " %d", shared(i, r[i], qw[i]));
        if (dist(i, qw[i]) != V[1].d[i][q[i]]) return 0;
      }
    }
  }
  note(1, (char *[]){"last", "clip", "floor", "share", "share"}[kind], s);
  return 1;
}
static int last(int out, int cut,
                int share) { /* level 2: two polynomials that differ in R - K + 1 rows and by one in their sums */
  Lev *v = V + 2;
  int W = 2, o[32], g = MIN(v->s0 / 2, v->s0 - 2 * v->K - 6), sum[16] = {0};
  u32 q[16][32], zero = 0;
  fresh();
  FOR (i, R) {
    int j = rnd(i + 1);
    o[i] = o[j];
    o[j] = i;
  }
  FOR (p, v->K - 1) zero |= 1u << o[p];
  memcpy(q[0], SV[2], 128);
  for (int j = 1; j < W; j++) {
    rival(2, zero, 1, q[j]);
    FOR (z, j)
      if (q[z][o[R - 1]] == q[j][o[R - 1]]) return 0;
  }
  if (share) {
    int i = o[R - 1];
    u32 y = sharer(2, i, share, 0);
    if (!y) return -1;
    y = fdiv(v, y, q[0][i] ^ q[1][i]); /* the rival shares slots in row i */
    FOR (j, R) q[1][j] = q[0][j] ^ fmul(v, y, q[0][j] ^ q[1][j]);
    if (shared(i, r[i], number(2, i, q[1][i])) < share) die("share");
  }
  for (int p = v->K - 1; p < R; p++) {
    u32 w[16];
    int T[16], i = o[p];
    FOR (j, W) w[j] = number(2, i, q[j][i]), T[j] = M / 2 - 0.33 * M / sqrt(W) + rnd(4);
    scramble(i);
    plant(i, W, w, T);
    FOR (j, W) sum[j] += dist(i, w[j]);
  }
  int less = 0, next = 0;
  FOR (j, W) less += sum[j] < sum[0], next += sum[j] == sum[0] + (out ? -1 : 1);
  if (less != out || !next) return 0;
  FOR (p, v->K - 1) {
    if (!genrow(2, o[p], 0, 0, g, g + 1, 0, 0, 0, 0)) return 0;
    g = v->mar[o[p]] + 1;
  }
  if (!finish(2) || ANS[2].sum != total(2, SV[2]) - out) return 0;
  FOR (j, W)
    if (!way(2, q[j], 1, 0).ways) return 0;
  if (cut && (!dropped || !memcmp(MSG, sent, mb))) return 0;
  caught[2] |= cut << ZEROBITS;
  note(2,
       share ? "share"
       : cut ? "short"
             : "last",
       cut   ? "the answer has nonzero dropped bits, sent is allowed and one behind"
       : out ? "sent is allowed and one behind"
             : "an allowed rival is one behind");
  return 1;
}
/* two polynomials whose sums differ by one; the sent one (win) or the rival has slots at distance la: one in each of two rows on level 1, a whole row on level 2.
   gap: instead, a row is a codeword and the rival's upper symbol is more than 256 away.  two: the slots in columns 0 and two, or all */
static int far(int l, int win, int gap, int two) {
  Lev *v = V + l;
  int o[32], D = 0, sp = l == 1 && !gap ? 2 : 1;
  u32 q[32], zero = 0;
  u8 df[1024];
  fresh();
  FOR (i, R) {
    int j = rnd(i + 1);
    o[i] = o[j];
    o[j] = i;
  }
  FOR (p, v->K - 1) zero |= 1u << o[p];
  rival(l, zero, 1, q);
  for (int i = o[v->K - 1], e = 256; gap && e == 256;) {
    differ(i, rnd(1 << 24), df);
    FOR (c, M)
      if (df[c]) FLIP(cells, i * M + c);
    raw1(cells, i);
    for (e = 0; e < 256 && (v->raw[i][e] < 257 || e == (int)SV[1][i]);) e++;
    if (e < 256) {
      u32 y = fdiv(v, e ^ SV[1][i], q[i] ^ SV[1][i]);
      FOR (j, R) q[j] = SV[1][j] ^ fmul(v, y, q[j] ^ SV[1][j]);
    }
  }
  for (int p = v->K - 1; p < R; p++) {
    int i = o[p], col = rnd(kap), d = (1 - D) / (R - p), T[2];
    u32 w[2] = {number(l, i, q[i]), r[i]};
    if (p >= v->K - 1 + sp)
      T[0] = (apart(i, w[0], w[1]) + d + 1) / 2 + rnd(3), T[1] = T[0] - d, scramble(i), plant(i, 2, w, T);
    else if (!gap) {
      differ(i, w[win], df);
      FOR (c, M)
        if (df[c] ^ (l == 2 || two == kap || (two ? c < la || c / la == two : c / la == col))) FLIP(cells, i * M + c);
    }
    D += l == 1 ? clamp(low2(i, q[i])) - clamp(low2(i, SV[1][i])) : dist(i, w[0]) - dist(i, w[1]);
  }
  if (D != 1 || !whole(cells, 1) || memcmp(ANS[1].v, SV[1], 4 * R) || memcmp(ANS[l].v, SV[l], 4 * R) ||
      !way(l, q, 1, 0).ways)
    return 0;
  note(l, gap ? "last" : "high",
       gap   ? "a rival with a metric over 256 in a clean row is one behind"
       : win ? "sent has slots at distance la, a rival is one behind"
             : "a rival with slots at distance la is one behind");
  return 1;
}
static int noise(int wt, const char *kind) { /* wt errors per row on average; -1, -2: all zero, all one */
  char s[99];
  int n = 0;
  fresh();
  if (wt < 0) {
    memset(cells, 0, 4096);
    if (wt < -1)
      FOR (c, nc) FLIP(cells, c);
  } else
    FOR (c, nc)
      if ((int)rnd(M) < wt) FLIP(cells, c), n++;
  if (!whole(cells, 1)) return 0;
  sprintf(s, wt == -1 ? "all zero" : wt < 0 ? "all one" : "%d of %d entries flipped", n, nc);
  note(memcmp(ANS[1].v, SV[1], 4 * R) ? 1 : 2, kind, s);
  return 1;
}
static int found(void) { return whole(cells, 1) && !memcmp(MSG, sent, mb); }
static int clean(int left) { /* no noise; left >= 0: one row flipped in all but that many entries */
  char s[99] = "no noise";
  int i = rnd(R);
  fresh();
  if (left >= 0) {
    FOR (c, M) FLIP(cells, i * M + c);
    FOR (c, left) {
      int z = i * M + c * 7 + 3;
      FLIP(cells, z);
    }
    sprintf(s, "row %d flipped but for %d entries", i, left);
  }
  if (!found()) return 0;
  note(2, "clean", s);
  return 1;
}
static int mult(int l, int top) { /* a multiplier is 1 or 2^h - 1 in a row that the answer needs */
  char s[99];
  int i = -1, o[32];
  u32 f = top ? V[l].q : 1;
  while (i < 0) {
    newtag();
    FOR (j, R)
      if (V[l].f[j] == f) i = j;
  }
  FOR (again, 20) {
    int ok = 1;
    newmsg();
    do
      FOR (a, R) {
        int j = rnd(a + 1);
        o[a] = o[j];
        o[j] = a;
      }
    while (o[0] != i);
    FOR (c, nc)
      if (!rnd(6)) FLIP(cells, c);
    for (int p = V[2].K; p < R; p++) scramble(o[p]);
    if (!found()) continue;
    FOR (t, 4) {
      V[l].f[i] = (u32[]){top ? 1 : V[l].q, top ? f - 1 : 2, V[l].p, 0}[t];
      valid &= ~(1u << i);
      whole(cells, 0);
      ok &= !!memcmp(MSG, sent, mb);
    }
    V[l].f[i] = f;
    valid &= ~(1u << i);
    if (!ok) continue;
    sprintf(s, "f of level %d is %u in row %d; other values give other answers", l, f, i);
    note(l, "mult", s);
    return 1;
  }
  return 0;
}
enum { REPEAT, LOW, HIGH, CROSS };
/* keep has few ones, and the other entries only move the distances: between the clamps in some rows, in the others as the kind says */
static int sparse(int kind, int tries) {
  char s[300];
  int least = (V[1].h + V[2].h + kap - 1) / kap, w = kind ? least + 2 + rnd(8) : MIN(least + rnd(4), bb),
      mid = kind ? V[1].K + rnd(2) : R, o[32], ok, ties = 0;
  int room = M - kap * w, odds = (int[]){9999, 60, 25, 12}[tries < 50 ? 1 + rnd(3) : rnd(4)];
  if (kind == CROSS && room < 255) return -1;
  memset(keep, 0, 16);
  for (int x = la; x < 128; x++)
    if (rnd(2)) FLIP(keep, x);
  for (int n = 0; n < w;) {
    int x = rnd(la);
    if (!BIT(keep, x)) FLIP(keep, x), n++;
  }
  kept();
  fresh();
  FOR (i, R) {
    int j = rnd(i + 1);
    o[i] = o[j];
    o[j] = i;
  }
  FOR (p, R) {
    int i = o[p], top = MIN(clip, V[1].s0) - kap * w / 3, from = rnd(kap) * la;
    int n = p < mid        ? flo + rnd(MAX(top - flo, 1))
            : kind == LOW  ? rnd(2)
            : kind == HIGH ? room - rnd(2)
                           : (room > 511 && rnd(2) ? 511 : 255) - rnd(kap * w / 3);
    FOR (z, M) {
      int c = (from + z) % M;
      if (BIT(keep, c % la) ? !rnd(odds) : n-- > 0) FLIP(cells, i * M + c);
    }
  } /* whole columns are filled first */
  if ((ok = whole(cells, 1) && !memcmp(ANS[1].v, SV[1], 4 * R))) {
    FOR (i, R) ties += V[1].ord[i][0] != SV[1][i] && V[1].raw[i][V[1].ord[i][0]] == V[1].raw[i][SV[1][i]];
    if (!kind && !ties) ok = 0;
    int z = sprintf(s, "keep has %d ones; %d ties before the sent symbol; least distances", w, ties);
    FOR (i, R) z += sprintf(s + z, " %d", V[2].d[i][V[2].ord[i][0]]);
    if (ok) note(kind ? 2 : 1, (char *[]){"repeat", "low", "high", "high"}[kind], s);
  }
  memset(keep, 255, 16);
  kept();
  return ok;
}
static long cpu;
static int serial, lastx[12];
static char *only;
#define TRY(max, what, call)                                                                                           \
  do {                                                                                                                 \
    int tries = 0, res = 0;                                                                                            \
    st = (u64)L << 32 | ++serial << 16;                                                                                \
    if (only && atoi(only) != serial) break;                                                                           \
    deadline = clock() + cpu * CLOCKS_PER_SEC;                                                                         \
    while (tries < (max) && clock() < deadline && !(res = call)) tries++;                                              \
    if (res < 1)                                                                                                       \
      fprintf(stderr, "- %02x: NOT FOUND (%s): case %d, %s, l n x = %d %d %d\n", L, res ? "no plan" : "gave up",       \
              serial, what, l, n, x);                                                                                  \
  } while (0)
static int anyshape(int l, const char *kind, int over, int sp,
                    int tries) { /* a random place of the table that allows the plan */
  Lev *v = V + l;
  work = 0;
  FOR (t, 2000)
    if (work < 8000) {
      int n = 1 + rnd(MIN(v->nmax, v->K)), x = rnd(lastx[n] + 1), c = near(v, n, v->C[n][x], over && sp <= PAD);
      if (!sp && over && want && want != CUP) {
        c = near(v, n, v->C[n][x++], 0);
        if (c <= v->C[n][x]) continue;
      } /* over in x */
      else if (!sp && c != v->C[n][x] + over)
        continue;
      shortest = M > 200 && sp != MOST ? 1 + t / 150 : 0;
      if (sp == MOST) c = v->C[n][x] - rnd(4);
      if (sp == ORD) {
        if (c <= v->C[n][x + 1]) continue;
        x += over;
      }
      int res = c > 0 ? shape(l, kind, n, x, c, over, sp, tries) : -1;
      shortest = 0;
      if (res >= 0) return res;
    }
  return -1;
}
static void cases(char *one, int limits) {
  only = one;
  sig = sqrt(M) / 2;
  cpu = getenv("CPU") ? atoi(getenv("CPU")) : R > 19 ? 20 : 6;
  budget = 16 * (patterns(1) + patterns(2));
  int mx = 2000, l = 0, n = 0, x = 0;
  fprintf(stderr, "- %02x: allowed patterns %ld, %ld\n", L, patterns(1), patterns(2));
  st = L;
  memset(keep, 255, 16);
  kept();
  fresh();
  scramble(0);
  for (l = 1; l < 3; l++) {
    evalrow(l, 0);
    nat[l] = mem(2L << V[l].h);
    FOR (e, V[l].q + 1) nat[l][e] = V[l].d[0][V[l].ord[0][e]];
  }
  if (limits) {
    for (l = 1; l < 3; l++)
      for (n = 1; n <= MIN(V[l].nmax, V[l].K); n++)
        for (x = 0; x <= MIN(V[l].wide[n], 2 * (V[l].K - n)); x++)
          FOR (over, 2) {
            int c = near(V + l, n, V[l].C[n][x], over);
            if (c) TRY(mx, over ? "over" : "edge", shape(l, over ? "over" : "edge", n, x, c, over, PLAIN, tries));
          }
    return;
  }
  for (l = 1; l < 3; l++) {
    Lev *v = V + l;
    int nm = MIN(v->nmax, v->K);
    for (n = 1; n <= nm; n++)
      for (lastx[n] = MIN(70, 2 * (v->K - n)); lastx[n] && !v->C[n][lastx[n]];) lastx[n]--;
    n = x = 0; /* short lengths: cheap on every set */
    TRY(mx, "edge", anyshape(l, "edge", 0, PLAIN, tries));
    TRY(mx, "over by one", anyshape(l, "over", 1, PLAIN, tries));
    TRY(mx, "order, over", anyshape(l, "order", 1, ORD, tries));
    TRY(mx, "order", anyshape(l, "order", 0, ORD, tries));
    TRY(mx, "pad", anyshape(l, "pad", 0, PAD, tries));
    TRY(mx, "pad, over", anyshape(l, "pad", 1, PAD, tries));
    TRY(mx, "pad, unmarked", anyshape(l, "pad", 0, PADIDLE, tries));
    for (n = 1; n <= nm; n++)
      FOR (t, 3) {
        x = t * lastx[n] / 2;
        if ((t && x == (t - 1) * lastx[n] / 2) || (t == 1) == (n == 1 || n == nm)) continue;
        int c = near(v, n, v->C[n][x], 0);
        TRY(mx, "edge", shape(l, "edge", n, x, c, 0, PLAIN, tries));
        if (t < 2 && near(v, n, v->C[n][x], 1))
          TRY(mx, "over in cost", shape(l, "over", n, x, near(v, n, v->C[n][x], 1), 1, PLAIN, tries));
        if (x == lastx[n] && x < 2 * (v->K - n)) TRY(mx, "over in x", shape(l, "over", n, x + 1, c, 1, PLAIN, tries));
      }
    n = nm + 1;
    x = 0;
    if (n <= v->K) TRY(mx, "over in n", shape(l, "over", n, 0, n + v->eta, 1, PLAIN, tries));
    n = 0;
    if (v->most < v->h) TRY(mx, "over in most", anyshape(l, "over", 1, MOST, tries));
  }
  l = 1;
  FOR (w, 2) {
    TRY(mx, "clip", duel(CLIP, w));
    TRY(mx, "floor", duel(FLOOR, w));
  }
  TRY(mx, "repeat", sparse(REPEAT, tries));
  TRY(mx, "last", duel(EVEN, 1));
  for (n = 1; n < 3; n++) {
    l = 1;
    TRY(mx, "share", duel(FLOOR + n, 1));
    l = 2;
    FOR (w, 2) TRY(5000, "share", last(w, 0, n));
  }
  n = 0;
  for (l = 1; l < 3; l++)
    FOR (w, 2) TRY(mx, "mult", mult(l, w));
  l = 2;
  FOR (w, 3) TRY(mx, "clean", clean(w == 0 ? -1 : w == 1 ? 3 : 0));
  for (x = LOW; x <= CROSS; x++)
    FOR (w, 2) TRY(mx, "sparse", sparse(x, tries));
  x = 0;
  l = 2;
  FOR (w, 2) TRY(5000, "last", last(w, 0, 0));
  if (la == 128 || k > 9999) {
    for (l = 1; l < 3; l++)
      FOR (w, 2) TRY(mx, "far", far(l, w, 0, 0));
    l = 1;
    TRY(mx, "all wrong", noise(M, "high"));
    if (la == 128 && kap == 6) TRY(mx, "gap", far(1, 0, 1, 0));
    l = 2;
  }
  if (extra) TRY(5000, "short", last(1, 1, 0));
  TRY(mx, "repeat", noise(M / 6, "repeat"));
  TRY(mx, "zero", noise(-1, "noise"));
  TRY(mx, "one", noise(-2, "noise"));
  FOR (t, 5) {
    x = (int[]){M / 4, V[1].s0 - sig, V[1].s0, V[2].s0, M / 2}[t];
    TRY(mx, "noise", noise(x, "noise"));
  }
  for (l = 1; l < 3; l++) {
    Lev *v = V + l; /* one length too many; then a line for each wrong rule that is not caught yet */
    for (n = 1; n <= MIN(v->nmax, v->K); n++)
      for (lastx[n] = MIN(70, 2 * (v->K - n)); lastx[n] && !v->C[n][lastx[n]];) lastx[n]--;
    n = 1;
    x = 0;
    if (v->most < v->h && !near(v, 1, v->C[1][0], 1))
      TRY(mx, "over in length", shape(l, "over", 1, 0, (v->most + 1) * (v->eta + 1), 1, PLAIN, tries));
    n = 0;
    FOR (y, 2) {
      want = TIEF + y;
      TRY(mx, WRONG[want], anyshape(l, "mult", y, PAD, tries));
      want = 0;
    }
    for (int t = 1; t < RULES; t++)
      FOR (y, 2)
        if ((k > 9999 || t == NOPAD || t == NOCUT || t == UNSORTED || t == RISING) && t != NOMOST &&
            !(caught[l] >> t & 1)) {
          want = t;
          int sp = t <= REVPAD ? PAD : t <= S0DOWN ? ORD : PLAIN, ov = sp == ORD ? t != S0DOWN : y;
          TRY(mx, WRONG[t],
              anyshape(l,
                       sp == PAD     ? "pad"
                       : t <= RISING ? "order"
                       : ov          ? "over"
                                     : "edge",
                       ov, sp, tries));
          want = 0;
        }
  }
  serial = 200;
  l = 1;
  if (la == 128 && kap == 6)
    FOR (c, 6) TRY(mx, "two far slots", far(1, c == 5, 0, c + 1));
  for (l = 1; l < 3; l++)
    FOR (y, 2) {
      fprintf(stderr, "- %02x level %d %s:", L, l, y ? "SUMMARY not caught" : "SUMMARY caught");
      for (int t = 1; t < ALLRULES; t++)
        if ((caught[l] >> t & 1) != y && (t < RULES || (t == ZEROBITS ? l == 2 && extra : l == 1)))
          fprintf(stderr, " %s", WRONG[t]);
      fprintf(stderr, "\n");
    }
}

static void even(int l) { /* every pattern gives the answer of the pruned search, and level l has a tie */
  u8 was[64];
  memcpy(was, MSG, sizeof MSG);
  whole(cells, 2);
  if (memcmp(was, MSG, sizeof MSG) || !ties[l]) die("tie");
}
static void tielines(void) { /* random entries; keep has few, some or all bits */
  LINE = "tie";
  st = (u64)L << 32 | 77;
  FOR (c, 8) {
    int l = 1 + c % 2, bits = (int[]){2, 6, 16, 128}[c / 2];
    char kind[8];
    sprintf(kind, "%d", bits);
    memset(keep, 0, 16);
    FOR (a, bits) FLIP(keep, a);
    kept();
    do {
      newtag();
      memset(cells, 0, 4096);
      FOR (i, R) scramble(i);
      whole(cells, 0);
    } while (!ties[l]);
    even(l);
    line(l, kind);
  }
}
int main(int n, char **v) {
  static char s[14000], a[200], b[2000], c[9000], e[40], kind[20], what[8];
  u8 x;
  int l;
  if (n > 2 && !strcmp(v[1], "-p")) parameters = v[2], n -= 2, v += 2;
  setvbuf(stdout, 0, _IOLBF, 1 << 14);
  {
    v8 z[25] = {0};
    perm(z);
  } /* fills the round constants before threads start */
  if (n == 2) {
    for (int at = 1; fgets(s, sizeof s, stdin); at++)
      if (sscanf(s, "%6s %2hhx %d %19s %199s %128s %8999s %32s", what, &x, &l, kind, a, b, c, e) == 8 &&
          (!strcmp(LINE = what, "decode") || !strcmp(what, "tie"))) {
        set(x);
        unhex(a, tag);
        unhex(b, got);
        memset(cells, 0, 4096);
        unhex(c, cells);
        unhex(e, keep);
        kept();
        rowdata(tag);
        if (*v[1] == 'r') {
          whole(cells, 0);
          if (memcmp(got, MSG, mb)) printf("differs: line %d, %02x %d %s\n", at, x, l, kind);
          continue;
        }
        u128 *T = mem(16L * slots);
        FOR (z, slots) T[z] = CB[z] ^ mask(tag, z);
        book(tag, T);
        free(T);
        if (*what == 't')
          whole(cells, 0), even(l);
        else
          confirm();
        if ((int)strlen(b) != 2 * mb || memcmp(got, MSG, mb)) die("message differs");
        line(l, kind);
      }
    return 0;
  }
  if (n < 3) die("usage");
  set(strtol(v[2], 0, 16));
  CT = mem(ctlen);
  if (!strcmp(v[1], "ties"))
    tielines();
  else if (*v[1] == 's')
    samples();
  else if (*v[1] == 't')
    bounds();
  else if (*v[1] == 'd' || *v[1] == 'l')
    cases(n > 3 ? v[3] : 0, *v[1] == 'l');
  else if (*v[1] == 'k') {
    if (n < 4)
      kats();
    else if (!kat(atoi(v[3]), "as asked"))
      die("this vector fails");
  } else {
    printf("patterns %02x %ld %ld\npoint %02x", L, patterns(1), patterns(2), L);
    FOR (i, R) printf(" %u", V[2].pt[i]);
    puts("");
  }
}
