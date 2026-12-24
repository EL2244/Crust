/* The lattice VRF at category 1, with a constant-time prover. run.sh builds it (clang, OpenSSL, GMP).
   Eight responses travel together, one in each lane. All arithmetic is in integers. Secrets are not wiped.
   Under -fsanitize=memory every secret is marked as uninitialised, so a branch or address that depends on one aborts.
   That checker does not follow carries, so WHOLE(x) marks all bits of x if it has a marked one. */
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <gmp.h>
#include <openssl/evp.h>
typedef uint8_t u8; typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128; typedef unsigned _BitInt(256) big;
#if __has_feature(memory_sanitizer)
#include <sanitizer/msan_interface.h>
#define SECRET(p, n) __msan_poison(p, n)
#define PUBLIC(p, n) __msan_unpoison(p, n)
#define WHOLE(x) if (__msan_test_shadow(&x, sizeof x) >= 0) SECRET(&x, sizeof x)
#elif defined MEMCHECK
static volatile u8 marked;                                    /* a zero that memcheck.c marks */
#define SECRET(p, n) for (size_t at = 0; at < n; at++) ((u8 *)(p))[at] ^= marked
#define PUBLIC(p, n) ct_public(p, n)
#else
#define SECRET(p, n)
#define PUBLIC(p, n)
#endif
#ifndef WHOLE
#define WHOLE(x)
#endif
#ifdef __AVX512IFMA__
#include <immintrin.h>
typedef u64 Word;                                            /* an entry of a matrix */
#else
typedef struct { unsigned lo, hi; } Word;                    /* the same, cut at bit 27 */
#endif
#include "tables.h"
#define FOR(i, n) for (int i = 0; i < (n); i++)
#define ALL(i, n) _Pragma("unroll") FOR(i, n)
#define INLINE static inline __attribute__((always_inline))
typedef u64 V __attribute__((ext_vector_type(8))); typedef i64 VI __attribute__((ext_vector_type(8)));
typedef V Poly[257];
enum { STATE = 4 + 4*(L1 + 1) + 9*(L2 + 1), MASK2 = 4 + 4*(L1 + 1), CELLS = 128*2048*3, DRAWS = 128 + 768 + 512*(STATE - 4), NMAX = 99 };
static const int RANK[7] = {3, 4, 9, 9, 9, 9, 36}, ROWS[7] = {4*L1, 9*L2, 36, 36, 36, 72, 8}, BITS[7] = {E1, E2, 48, 48, 48, 48, 48};
#define MOD(i) ((i) < 2 ? 1L << BITS[i] : PRIME)
#define WIDE (((big)1 << 200) - 1)
typedef struct { Word *t[7], *bind; EVP_MD_CTX *hash; } Key;
typedef struct { u8 seed[32]; int k[36][256], move[STATE][512]; i64 N; } Secret;
typedef int State[STATE][256];
static Word *A[6]; static u64 B[36][259][7]; static long attempts, refused[4];
INLINE u64 hide(u64 x) {                                     /* stops the compiler from turning a mask back into a branch */
#if !__has_feature(memory_sanitizer)
    __asm__("" : "+r"(x));
#endif
    return x;
}
INLINE int shown(int x) { PUBLIC(&x, sizeof x); return x; }
/* On some Intel cores the time of a vector multiplication follows its operands unless all exception flags of MXCSR are set. FLAGS_SET sets them, between two fences, until its block ends. */
#ifdef __x86_64__
INLINE unsigned set_flags(void) { unsigned old, all = 0x1fbf; __asm__ volatile("stmxcsr %0; ldmxcsr %1; lfence" : "=m"(old) : "m"(all) : "memory"); return old; }
INLINE void restore_flags(const unsigned *old) { __asm__ volatile("lfence; ldmxcsr %0" : : "m"(*old) : "memory"); }
#define FLAGS_SET __attribute__((cleanup(restore_flags))) unsigned mxcsr = set_flags()
#else
#define FLAGS_SET
#endif

/* Arithmetic modulo q = 2^48 - 5*2^27 + 1, in Montgomery's way: a multiple of q is taken off a product, so that a power of 2 divides it.
   Multipliers are below q and carry that power as a factor. A Sum adds products x*w. redc divides by 2^52 with IFMA and 2^54 without, into (-q, sum/2^52].
   times(a, x, w) adds one product to a, reduced to (-q, SPAN*q). It needs 0 <= x < 2^52 with IFMA and 0 <= x < 2^62 without. */
#define Q ((V)(u64)PRIME)
#define ONES(n) ((1UL << (n)) - 1)
#ifdef __AVX512IFMA__
enum { IFMA = 1, SPAN = 1 };
typedef struct { V lo, hi; } Sum;
INLINE V lo52(V a, V x, V y) { return (V)_mm512_madd52lo_epu64((__m512i)a, (__m512i)x, (__m512i)y); }   /* a + (x*y mod 2^52), on the low 52 bits of x and y */
INLINE V hi52(V a, V x, V y) { return (V)_mm512_madd52hi_epu64((__m512i)a, (__m512i)x, (__m512i)y); }   /* a + (x*y >> 52) */
INLINE V small(V a, V x, u64 y) { return lo52(a, x, y); }    /* a + x*y, with x, y < 2^32 and x*y < 2^52 */
INLINE Word word(u64 w) { return w; }
INLINE void add(Sum *s, V x, const Word *w) { s->lo = lo52(s->lo, x, *w); s->hi = hi52(s->hi, x, *w); }
INLINE V redc(Sum s) { return s.hi + (s.lo >> 52) - hi52(0, lo52(0, s.lo, QINV), Q); }
INLINE V times(V a, V x, const u64 *w) { return hi52(a, x, w[0]) - hi52(0, lo52(0, x, w[1]), Q); }      /* w[1] = w[0]/q mod 2^52 */
#else
enum { IFMA = 0, SPAN = 40 };
typedef struct { V lo, mid, hi; } Sum;
typedef unsigned Halves __attribute__((vector_size(64)));
INLINE V mul32(V x, unsigned y) { return (x & ONES(32))*((V)((Halves){0} + y) & ONES(32)); }            /* on the low 32 bits of x */
INLINE V small(V a, V x, u64 y) { return a + (x & ONES(32))*(y & ONES(32)); }
INLINE V step(V hi, V lo) { return hi + (V)((VI)lo >> 27) - mul32(lo & ONES(27), PRIME >> 27); }        /* hi + (lo - m*q)/2^27 for m = lo mod 2^27, as q = 1 mod 2^27 */
INLINE Word word(u64 w) { return (Word){w & ONES(27), w >> 27}; }
INLINE void add(Sum *s, V x, const Word *w) { V l = x & ONES(27), h = x >> 27; s->lo += mul32(l, w->lo); s->mid += mul32(l, w->hi) + mul32(h, w->lo); s->hi += mul32(h, w->hi); }
INLINE V redc(Sum s) { return step(s.hi, step(s.mid, s.lo)); }
INLINE V times(V a, V x, const unsigned *w) { V h = x >> 32; return step(a + mul32(x, w[1]) + mul32(h, w[3]), mul32(x, w[0]) + mul32(h, w[2])); }   /* limbs of w and of 2^32 w */
#endif
#ifdef __AVX512F__
enum { ROWS_AT_ONCE = 4, LIMBS_AT_ONCE = 7 };                /* as many sums as the registers hold */
#else
enum { ROWS_AT_ONCE = 1, LIMBS_AT_ONCE = 1 };
#endif
INLINE V fold(V x) { WHOLE(x); return small(x & ONES(48), x >> 48, (1UL << 48) - PRIME); }              /* from [0, 2^k) to [0, 2^48 + 2^(k-18)) */
INLINE V least(V x) { WHOLE(x); return __builtin_elementwise_min(x, x - Q); }                           /* from [0, 2q) to [0, q) */
/* Forward, a stage moves a value by less than SPAN*q. So 8*SPAN*q is first added to the half that stage 1 does not multiply, and values stay in [0, (16*SPAN + 1)q + 2^33).
   With IFMA, those that are multiplied have passed at most seven stages, and 16q + 2^33 < 2^52.
   Inverse, inputs are below 2q and products below (SPAN + 1)q, and a stage at most doubles the bound. Without IFMA, values stay below 2^13 q.
   With IFMA, terms of a difference are below 8q once the two sums of eight inputs are folded, and each pass ends below 2q. */
INLINE void pass(V *a, int step, int root, int inverse, int first) {
    V x[16]; ALL(i, 16) x[i] = a[i*step] + (!inverse && first && i < 8 ? 8*SPAN*Q : 0);
    ALL(s, 4) ALL(n, 8) {
        int d = inverse ? 3 - s : s, h = 8 >> d, g = n/h, i = 2*h*g + n%h; V u = x[i], v = x[i+h];
        if (inverse) { if (IFMA && s == 3 && i == 0) u = fold(u), v = fold(v); x[i] = u + v; x[i+h] = times(Q, u - v + (IFMA ? 8 : 4096)*Q, ROOTS[1][(root << d) + g]); }
        else { v = times(0, v, ROOTS[0][(root << d) + g]); x[i] = u + v; x[i+h] = u - v; }
    }
    ALL(i, 16) a[i*step] = (IFMA && inverse ? i < 8 : !first) ? fold(x[i]) : x[i];
}
static void ntt(V *a) { FOR(i, 16) pass(a + i, 16, 1, 0, 1); FOR(i, 16) pass(a + 16*i, 1, 16 + i, 0, 0); }   /* [0, q + 2^33) to [0, 2^48 + 2^40) */
static void intt(V *a) { FOR(i, 16) pass(a + 16*i, 1, 16 + i, 1, 1); FOR(i, 16) pass(a + i, 16, 1, 1, 0); }  /* [0, 2q) to [0, 2q) */
static Word *transform(const i64 *m, int rows, int cols) {    /* to the layout [rows/4][256][cols][4], as multipliers, divided by 256 */
    Word *o = malloc(rows*cols*256*sizeof *o); Poly x;
    for (int r = 0; r < rows; r += 8) FOR(c, cols) {
        int live = rows - r < 8 ? 4 : 8; memset(x, 0, sizeof x); FOR(l, live) FOR(n, 256) ((u64 *)x)[8*n + l] = m[((r + l)*cols + c)*256 + n];
        ntt(x); FOR(n, 256) { V y = least(fold(times(Q, x[n], SCALE))); FOR(l, live) o[(((r + l)/4*256 + n)*cols + c)*4 + l%4] = word(y[l]); }
    }
    return o;
}
/* Rows r to r+3 of in[0].t + a.in[1..], in [0, 2q). A sum of k products is below k*q*(2^48 + 2^40), so redc is below q for k < 16 and below 3q for k = 37. */
INLINE void rows4(Poly *out, const Word *t, const Word *a, int r, int cols, Poly *in) {
    t += 256*r; a += 256*r*cols;
    FOR(n, 256) for (int k = 0; k < 4; k += ROWS_AT_ONCE) {
        Sum s[ROWS_AT_ONCE] = {0};
        FOR(c, cols + 1) { const Word *m = (c ? a + (n*cols + c - 1)*4 : t + 4*n) + k; V z = in[c][n]; __builtin_prefetch(in[c] + n + 2); ALL(i, ROWS_AT_ONCE) add(s + i, z, m + i); }
        ALL(i, ROWS_AT_ONCE) { V y = redc(s[i]) + Q; WHOLE(y); out[k+i][n] = cols < 15 ? y : fold(y); }
    }
    FOR(i, 4) intt(out[i]);
}
static void single(i64 (*out)[256], const Word *t, const Word *a, int layer, const int *c, int (*z)[256]) {   /* one response; the rows are centred */
    static Poly in[37], o[4];
    FOR(i, RANK[layer] + 1) { FOR(n, 256) in[i][n] = (u64)((i ? z[i-1] : c)[n] + PRIME); ntt(in[i]); }
    for (int r = 0; r < ROWS[layer]; r += 4) { rows4(o, t, a, r, RANK[layer], in); FOR(i, 4) FOR(n, 256) out[r+i][n] = (least(least(o[i][n]) + PRIME/2) - PRIME/2)[0]; }
}

/* Hashing and keys */
static EVP_MD_CTX *xof(u8 tag, const void *p, size_t n) {
    EVP_MD_CTX *h = EVP_MD_CTX_new(); EVP_DigestInit_ex(h, EVP_shake128(), 0); EVP_DigestUpdate(h, "FanOutVRF\1", 10); EVP_DigestUpdate(h, &tag, 1); EVP_DigestUpdate(h, p, n); return h;
}
static void squeeze(EVP_MD_CTX *h, void *o, size_t n) { EVP_DigestFinalXOF(h, o, n); EVP_MD_CTX_free(h); PUBLIC(o, n); }
static void H(void *o, size_t on, const Key *key, const u8 *x, u64 xn, u8 tag, const void *p, size_t n) {
    EVP_MD_CTX *h = EVP_MD_CTX_new(); EVP_MD_CTX_copy_ex(h, key->hash); EVP_DigestUpdate(h, &xn, 8); EVP_DigestUpdate(h, x, xn); EVP_DigestUpdate(h, &tag, 1); EVP_DigestUpdate(h, p, n); squeeze(h, o, on);
}
static Word *matrix(EVP_MD_CTX *h, int i) {                 /* 100 spare draws; if they run out, 2^21 bytes, and 0 after those */
    static u8 buf[(1 << 21) + 8]; static i64 m[72*9*256]; int n = ROWS[i]*RANK[i]*256, size = (BITS[i] + 7)/8, j = 0;
    for (int len = size*(n + 100); j < n; len = 1 << 21) {
        EVP_MD_CTX *copy = EVP_MD_CTX_new(); EVP_MD_CTX_copy_ex(copy, h); squeeze(copy, buf, len); j = 0;
        for (u8 *p = buf; j < n && p + size <= buf + len; p += size) { memcpy(m + j, p, 8); m[j] &= (1L << BITS[i]) - 1; j += m[j] < MOD(i); }
        if (len == 1 << 21) while (j < n) m[j++] = 0;
    }
    EVP_MD_CTX_free(h); return transform(m, ROWS[i], RANK[i]);
}
void setup(void) { FOR(i, 6) A[i] = matrix(xof(0, &(u8){i + 1}, 1), i); }
void forget(Key *key) { FOR(i, 7) free(key->t[i]); free(key->bind); EVP_MD_CTX_free(key->hash); *key = (Key){0}; }
int parse(Key *key, const u8 *pk) {
    static i64 m[72*256]; const u8 *p = pk; int ok = 1, have = 0; u64 acc = 0;
    FOR(i, 7) {
        if (i == 6) key->bind = matrix(xof(2, pk, p - pk), 6);
        FOR(j, 256*ROWS[i]) { for (; have < BITS[i]; have += 8) acc |= (u64)*p++ << have; m[j] = acc & ((1L << BITS[i]) - 1); acc >>= BITS[i]; have -= BITS[i]; ok &= m[j] < MOD(i); }
        key->t[i] = transform(m, ROWS[i], 1);
    }
    key->hash = xof(3, pk, PK); return ok;
}
INLINE int weight(int row) { return row < 1 ? W0 : row < 4 ? W1 : row < MASK2 ? W2 : W3; }
void keygen(Secret *sk, u8 *pk, const u8 *seed) {
    FLAGS_SET; static u8 buf[110000]; static int s[7][36][256], e[7][72][256], zero[256]; static i64 o[72][256]; static Word none[72*256]; u8 *p = buf, *out = pk; i64 w = WEIGHT;
    memcpy(sk->seed, seed, 32); squeeze(xof(1, seed, 32), buf, sizeof buf); SECRET(buf, sizeof buf);
    FOR(j, 768) { big r = 0; memcpy(&r, p, 24); r = (r >> 1)*(768 - j); WHOLE(r); i64 take = hide(((i64)(r >> 191) - w) >> 63); w += take; s[0][j/256][j%256] = take & (1 - 2*(*p & 1)); p += 24; }
    FOR(i, 13) FOR(j, 256*(i < 6 ? RANK[i+1] : ROWS[i-6])) { while (shown(*p == 255)) p++; int y = *p*171; WHOLE(y); (i < 6 ? s[i+1] : e[i-6])[j/256][j%256] = *p++ - 3*(y >> 9) - 1; }
    WHOLE(s); WHOLE(e);
    FOR(i, 7) {
        Word *a = i < 6 ? A[i] : matrix(xof(2, pk, out - pk), 6); single(o, none, a, i, zero, s[i]); if (i == 6) free(a);
        int have = 0, rank = i < 6 ? RANK[i+1] : 1; u64 acc = 0;
        for (int r = 0, d = 0; r < ROWS[i]; d++) FOR(k, rank) FOR(n, 256) {
            i64 t = e[i][r][n] - o[r][n]; r += n == 255;
            if (i < 2) t = (t + (MOD(i) >> (i ? B2 : B1)*(d + 1))*s[i+1][k][n]) & (MOD(i) - 1);
            else { if (i < 6 && (n >> 2*(i - 2) & (i < 5 ? 3 : 1)) == 0) t += (1L << 25)*s[i+1][k][n + (d << 2*(i - 2))]; t += hide(t >> 63) & PRIME; }
            PUBLIC(&t, 8); acc |= (u64)t << have; for (have += BITS[i]; have >= 8; have -= 8) *out++ = acc, acc >>= 8;
        }
    }
    memcpy(sk->k, s[6], sizeof sk->k); sk->N = 0;
    FOR(r, STATE) FOR(n, 256) {
        int y = r < 1 ? !n : (r < 4 ? s[0][r-1] : r < MASK2 - 4 ? e[0][r-4] : r < MASK2 ? s[1][r-MASK2+4] : r < STATE - 9 ? e[1][r-MASK2] : s[2][r-STATE+9])[n];
        sk->move[r][n] = -y; sk->move[r][256+n] = y; sk->N += weight(r)*y*y;
    }
}

/* The function and the claim. B holds the hashed input, extended by X^256 = -1, in seven limbs of 29 bits. dot needs 0 <= z < 2^23. */
static void input(const Key *key, const u8 *x, u64 xn) {
    static u8 buf[9216*25]; H(buf, 9216*25, key, x, xn, 0, 0, 0);
    FOR(l, 36) FOR(n, 259) { big y = 0; memcpy(&y, buf + 25*(256*l + (n + 1)%256), 25); if (n < 255) y = -y; ALL(d, 7) B[l][n][d] = y >> 29*d & ONES(29); }
}
static void dot(big w[8][4], Poly *z) {
    V sum[4][8] = {0};
    FOR(l, 36) for (int k = 0; k < 7; k += LIMBS_AT_ONCE) {
        V a[4][LIMBS_AT_ONCE] = {0}; FOR(n, 256) ALL(i, 4) ALL(d, LIMBS_AT_ONCE) a[i][d] = small(a[i][d], z[l][n], B[l][255+i-n][k+d]);
        WHOLE(a); ALL(i, 4) ALL(d, LIMBS_AT_ONCE) sum[i][k+d] += a[i][d] & ONES(29), sum[i][k+d+1] += a[i][d] >> 29;
    }
    FOR(j, 8) FOR(i, 4) { big y = 0; ALL(d, 7) y += (big)sum[i][d][j] << 29*d; WHOLE(y); w[j][i] = y & WIDE; }
}
static void value(big *w, const Secret *sk) {                /* lane 0 takes the coefficients 1, and lane 1 the coefficients -1 */
    static Poly k[36]; big o[8][4]; FOR(l, 36) FOR(n, 256) { int y = sk->k[l][n]; k[l][n] = 0; k[l][n][0] = (1 + y) >> 1; k[l][n][1] = (1 - y) >> 1; }
    dot(o, k); FOR(i, 4) w[i] = (o[0][i] - o[1][i]) & WIDE;
}
static int clear(const big *v, int n) { big S = (big)1 << (213 - 2*n); int ok = 1; FOR(i, 4) ok &= 45045*(v[i] - S) >> 166 == 45045*(v[i] + S) >> 166; return ok; }
static void output(u8 *y, const Key *key, const u8 *x, u64 xn, const big *w) { big d = 0; FOR(i, 4) { big p = 45045*w[i]; WHOLE(p); d |= (p & WIDE) >> 166 << 34*i; } H(y, 32, key, x, xn, 2, &d, 17); }
void evaluate(u8 *y, const Secret *sk, const Key *key, const u8 *x, u64 xn) { FLAGS_SET; big w[4]; input(key, x, xn); value(w, sk); output(y, key, x, xn, w); }

/* The coder sees only public data. */
static mp_limb_t N[BODY/8 + 3]; static int limbs, count, reached; static struct { int at, f; } symbols[256*STATE];
static int get(const int *F) {
    int r = N[0] & 65535, s = 0; while (F[s+1] <= r) s++;
    mpn_rshift(N, N, limbs, 16); mpn_mul_1(N, N, limbs, F[s+1] - F[s]); mpn_add_1(N, N, limbs, r - F[s]); while (limbs > 1 && !N[limbs-1]) limbs--;
    return s;
}
static void put(const int *F, int s) { symbols[count].at = F[s]; symbols[count++].f = F[s+1] - F[s]; }
enum { MASKS, ENCODE, DECODE };
INLINE int cut(int y, int bits, int mask, int step, int mode) {
    if (mode == MASKS) return (y - mask) >> bits;
    int W = 1 << bits, r = y & (W - 1), way = r < W/2 ? -1 : 1, k = (r < W/2 ? r : W - 1 - r)/step;
    if (mode == DECODE) return (y >> bits) + (k < 32 ? way*get(HINT[k]) : 0);
    int bit = way*(((y - mask) >> bits) - (y >> bits)); if (bit && (bit != 1 || k >= 32)) reached = 0; else if (k < 32) put(HINT[k], bit);
    return (y - mask) >> bits;
}
INLINE void stretch(int (*z)[256], const Key *key, State s, int mode) {
    static i64 phase[36][256];
    ALL(i, 2) {
        int e = i ? E2 : E1, b = i ? B2 : B1, l = i ? L2 : L1, step = i ? STEP2 : STEP1, rank = i ? 9 : 4, (*m)[256] = s + (i ? MASK2 : 4);
        single(phase, key->t[i], A[i], i, s[0], i ? z : s + 1); memset(z, 0, 9*1024);
        FOR(d, l) FOR(r, rank) FOR(n, 256) z[r][n] += (cut((phase[d*rank+r][n] - (z[r][n] << (e - b*(d + 1)))) & ((1 << e) - 1), e - b, m[d*rank+r][n], step, mode) & ((1 << b) - 1)) << b*d;
        FOR(r, rank) FOR(n, 256) z[r][n] -= cut(z[r][n], b*l, m[l*rank+r][n], step, mode)*(1 << b*l);
    }
}
static int encode(u8 *body, const Key *key, State s) {
    int z[9][256]; count = 0; reached = limbs = 1; memset(N, 0, sizeof N); FOR(j, 128) put(FC, s[0][j] + 8); FOR(j, 768) put(FZ, s[1+j/256][j%256] + ZMAX); stretch(z, key, s, ENCODE);
    while (count--) { int r = mpn_divrem_1(N, 0, N, limbs, symbols[count].f); N[limbs] = mpn_lshift(N, N, limbs, 16); limbs += !!N[limbs]; N[0] += symbols[count].at + r; if (((u8 *)N)[BODY] | ((u8 *)N)[BODY+1]) return 0; }
    memcpy(body, N, BODY); return reached;
}

/* Fan-out and the tests. With guard set, nothing is written, and the result says whether all floors kept clear. */
INLINE VI near(V y, V h, i64 top) { return ((VI)y < (VI)h) | ((VI)(y + h) >= top); }
INLINE V high(V x, V h, VI *bad, int guard) { x = least(x); if (guard) *bad |= near(x & ONES(25), h, 1 << 25); return x >> 25; }
static V challenge(V *o, const int *c, int t, int first) {   /* lane l gets node first + l; returns its number of odd coefficients */
    V odd = 0; if (o) memset(o, 0, sizeof(Poly));
    FOR(l, 8) for (int n = 0; n < 128; n += t) { int y = c[(first + l)%t + n]; odd[l] += y & 1; if (o) o[n][l] = y + PRIME; }
    WHOLE(odd); return odd;
}
static u8 message[2 + NMAX + CELLS + 128*100 + 8];
INLINE int tests(const Key *key, const int *c, int (*z)[256], const big *v, int len, int guard) {
    static Poly pool[2][8][10], kids[4][37], o[4]; VI bad = 0; u64 wide = 0; big U = (big)1 << (200 - 2*len), w[8][4];
    FOR(l, 9) FOR(n, 256) pool[0][0][l+1][n] = (u64)(z[l][n] + PRIME);
    ALL(i, 4) for (int t = 1 << 2*i, first = 0; first < t; first += 8) {
        int radix = i < 3 ? 4 : 2, rank = i < 3 ? 9 : 36; Poly *in = pool[i&1][first/8]; V h = challenge(in[0], c, t, first), hk[4]; FOR(l, 10) ntt(in[l]);
        FOR(d, radix) { V y = challenge(0, c, radix*t, first + d*t); FOR(l, 8) hk[d][l] = y[l%t]; }
        for (int r = 0; r < radix*rank; r += 4) {
            rows4(o, key->t[i+2], A[i+2], r, 9, in);
            FOR(k, 4) FOR(d, radix) for (int m = 0; m < 256; m += radix*t) FOR(n, t) {
                V y = kids[d][1+(r+k)%rank][m+(r+k)/rank*t+n] = high(o[k][m+d*t+n], h, &bad, guard); if (guard) bad |= near(y, hk[d], PRIME >> 25);
            }
        }
        if (i < 2) FOR(g, i + 1) FOR(r, 9) FOR(n, 256) ALL(l, 8) pool[!i][g][r+1][n][l] = kids[(8*g + l)/t%4][r+1][n][l%t];
        if (i == 2) FOR(d, 4) memcpy(pool[1][first/8 + 2*d] + 1, kids[d] + 1, 9*sizeof(Poly));
        if (i == 3) FOR(d, 2) {
            int j = first + 64*d; dot(w, kids[d] + 1); challenge(kids[d][0], c, 128, j); FOR(l, 37) ntt(kids[d][l]);
            FOR(r, 2) {
                rows4(o, key->t[6], key->bind, 4*r, 36, kids[d]);
                FOR(k, 4) FOR(n, 256) { V y = high(o[k][n], hk[d], &bad, guard); if (!guard) ALL(l, 8) memcpy(message + 2 + len + 3*(2048*(j + l) + 256*(4*r + k) + n), &(int){y[l]}, 3); }
            }
            FOR(l, 8) FOR(k, 4) {
                big phase = w[l][k] - (big)(i64)c[j+l]*v[k], low = phase & ((U << 13) - 1); phase -= low; WHOLE(low);
                if (guard) wide |= hide((low - U/2 | (U << 13) - U/2 - 1 - low) >> 255) & c[j+l]; else memcpy(message + 2 + len + CELLS + 100*(j + l) + 25*k, &phase, 25);
            }
        }
    }
    return !(__builtin_reduce_or(bad) | wide);
}
static void hashed(u8 *bits, const Key *key, const u8 *x, u64 xn, const int *c, int (*z)[256], const big *v, const u8 *claim, int n) {
    message[0] = n; message[1] = 0; memcpy(message + 2, claim, n); tests(key, c, z, v, n, 0); H(bits, 16, key, x, xn, 1, message, 2 + n + CELLS + 12800);
}
int verify(u8 *y, const Key *key, const u8 *x, u64 xn, const u8 *proof, size_t size) {
    if (size <= BODY || size > BODY + NMAX) return 0;
    static State s; int n = size - BODY, z[9][256]; big v[4]; u8 bits[16]; const u8 *claim = proof + BODY;
    FOR(i, 4) { v[i] = 1; FOR(j, 2*n) v[i] |= (big)(claim[(2*n*i + j)/8] >> (2*n*i + j)%8 & 1) << (j + 1); v[i] <<= 199 - 2*n; }
    if (!clear(v, n)) return 0;
    memset(N, 0, sizeof N); memcpy(N, proof, BODY); limbs = BODY/8 + 1; FOR(j, 128) s[0][j] = get(FC) - 8; FOR(j, 768) s[1+j/256][j%256] = get(FZ) - ZMAX;
    stretch(z, key, s, DECODE); if (limbs > 1 || N[0]) return 0;
    input(key, x, xn); hashed(bits, key, x, xn, s[0], z, v, claim, n); FOR(j, 128) if ((s[0][j] ^ bits[j/8] >> j%8) & 1) return 0;
    output(y, key, x, xn, v); return 1;
}

/* The sampler and the walk. Fractions have 128 bits. */
static void gauss(int *o, int n, const u64 *r, const u64 (*table)[2], int size) {
    for (; n; n -= 32, o += 32, r += 64) {
        V lo[4], hi[4]; VI m[4] = {0}; ALL(g, 4) ALL(l, 8) lo[g][l] = r[16*g+2*l], hi[g][l] = r[16*g+2*l+1];
        FOR(i, size) ALL(g, 4) m[g] -= hi[g] < table[i][1] - (V)(lo[g] < table[i][0]);
        ALL(g, 4) { VI s = -(VI)(lo[g] & 1), y = (m[g] ^ s) - s; ALL(l, 8) o[8*g+l] = y[l]; }
    }
}
INLINE u128 mul(u128 a, u128 b) { big p = (big)a*b; WHOLE(p); return p >> 128; }
INLINE u128 spread(u64 bit) { return (i64)hide(-bit); }
INLINE u64 below(u128 a, u128 b) { big d = (big)a - b; WHOLE(d); return hide(d >> 255); }
static u128 decay(u64 t) { u128 y = -1; FOR(i, 34) y = mul(y, ((u128)DECAY[i][1] << 64 | DECAY[i][0]) | spread(~t >> i & 1)); return y; }
static u128 side(u128 g, u128 ratio, u128 gamma) { u128 s = 0; FOR(n, 24) { s += n & 1 ? -g : g; g = mul(g, ratio); ratio = mul(ratio, gamma); } return s; }
static void odds(u128 *o, i64 I, i64 M) {                    /* away, back and mu, all times exp(-M/2S) */
    i64 neg = hide(I >> 63), a = (I ^ neg) - neg; u128 g = decay(M), gamma = mul(g, g), right = decay(2*M + 2*a), left = decay(2*M - 2*a), central = spread((u64)((I ^ neg) - M) >> 63);
    o[0] = side(right, mul(right, g), gamma); o[1] = (side(left, mul(left, g), gamma) & central) | ((g - o[0]) & ~central); o[2] = g + (g >> MU);
}
static int walk(State s, const Secret *sk, const u8 *bits, const u64 *r) {
    u64 lost = 0;
    FOR(j, 128) {
        i64 I = 0; u128 o[3]; FOR(l, STATE) { int y = 0; FOR(n, 256) y += s[l][n]*sk->move[l][256-j+n]; I += (i64)weight(l)*y; }
        odds(o, I, sk->N); u128 u = mul((u128)r[2*j+1] << 64 | r[2*j], o[2]); u64 bit = hide(bits[j/8] >> j%8 & 1); lost |= bit & ~below(u, o[0] + o[1]);
        int step = hide(bit*(2*below(u, o[0]) - 1)*(hide(I >> 63) | 1)); FOR(l, STATE) FOR(n, 256) s[l][n] += step*sk->move[l][256-j+n];
    }
    return !lost;
}
static void draw(State s, const u64 *coins) {
    static int g[DRAWS]; gauss(g, 128, coins, GC, sizeof GC/16); gauss(g + 128, DRAWS - 128, coins + 256, GZ, sizeof GZ/16); WHOLE(g);
    FOR(n, 256) s[0][n] = n < 128 ? 2*g[n] : 0; memcpy(s + 1, g + 128, 3072);
    FOR(r, STATE - 4) FOR(n, 256) s[4+r][n] = g[896+512*r+2*n] + (4 + r < MASK2 ? K1 : K2)*g[897+512*r+2*n];
}
size_t prove(u8 *proof, const Secret *sk, const Key *key, const u8 *x, u64 xn, const u8 *rnd) {
    FLAGS_SET; static State s; static u64 coins[2*(DRAWS + 128)]; big w[4], v[4]; int n = 0, z[9][256]; u8 *claim = proof + BODY, in[66], bits[16]; input(key, x, xn); value(w, sk);
    do { if (++n > NMAX) return 0; FOR(i, 4) v[i] = (w[i] >> (199 - 2*n) | 1) << (199 - 2*n); PUBLIC(v, sizeof v); } while (!clear(v, n));
    memset(claim, 0, n); FOR(i, 4) FOR(j, 2*n) claim[(2*n*i + j)/8] |= (int)(v[i] >> (200 - 2*n + j) & 1) << (2*n*i + j)%8;
    memcpy(in, sk->seed, 32); memcpy(in + 32, rnd, 32);
    FOR(attempt, 4096) {
        attempts++; in[64] = attempt; in[65] = attempt >> 8; H(coins, sizeof coins, key, x, xn, 3, in, 66); SECRET(coins, sizeof coins); draw(s, coins);
        stretch(z, key, s, MASKS); hashed(bits, key, x, xn, s[0], z, v, claim, n); SECRET(bits, 16);
        if (!shown(walk(s, sk, bits, coins + 2*DRAWS))) { refused[0]++; continue; }
        int over = 0; FOR(r, 4) FOR(j, 256) over |= ((r ? ZMAX : 8) - s[r][j]) | ((r ? ZMAX : 8) + s[r][j]);
        if (shown(over < 0)) { refused[1]++; continue; }
        stretch(z, key, s, MASKS); if (!shown(tests(key, s[0], z, v, n, 1))) { refused[2]++; continue; }
        PUBLIC(s, sizeof s);
        if (encode(proof, key, s)) return BODY + n;
        refused[3]++;
    }
    return 0;
}
