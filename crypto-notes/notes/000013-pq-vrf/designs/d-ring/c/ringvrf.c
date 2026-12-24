// The Ascon ring VRF for 2^10 keys (../README.md, sections 2 and 3). This prototype is not reentrant.
// params.h (from run.py) sets the proof's shape and the constants of the residue masks.
// -DHASHED=0 takes the seed tree and the challenge vectors from AES. -DHASHED=1 takes them from SHAKE128.
#include "../../../model/bench/prims.h"
#include <sys/random.h>
typedef B128 K;                                  // F_2[X] / (X^128 + X^7 + X^2 + X + 1)
#include "params.h"
#ifdef TAINT                                     // the checker then reports any branch or address that depends on a secret
#include "../../../code/taint/marks.h"
#else
#define SECRET(p, n)
#define PUBLIC(p, n)
#endif

enum { RING = 1024, WIRES = 1184,
       L = WIRES + SELBITS, NQ = D - 1, NM = D + 3, LW = (L + 63) / 64, LZ = (L + 511) / 512,      // committed bits, masks
       DEPTH = B / TAU, DEEP = B % TAU, LEAVES = (TAU + DEEP) << DEPTH, TAPE = (L + NM * (DEPTH + !!DEEP) + 127) / 128, ZS = (TAPE + 3) / 4,
       cHot = 64 + 320 * 4, cRing = cHot + SELBITS - NSEL, cBool = cRing + 3, CONSTRAINTS = cBool + L };
enum { FIXBITS = TAU * L,                        // the proof starts with the value v
       oSalt = 40, oFix = oSalt + 16, oGarb = oFix + (FIXBITS + 7) / 8, oAlpha = oGarb + 39 * NM,
       oPoly = oAlpha + 64, oSeeds = oPoly + 16 * NQ, oComs = oSeeds + 16 * TOPEN, oChal = oComs + 32 * TAU, oCtr = oChal + 16, PROOF = oCtr + 4 };
enum { tH0, tH1, tH2, tH3, tGrind, tKey, tInput, tOutput, tRing, tNode, tComs, tLabel, tLines, tChi };
typedef union { Z z[ZS]; K k[4 * ZS]; u64 w[8 * ZS]; u8 b[64 * ZS]; } Row;
typedef struct { K key[RING][3]; u8 hash[32]; } Ring;

// ---------------- arithmetic, bits and hashes ----------------
#define INT(x) _mm_set_epi64x(0, x)
#define ONE INT(1)
#define ZERO INT(0)
#define BIT(p, i) (((const u8 *)(p))[(i) >> 3] >> ((i) & 7) & 1)
#define CL _mm_clmulepi64_si128
#define LD(p) _mm_loadu_si128((const K *)(p))
INL u64 opaque(u64 x) {                          // stops the compiler from turning a mask into a branch
#if !__has_feature(memory_sanitizer)
  __asm__("" : "+r"(x));
#endif
  return x;
}
INL K all(u64 bit) { return _mm_set1_epi64x(opaque(-bit)); }
typedef struct { K l, m, h; } Sum;
INL void mac(Sum *u, K a, K b) { u->l ^= CL(a, b, 0); u->m ^= CL(a, b, 1) ^ CL(a, b, 16); u->h ^= CL(a, b, 17); }
INL K red(Sum u) { u.m ^= CL(u.h, INT(0x87), 1) ^ _mm_slli_si128(u.h, 8); return u.l ^ CL(u.m, INT(0x87), 1) ^ _mm_slli_si128(u.m, 8); }
INL K mul(K a, K b) { Sum u = {0}; mac(&u, a, b); return red(u); }
INL K mul64(K a, u64 b) { K m = CL(a, INT(b), 1); return CL(a, INT(b), 0) ^ CL(m, INT(0x87), 1) ^ _mm_slli_si128(m, 8); }
INL K dot(const K *a, const K *b, int n) { Sum u = {0}; FOR(i, n) mac(&u, a[i], b[i]); return red(u); }
INL u32 parity(K a) { return __builtin_parityll(a[0] ^ a[1]); }
static K inv(K a) { K r = ONE; FOR(i, 127) { a = mul(a, a); r = mul(r, a); } return r; }
INL u32 get(const void *p, int at, int n) { u64 x = 0; FOR(i, (at % 8 + n + 7) / 8) x |= (u64)((const u8 *)p)[at / 8 + i] << 8 * i; return x >> at % 8 & ((1ul << n) - 1); }
INL void add(void *p, int at, int n, u64 x) { FOR(i, (at % 8 + n + 7) / 8) ((u8 *)p)[at / 8 + i] ^= x << at % 8 >> 8 * i; }
static void add_bits(void *to, int at, const void *from, int start, int n) {
  for (int i = 0; i < n; i += 32) { int m = n - i < 32 ? n - i : 32; add(to, at + i, m, get(from, start + i, m)); }
}

typedef struct { const void *p; size_t n; } Part;
static void shake(void *out, int n, u8 tag, const Part *a, int parts) {
  u64 s[25] = {tag}; u8 *b = (u8 *)s; size_t at = 1;
  for (; parts--; a++) for (size_t i = 0; i < a->n;) {
    int m = a->n - i < 168 - at ? a->n - i : 168 - at; const u8 *p = (const u8 *)a->p + i;
    FOR(j, m) b[at + j] ^= p[j];
    i += m; if ((at += m) == 168) keccak1(s), at = 0;
  }
  b[at] ^= 31; b[167] ^= 128; keccak1(s); memcpy(out, s, n);
}
#define HASH(out, n, tag, ...) shake(out, n, tag, (Part[]){__VA_ARGS__}, sizeof((Part[]){__VA_ARGS__}) / sizeof(Part))

// Eight SHAKE128 instances at once. Each starts with a tag byte, a 7-byte index and a digest.
typedef struct { u64x8 s[25]; int at; } X8;
static const u64x8 LANE = {0, 1, 2, 3, 4, 5, 6, 7};
INL void x8_start(X8 *x, int tag, u64x8 index, const K *h) { memset(x->s, 0, sizeof x->s); x->s[0] = index << 8 | tag; UFOR(i, 4) x->s[1 + i] += ((const u64 *)h)[i]; x->at = 5; }
INL void x8_put(X8 *x, u64x8 w) { x->s[x->at++] ^= w; if (x->at == 21) keccak8(x->s), x->at = 0; }
INL void x8_end(X8 *x) { x->s[x->at] ^= 31; x->s[20] ^= 1ul << 63; x->at = 21; }
INL u64x8 x8_get(X8 *x) { if (x->at == 21) keccak8(x->s), x->at = 0; return x->s[x->at++]; }

// A long public string drawn from a digest, read in an even number of 64-byte blocks.
#if HASHED
typedef X8 Stream;
INL void stream_open(Stream *s, int tag, const K *h) { x8_start(s, tag, LANE, h); x8_end(s); }
NOINL void stream_read(Stream *s, Z *o, int n) { FOR(i, n) o[i] = (Z)x8_get(s); }
#else
typedef struct { K rk[15]; u64 ctr; } Stream;
INL void stream_open(Stream *s, int tag, const K *h) { aes256_ks(s->rk, h[0], h[1]); s->ctr = (u64)tag << 56; }
NOINL void stream_read(Stream *s, Z *o, int n) { aesctr(s->rk, 14, (K *)o, 4 * n, s->ctr); s->ctr += 4 * n; }
#endif
static void uniform(K *o, int n, int tag, const K *h) { Stream s; stream_open(&s, tag, h); stream_read(&s, (Z *)o, (n + 7) / 8 * 2); }

// Working memory that holds secrets. The prover erases it.
static struct {
  Row rows[B + 3], total[TAU], tape[64], sums[128 + 312], committed;
  K node[2 * LEAVES] AL, y[L] AL, u[L + NM], v[L + NM + 8], fold[PLACES];
} S;

// ---------------- the function ----------------
static const int ROT[5][2] = {{19, 28}, {61, 39}, {1, 6}, {10, 17}, {7, 41}};
#define RC(r) (0xf0 - 15 * (r))
#define AND(a, b) ((a) & (b))
#define SBOX(T, x, M, one) { T t[5]; x[0] ^= x[4]; x[4] ^= x[3]; x[2] ^= x[1]; UFOR(i, 5) t[i] = M(x[(i+1)%5] ^ one, x[(i+2)%5]); \
  UFOR(i, 5) x[i] ^= t[i]; x[1] ^= x[0]; x[0] ^= x[4]; x[3] ^= x[2]; x[2] ^= one; }
#define UNBOX(T, x, M, one) { T t[5]; x[2] ^= one; x[3] ^= x[2]; x[0] ^= x[4]; x[1] ^= x[0]; UFOR(i, 5) t[i] = x[(i+2)%5] ^ M(x[(i+3)%5] ^ one, x[(i+4)%5]); \
  UFOR(i, 5) t[i] = M(x[(i+1)%5] ^ one, t[i]); UFOR(i, 5) x[i] ^= t[i]; x[2] ^= x[1]; x[4] ^= x[3]; x[0] ^= x[4]; }
INL void lambda(u64 *x, int n) { UFOR(t, n) { UFOR(i, 5) x[i] ^= ROL(x[i], -(ROT[i][0] << t) & 63) ^ ROL(x[i], -(ROT[i][1] << t) & 63); } }   // n = 6 inverts n = 1

// y = F(k, h). The state after round r is appended to 'wires' if bit r of 'cuts' is set.
static u8 *F(u8 *y, const u8 *sk, const u64 *h, int cuts, u8 *wires) {
  u64 k[3] = {0}; memcpy(k, sk, 20); u64 x[5] = {h[0] ^ k[0], h[1], h[2] ^ k[2], h[3], h[4] ^ k[1]};
  FOR(r, 12) {
    if (cuts >> r & 1) memcpy(wires, x, 40), wires += 40;
    x[2] ^= RC(r); SBOX(u64, x, AND, ~0ul)
    if (r == 11) x[3] ^= k[0], x[4] ^= k[1];
    lambda(x, 1);
  }
  memcpy(y, x, 40); return wires;
}
static u64 hKey[5]; static K interpolate[D][D];
void vrf_init(void) {                            // constants only
  HASH(hKey, 40, tKey, {"", 0});
  FOR(p, D) {                                    // the Lagrange polynomials at 1, ..., D that vanish at 0
    K c[D + 1] = {ONE}, den = INT(p + 1);
    FOR(o, D) if (o != p) { for (int j = D; j >= 0; j--) c[j] = mul64(c[j], o + 1) ^ (j ? c[j - 1] : ZERO); den = mul64(den, (o + 1) ^ (p + 1)); }
    den = inv(den); FOR(j, D) interpolate[j][p] = mul(c[j], den);
  }
}
static void coins(void *p, int n) { CHECK(getrandom(p, n, 0) == n); SECRET(p, n); }
void vrf_keygen(u8 *pk, u8 *sk) { coins(sk, 20); F(pk, sk, hKey, 0, 0); PUBLIC(pk, 40); }
void vrf_eval(u8 *output, const u8 *sk, const u8 *x, size_t xn) {
  u64 h[5]; u8 v[40]; HASH(h, 40, tInput, {x, xn}); F(v, sk, h, 0, 0); HASH(output, 32, tOutput, {v, 40}, {x, xn});
}
void ring_load(Ring *r, const u8 *keys) {        // every 40-byte string is a permitted key
  FOR(i, RING) { r->key[i][2] = ZERO; memcpy(r->key[i], keys + 40 * i, 40); }
  HASH(r->hash, 32, tRing, {keys, 40 * RING});
}

// ---------------- the constraints, at a point over K ----------------
INL Z window(const Z *z, int j) {
  Z a = z[j / 4 % 16], b = z[(j / 4 + 1) % 16];
  return j % 4 == 0 ? a : j % 4 == 1 ? _mm512_alignr_epi64(b, a, 2) : j % 4 == 2 ? _mm512_alignr_epi64(b, a, 4) : _mm512_alignr_epi64(b, a, 6);
}
INL void lambdaK(K *s, int n) {
  UFOR(i, 5) {
    Z z[16], o[16]; UFOR(j, 16) z[j] = ((Z *)s)[16 * i + j];
    UFOR(t, n) { UFOR(j, 16) o[j] = z[j] ^ window(z, 4 * j + (ROT[i][0] << t)) ^ window(z, 4 * j + (ROT[i][1] << t)); UFOR(j, 16) z[j] = o[j]; }
    UFOR(j, 16) ((Z *)s)[16 * i + j] = z[j];
  }
}
NOINL void mix(K *s) { lambdaK(s, 1); }
NOINL void unmix(K *s) { lambdaK(s, 6); }
INL void constant(K *s, int r) { FOR(j, 8) s[128 + j] ^= INT(RC(r) >> j & 1); }
#define COLUMNS(BOX) FOR(j, 64) { K x[5]; UFOR(i, 5) x[i] = s[64 * i + j]; BOX(K, x, mul, ONE) UFOR(i, 5) s[64 * i + j] = x[i]; }
NOINL void forwards(K *s, int r) { constant(s, r); COLUMNS(SBOX) mix(s); }
NOINL void backwards(K *s, int r) { unmix(s); COLUMNS(UNBOX) constant(s, r); }
// The state after round 1 (from h) or after round 11 (from v). It is affine in w = (k1, k2, k3, k1 AND k2).
NOINL void outer_round(K *s, const void *pub, int last, const K *w) {
  u64 m[5][5], p[5]; memcpy(p, pub, 40); if (last) lambda(p, 6); else p[2] ^= RC(0);
  FOR(k, 5) {
    u64 *x = m[k]; memcpy(x, p, 40); x[3 * last] ^= -(u64)(k & 1); x[4] ^= -(u64)(k >> 1 & 1);
    if (last) UNBOX(u64, x, AND, ~0ul) else { x[2] ^= -(u64)(k >> 2); SBOX(u64, x, AND, ~0ul) }
  }
  FOR(i, 5) {
    u64 c[4] = {m[0][i] ^ m[1][i], m[0][i] ^ m[2][i], (u32)(m[0][i] ^ m[4][i]), m[0][i] ^ m[1][i] ^ m[2][i] ^ m[3][i]};
    FOR(j, 16) {
      Z z = _mm512_maskz_set1_epi64(_pdep_u32(m[0][i] >> 4 * j, 0x55), 1);
      UFOR(k, 4) z = _mm512_mask_xor_epi64(z, 3 * _pdep_u32(c[k] >> 4 * j, 0x55), z, ((Z *)w)[(k < 3 ? 16 * k : 40) + j]);
      ((Z *)s)[16 * i + j] = z;
    }
  }
  if (last) constant(s, 11); else mix(s);
}
static struct { u64 hInput[5]; u8 value[40]; K chi[CONSTRAINTS + 8] AL, weight[320], table[PLACES], R[4 * (L + NQ) + 8] AL; } P;    // public
static void draw_chi(const K *h2, const Ring *ring) {
  uniform(P.chi, CONSTRAINTS, tChi, h2);
  FOR(i, 320) P.weight[i] = i % 128 ? mul64(P.weight[i - 1], 2) : P.chi[cRing + i / 128];
  FOR(i, PLACES) P.table[i] = i < RING ? dot(ring->key[i], P.chi + cRing, 3) : P.table[RING - 1];
}
// The random combination of all constraints, given the committed string y and the wires w with which it starts.
NOINL K constraints(const K *y, const K *w) {
  K a[320] AL, b[320] AL; Sum sum = {0}; const K *chi = P.chi, *next = w + 224, *s = y + WIRES, *in = P.table;
  FOR(j, 64) mac(&sum, *chi++, w[160 + j] ^ mul(w[j], w[64 + j]));
  FOR(key, 2) {
    outer_round(a, key ? hKey : P.hInput, 0, w);
    for (int r = 1; r < 11;) {
      int end = r + 5, meet = end - 2, known = !key && end == 11;
      if (known) outer_round(b, P.value, 1, w); else memcpy(b, next, sizeof b);
      for (; r < meet; r++) forwards(a, r);
      for (r = end; r > meet; r--) backwards(b, r - 1);
      FOR(j, 320) mac(&sum, *chi++, a[j] ^ b[j]);
      if (!known) memcpy(a, next, sizeof a), next += 320;
      r = end;
    }
  }
  forwards(a, 11);
  memset(b, 0, sizeof b); memcpy(b + 192, w, 128 * sizeof(K)); mix(b);
  FOR(j, 320) mac(&sum, P.weight[j], a[j] ^ b[j]);
  int n = PLACES;
  FOR(t, NSEL) {                                 // each one-hot vector is checked, and folds the table
    int len = SEL[t]; K before = s[0]; n /= len;
    for (int k = 1; k < len - 1; k++) mac(&sum, *chi++, mul(s[k], before)), before ^= s[k];
    FOR(i, n) { const K *e = in + len * i; Sum f = {e[len - 1]}; FOR(k, len - 1) mac(&f, s[k], e[k] ^ e[len - 1]); S.fold[i] = red(f); }
    in = S.fold; s += len - 1;
  }
  FOR(c, L) mac(&sum, P.chi[cBool + c], red((Sum){CL(y[c], y[c], 0) ^ y[c], ZERO, CL(y[c], y[c], 17)}));
  return red(sum) ^ in[0];
}

// ---------------- the seed tree: node p has the children 2p and 2p + 1 ----------------
INL int depth(int i) { return DEPTH + (i < DEEP); }
INL int first_bit(int i) { return i * DEPTH + (i < DEEP ? i : DEEP); }
INL int position(int i, int j) { return LEAVES + i + (j >> DEPTH ? (TAU << DEPTH) + (j - (1 << DEPTH)) * DEEP : j * TAU); }
INL int hidden(const K *c, int i) { return get(c, first_bit(i), depth(i)); }
// Eight nodes each give 32 bytes (children or a commitment), and a tape if they are leaves.
INL void generate(K *out, Row *tape, const int blocks, const K *h0, int p, int step) {
#if HASHED
  X8 x; u64x8 lo, hi; x8_start(&x, tNode, LANE * step + p, h0);
  UFOR(a, 8) lo[a] = S.node[p + a * step][0], hi[a] = S.node[p + a * step][1];
  x8_put(&x, lo); x8_put(&x, hi); x8_end(&x);
  UFOR(c, blocks) { lo = x8_get(&x); hi = x8_get(&x); UFOR(a, 8) *(c < 2 ? out + 2 * a + c : tape[a].k + (c - 2)) = (K){lo[a], hi[a]}; }
#else                                            // as in FAEST-EM: AES-128 keyed by the node, on a salted counter
  K rk[11][8], k[8]; UFOR(a, 8) rk[0][a] = k[a] = S.node[p + a * step];
  UFOR(r, 10) { UFOR(a, 8) rk[r + 1][a] = k[a] = kmix(k[a]) ^ ksub(k[a], RCON[r]); }
  UFOR(a, 8) k[a] = rk[0][a] ^ h0[0] ^ _mm_set_epi64x(p + a * step, 0);
  KEEP(rk);
  _Pragma("GCC unroll 1") FOR(c, blocks) {
    K x[8]; UFOR(a, 8) x[a] = k[a] ^ INT(c);
    UFOR(r, 9) { UFOR(a, 8) x[a] = _mm_aesenc_si128(x[a], rk[r + 1][a]); }
    UFOR(a, 8) x[a] = _mm_aesenclast_si128(x[a], rk[10][a]);
    if (c < 2) { UFOR(a, 8) out[2 * a + c] = x[a]; } else { UFOR(a, 8) tape[a].k[c - 2] = x[a]; }
    KEEP(rk);
  }
#endif
}
NOINL void children(K *out, const K *h0, int p) { generate(out, 0, 2, h0, p, 1); }
NOINL void leaves(K *com, Row *tape, const K *h0, int i, int j) { generate(com, tape, 2 + TAPE, h0, position(i, j), j >> DEPTH ? DEEP : TAU); }
// The number of nodes that open all but the hidden leaves. The challenge zero is refused.
static int opening_size(const K *c) {
  u32 path[TAU], any = 0; int nodes = 1;
  UFOR(i, TAU) {
    u32 j = hidden(c, i), p = position(i, j), z = __builtin_clz(p), nearest = 1u << 30; path[i] = p << z; any |= j;
    UFOR(k, i) { u32 x = path[i] ^ path[k]; nearest = x < nearest ? x : nearest; }
    nodes += 32 - z - __builtin_clz(nearest);
  }
  return any ? nodes + 1 - 2 * TAU : TOPEN + 1;
}
static int ascending(const void *a, const void *b) { return *(int *)a - *(int *)b; }
static int copath(int *out, const K *c) {        // those nodes in order, and then a zero
  int path[TAU * 24], n = 0, m = 0, count = 0;
  FOR(i, TAU) for (int p = position(i, hidden(c, i)); p > 1; p /= 2) path[n++] = p;
  qsort(path, n, sizeof(int), ascending); FOR(i, n) if (!m || path[m - 1] != path[i]) path[m++] = path[i];
  FOR(i, m) if (i + 1 < m && path[i + 1] == (path[i] ^ 1)) i++; else out[count++] = path[i] ^ 1;
  out[count] = 0; return count;
}
// Grows the tree, hashes the leaves' commitments, and sums their tapes by each bit of the index.
// The verifier passes its proof and the opened nodes. Its hidden leaves hold junk, which cancels.
NOINL void expand(u64x8 *digest, const K *h0, const u8 *proof, const int *open) {
  K com[128] AL, c = proof ? LD(proof + oChal) : ZERO; int used = 0; X8 x; x8_start(&x, tComs, LANE, h0);
  for (int p = 2;; p += p < 8 ? p : 8) {
    while (proof && open[used] && open[used] < 2 * p) S.node[open[used]] = LD(proof + oSeeds + 16 * used), used++;
    if (p == LEAVES) break;
    if (p < 8) children(com, h0, p), memcpy(S.node + 2 * p, com, 32 * p); else children(S.node + 2 * p, h0, p);
  }
  FOR(i, TAU) {
    Row *rows = S.rows + first_bit(i), *total = S.total + i; int hid = proof ? hidden(&c, i) : -1;
    memset(rows, 0, depth(i) * sizeof(Row)); memset(total, 0, sizeof(Row));
    for (int j = 0; j < 1 << depth(i); j += 64) {
      FOR(g, 8) leaves(com + 16 * g, S.tape + 8 * g, h0, i, j + 8 * g);
      if ((hid & ~63) == j) memcpy(com + 2 * (hid & 63), proof + oComs + 32 * i, 32);
      FOR(z, ZS) {
        Z t[64]; UFOR(a, 64) t[a] = S.tape[a].z[z];
        UFOR(b, 6) { Z odd = rows[b].z[z]; UFOR(a, 32 >> b) odd ^= t[2 * a + 1], t[a] = t[2 * a] ^ t[2 * a + 1]; rows[b].z[z] = odd; }
        total->z[z] ^= t[0]; for (int k = j; k; k &= k - 1) rows[__builtin_ctz(k)].z[z] ^= t[0];
      }
      FOR(a, 32) x8_put(&x, ((u64x8 *)com)[a]);
    }
    if (!proof) continue;
    add_bits(total, 0, proof + oFix, i * L, L);
    FOR(t, depth(i)) if (hid >> t & 1) FOR(z, ZS) rows[t].z[z] ^= total->z[z];
  }
  x8_end(&x); FOR(a, 4) digest[a] = x8_get(&x);
}

// ---------------- tags and residue masks ----------------
static u64x8 hash_labels(const K *h0, int e, const Row *offset) {
  X8 x; x8_start(&x, tLabel, LANE + e, h0);
  FOR(i, LW) { u64x8 w; UFOR(a, 8) w[a] = S.sums[128 + e + a].w[i]; if (offset) w ^= offset->w[i]; x8_put(&x, i < L / 64 ? w : w & ((1ul << L % 64) - 1)); }
  x8_end(&x); return x8_get(&x) & ((1 << NM) - 1);
}
// Sets S.v to the prover's intercepts, and writes 'garbled'; or to the verifier's tags, given 'received' and the challenge.
NOINL void tags(const K *h0, u8 *garbled, const u8 *received, K c) {
  u32 h[312]; memset(S.sums, 0, sizeof S.sums);
  FOR(t, (B + 3) / 4) {                          // sums[r] applies FORM[r] to the rows: 128 for the remaindering map, and 312 labels
    Z tab[16][LZ]; memset(tab, 0, sizeof *tab);
    FOR(k, 4) FOR(j, 1 << k) FOR(z, LZ) tab[j + (1 << k)][z] = tab[j][z] ^ S.rows[4 * t + k].z[z];
    FOR(r, 440) { int j = ((const u8 *)(FORM + r))[t / 2] >> t % 2 * 4 & 15; FOR(z, LZ) S.sums[r].z[z] ^= tab[j][z]; }
  }
  FOR(i, (L + 7) / 8) {
    Z col[2]; FOR(r, 128) ((u8 *)col)[r] = S.sums[r].b[i];
    UFOR(k, 8) { UFOR(z, 2) ((u64 *)(S.v + 8 * i + k))[z] = _mm512_test_epi8_mask(col[z], _mm512_set1_epi8(1 << k)); }
  }
  for (int e = 0; e < 312; e += 8) {
    u64x8 x = hash_labels(h0, e, 0), other = garbled ? hash_labels(h0, e, &S.committed) : x;
    FOR(a, 8) {
      int p = e + a; u32 g = x[a] ^ other[a]; h[p] = x[a];
      if (garbled) { UFOR(m, NM) g ^= parity(FMASK[p] & S.u[L + m]) << m; add(garbled, p * NM, NM, g); }
      else h[p] ^= get(received, p * NM, NM) & -parity(FORM[128 + p] & c);
    }
  }
  FOR(m, NM) {
    K x = ZERO; FOR(e, 312) x ^= WPRODUCT[e] & all(h[e] >> m & 1);
    FOR(i, TAU) {
      int n = depth(i), at = first_bit(i); u32 r = 0;
      for (int t = n; t--;) { r = r << 1 ^ get(S.rows + at + t, L + m * n, n); r ^= MODULUS[i] & opaque(-(r >> n)); }
      FOR(t, n) x ^= WTREE[at + t] & all(r >> t & 1);
    }
    S.v[L + m] = x;
  }
}
static void line_check(K *o, const K *z) { FOR(t, 4) o[t] = dot(P.R + t * (L + NQ), z, L + NQ) ^ z[L + NQ + t]; }

// ---------------- proving and verifying ----------------
typedef struct { const Ring *ring; const u8 *x; size_t xn; const u8 *m; size_t mn; } Statement;
static void begin(K *h0, const Statement *s, const u8 *proof) {
  u32 params[] = {RING, 0, HASHED, D, TAU, B, GRIND, TOPEN}; u64 xn = s->xn;
  HASH(h0, 32, tH0, {params, sizeof params}, {s->ring->hash, 32}, {proof, oFix}, {&xn, 8}, {s->x, xn}, {s->m, s->mn});
  HASH(P.hInput, 40, tInput, {s->x, xn}); memcpy(P.value, proof, 40);
}
INL int challenges(K *c, const K *h3, u64 ctr) { // eight counters; bit a of the result says that counter a has its zero bits
  X8 x; x8_start(&x, tGrind, LANE + ctr, h3); x8_end(&x); u64x8 lo = x8_get(&x), hi = x8_get(&x);
  UFOR(a, 8) c[a] = (K){lo[a], hi[a]};
  return _mm512_testn_epi64_mask((Z)x8_get(&x), _mm512_set1_epi64((1 << GRIND) - 1));
}
typedef struct { u8 value[40], wires[WIRES / 8]; u32 selector; } Witness;
static int make_witness(Witness *w, const u8 *sk, const Statement *s) {
  u64 h[5]; K pk[3] = {0}; u32 index = 0, found = 0, at = 0; int cuts = 1 << 6;
  HASH(h, 40, tInput, {s->x, s->xn}); memcpy(w->wires, sk, 20); FOR(i, 8) w->wires[20 + i] = sk[i] & sk[8 + i];
  F((u8 *)pk, sk, hKey, cuts | 1 << 11, F(w->value, sk, h, cuts, w->wires + 28));
  FOR(i, RING) {                                 // the index is secret, so read every key
    const K *k = s->ring->key[i]; K x = (k[0] ^ pk[0]) | (k[1] ^ pk[1]) | (k[2] ^ pk[2]);
    u64 d = x[0] | x[1]; u32 same = opaque(((d | -d) >> 63) - 1); index ^= (index ^ i) & same; found |= same;
  }
  w->selector = 0;
  UFOR(t, NSEL) { u32 q = index * ((65535 + SEL[t]) / SEL[t]) >> 16; w->selector |= (1 << (index - q * SEL[t]) & ((1 << (SEL[t] - 1)) - 1)) << at; index = q; at += SEL[t] - 1; }
  PUBLIC(&found, 4); return found & 1;
}
NOINL void prove(u8 *proof, const Statement *s, const Witness *w) {
  K h0[2], h1[2], h2[2], h3[2], alpha[4], beta[4], at[D], A[D], c[8], com[16]; u64x8 digest[4]; u8 random[48 + NM]; int open[TOPEN + 1];
  coins(random, sizeof random); memset(proof, 0, PROOF); memcpy(proof, w->value, 40); memcpy(proof + oSalt, random, 16); PUBLIC(proof, oFix);
  begin(h0, s, proof); memcpy(S.node + 2, random + 16, 32); expand(digest, h0, 0, 0);

  Row *y = &S.committed; memset(y, 0, sizeof *y);
  add_bits(y, 0, w->wires, 0, WIRES);
  add(y, WIRES, SELBITS, w->selector);
  FOR(i, TAU) { Row f; FOR(z, ZS) f.z[z] = S.total[i].z[z] ^ y->z[z]; add_bits(proof + oFix, i * L, &f, 0, L); }
  FOR(i, L) S.u[i] = INT(BIT(y, i));
  FOR(m, NM) {                                   // a uniform element with the residues that the groups give
    K x = mul64(PRODUCT, random[48 + m] & ((1 << (128 - B)) - 1)); _Static_assert(B >= 120, "one random byte completes a mask");
    FOR(i, TAU) { u32 r = get(S.total + i, L + m * depth(i), depth(i)); FOR(t, depth(i)) x ^= LIFT[first_bit(i) + t] & all(r >> t & 1); }
    S.u[L + m] = x;
  }
  tags(h0, proof + oGarb, 0, ZERO); PUBLIC(proof, oAlpha); PUBLIC(digest, 256);
  HASH(h1, 32, tH1, {h0, 32}, {digest, 256}, {proof + oFix, oAlpha - oFix});
  uniform(P.R, 4 * (L + NQ), tLines, h1); line_check(alpha, S.u); line_check(beta, S.v); memcpy(proof + oAlpha, alpha, 64); PUBLIC(proof, oPoly); PUBLIC(beta, 64);
  HASH(h2, 32, tH2, {h1, 32}, {proof + oAlpha, oPoly - oAlpha}, {beta, 64});

  draw_chi(h2, s->ring);
  FOR(p, D) {                                    // evaluate along the line u + z v, where z stands for 1/Delta
    FOR(i, L) S.y[i] = S.u[i] ^ mul64(S.v[i], p + 1);
    at[p] = constraints(S.y, S.y);
  }
  FOR(j, D) A[j] = dot(interpolate[j], at, D);   // the coefficient of z^(j + 1)
  FOR(m, NQ) A[NQ - 1 - m] ^= S.u[L + m], A[NQ - m] ^= S.v[L + m];
  PUBLIC(A, sizeof A); memcpy(proof + oPoly, A, 16 * NQ); HASH(h3, 32, tH3, {h2, 32}, {A, sizeof A});

  u32 ctr = 0;
  for (;; ctr += 8) {
    int ok = challenges(c, h3, ctr);
    while (ok && opening_size(c + __builtin_ctz(ok)) > TOPEN) ok &= ok - 1;
    if (ok) { ctr += __builtin_ctz(ok); c[0] = c[ctr % 8]; break; }
  }
  memcpy(proof + oChal, c, 16); memcpy(proof + oCtr, &ctr, 4);
  int n = copath(open, c); FOR(i, n) memcpy(proof + oSeeds + 16 * i, S.node + open[i], 16);
  FOR(i, TAU) { int j = hidden(c, i); leaves(com, S.tape, h0, i, j & ~7); memcpy(proof + oComs + 32 * i, com + 2 * (j & 7), 32); }
  PUBLIC(proof, PROOF); memset(&S, 0, sizeof S); KEEP(&S);
}
int vrf_prove(u8 *proof, const u8 *sk, const Statement *s) {      // returns 0 if the key is not in the ring
  Witness w; int ok = make_witness(&w, sk, s); if (ok) prove(proof, s, &w);
  memset(&w, 0, sizeof w); KEEP(&w); return ok;
}
int vrf_verify(u8 *output, const Statement *s, const u8 *proof, size_t length) {
  K h0[2], h1[2], h2[2], h3[2], beta[4], again[8], delta = ZERO; u64x8 digest[4]; int open[TOPEN + 1]; u32 ctr;
  if (length != PROOF || (FIXBITS % 8 && proof[oGarb - 1] >> FIXBITS % 8)) return 0;
  K c = LD(proof + oChal); memcpy(&ctr, proof + oCtr, 4);
  if (opening_size(&c) > TOPEN) return 0;
  for (int i = 16 * copath(open, &c); i < 16 * TOPEN; i++) if (proof[oSeeds + i]) return 0;

  begin(h0, s, proof); expand(digest, h0, proof, open); tags(h0, 0, proof + oGarb, c);
  FOR(r, B) if (BIT(&c, r)) delta ^= LIFT[r];
  HASH(h1, 32, tH1, {h0, 32}, {digest, 256}, {proof + oFix, oAlpha - oFix});
  uniform(P.R, 4 * (L + NQ), tLines, h1); line_check(beta, S.v); FOR(t, 4) beta[t] ^= mul(LD(proof + oAlpha + 16 * t), delta);
  HASH(h2, 32, tH2, {h1, 32}, {proof + oAlpha, oPoly - oAlpha}, {beta, 64});

  K z = inv(delta); FOR(i, L) S.y[i] = mul(S.v[i], z);
  draw_chi(h2, s->ring);
  K last = mul(constraints(S.y, S.y), delta);
  FOR(j, NQ) last = mul(last ^ LD(proof + oPoly + 16 * j), delta) ^ S.v[L + NQ - 1 - j];
  HASH(h3, 32, tH3, {h2, 32}, {proof + oPoly, 16 * NQ}, {&last, 16});
  if (!(challenges(again, h3, ctr) & 1) || memcmp(again, &c, 16)) return 0;
  HASH(output, 32, tOutput, {proof, 40}, {s->x, s->xn}); return 1;
}
