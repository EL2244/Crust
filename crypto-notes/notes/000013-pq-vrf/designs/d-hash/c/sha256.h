/* The SHA-256 compression function, in one lane and in sixteen. Words are in host order. */
#include <stdint.h>
#include <string.h>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef u32 vec __attribute__((vector_size(64)));
typedef struct { u32 w[8]; } node;
typedef struct { vec w[8]; } node16;
#define INLINE static inline __attribute__((always_inline))
#define OUTLINE static __attribute__((noinline))
#define FOR(i, n) for (u32 i = 0; i < (u32)(n); i++)
#define ALL(x) ((vec){0} + (u32)(x))

static const vec LANE = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
static const node IV = {{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}};
static const u32 K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define DEFINE_COMPRESS(name, T)                                                                  \
    INLINE void name(T s[8], T w[16]) { /* Overwrites w. */                                       \
        T a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];         \
        _Pragma("GCC unroll 64") FOR(i, 64) {                                                     \
            if (i >= 16) {                                                                        \
                T x = w[(i + 1) & 15], y = w[(i + 14) & 15];                                      \
                w[i & 15] += (ROR(x, 7) ^ ROR(x, 18) ^ x >> 3) + w[(i + 9) & 15] +                \
                             (ROR(y, 17) ^ ROR(y, 19) ^ y >> 10);                                 \
            }                                                                                     \
            T t = h + K[i] + w[i & 15] + (g ^ (e & (f ^ g))) + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)); \
            T v = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + (b ^ ((a ^ b) & (b ^ c)));              \
            h = g, g = f, f = e, e = d + t, d = c, c = b, b = a, a = t + v;                       \
        }                                                                                         \
        s[0] += a, s[1] += b, s[2] += c, s[3] += d, s[4] += e, s[5] += f, s[6] += g, s[7] += h;   \
    }
DEFINE_COMPRESS(compress, u32)
DEFINE_COMPRESS(compress16, vec)

OUTLINE void block(node *s, const u32 *in) { u32 w[16]; FOR(i, 16) w[i] = in[i]; compress(s->w, w); }
OUTLINE void block16(node16 *s, const vec *in) { vec w[16]; FOR(i, 16) w[i] = in[i]; compress16(s->w, w); }

INLINE void load(u32 *w, const u8 *p, u32 n) { FOR(i, n) { u32 x; memcpy(&x, p + 4 * i, 4); w[i] = __builtin_bswap32(x); } }
INLINE void store(u8 *p, const u32 *w, u32 n) { FOR(i, n) { u32 x = __builtin_bswap32(w[i]); memcpy(p + 4 * i, &x, 4); } }
INLINE void spread(vec *v, const u32 *w, u32 n) { FOR(i, n) v[i] = ALL(w[i]); }
INLINE node get_lane(const node16 *v, u32 l) { node x; FOR(i, 8) x.w[i] = v->w[i][l]; return x; }
INLINE void set_lane(node16 *v, u32 l, const node *x) { FOR(i, 8) v->w[i][l] = x->w[i]; }
INLINE int equal(const node *a, const node *b) { u32 d = 0; FOR(i, 8) d |= a->w[i] ^ b->w[i]; return !d; }

/* Padded SHA-256 of the first n words of w, which is zero from there to the end of the last block. */
#define BLOCKS(n) (((n) + 18) / 16)
INLINE node hash(u32 *w, u32 n) {
    node s = IV;
    w[n] = 1u << 31, w[16 * BLOCKS(n) - 1] = 32 * n;
    FOR(b, BLOCKS(n)) block(&s, w + 16 * b);
    return s;
}
INLINE void hash16(node16 *s, vec *w, u32 n) { /* Here the rest of w need not be zero. */
    for (u32 i = n + 1; i < 16 * BLOCKS(n); i++) w[i] = ALL(0);
    w[n] = ALL(1u << 31), w[16 * BLOCKS(n) - 1] = ALL(32 * n);
    spread(s->w, IV.w, 8);
    FOR(b, BLOCKS(n)) block16(s, w + 16 * b);
}

/* Padded SHA-256 of n words followed by len bytes. */
static node hash_message(const u32 *head, u32 n, const u8 *m, size_t len) {
    node s = IV;
    u64 bits = 8 * (4 * (u64)n + len);
    u32 w[16];
    u8 buf[64];
    for (; n >= 16; n -= 16, head += 16) block(&s, head);
    store(buf, head, n);
    size_t fill = 4 * n;
    while (fill + len >= 64) {
        memcpy(buf + fill, m, 64 - fill);
        m += 64 - fill, len -= 64 - fill, fill = 0;
        load(w, buf, 16), block(&s, w);
    }
    memset(buf + fill, 0, 64 - fill), memcpy(buf + fill, m, len);
    buf[fill + len] = 0x80;
    load(w, buf, 16);
    if (fill + len > 55) block(&s, w), memset(w, 0, 64);
    w[14] = bits >> 32, w[15] = bits;
    block(&s, w);
    return s;
}
