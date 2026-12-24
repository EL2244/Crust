/* SHAKE256, SHA-384, SHA-512 and expand_message_xmd in portable C, for the timings from a message. */
#include "hash.h"
#include <string.h>

static uint64_t rol(uint64_t x, unsigned n) { return x << n | x >> (-n & 63); }
static uint64_t ror(uint64_t x, unsigned n) { return x >> n | x << (-n & 63); }

/* ---- FIPS 202 ---- */
static void keccak(uint64_t a[25]) {
  static const uint64_t rc[24] = {
      0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
      0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
      0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
      0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
  static const unsigned char rho[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  for (int round = 0; round < 24; round++) {
    uint64_t c[5], d[5], e[25];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1);
#pragma GCC unroll 5
    for (int y = 0; y < 5; y++) { /* row y of the result, from the lanes that pi brings there */
      uint64_t b[5];
#pragma GCC unroll 5
      for (int x = 0; x < 5; x++) b[x] = rol(a[(x + 3 * y) % 5 + 5 * x] ^ d[(x + 3 * y) % 5], rho[(x + 3 * y) % 5 + 5 * x]);
#pragma GCC unroll 5
      for (int x = 0; x < 5; x++) e[x + 5 * y] = b[x] ^ (~b[(x + 1) % 5] & b[(x + 2) % 5]);
    }
    e[0] ^= rc[round];
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) a[i] = e[i];
  }
}

/* For little-endian processors. */
void shake256(uint8_t *out, size_t out_len, const uint8_t *in, size_t len) {
  enum { RATE = 136 };
  uint64_t a[25] = {0}, block[RATE / 8];
  for (;; in += RATE, len -= RATE) {
    size_t n = len < RATE ? len : RATE;
    memset(block, 0, RATE);
    memcpy(block, in, n);
    if (n < RATE) ((uint8_t *)block)[n] ^= 0x1f, ((uint8_t *)block)[RATE - 1] ^= 0x80;
    for (int i = 0; i < RATE / 8; i++) a[i] ^= block[i];
    keccak(a);
    if (n < RATE) break;
  }
  for (; out_len > RATE; out += RATE, out_len -= RATE) memcpy(out, a, RATE), keccak(a);
  memcpy(out, a, out_len);
}

/* ---- FIPS 180-4 ---- */
static const uint64_t K[80] = {
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538,
    0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe,
    0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235,
    0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab,
    0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
    0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218,
    0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8, 0x1e376c085141ab53,
    0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c,
    0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
    0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817};
static const uint64_t IV384[8] = {
    0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
    0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4};
static const uint64_t IV512[8] = {
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};

static void compress(uint64_t h[8], const uint8_t block[128]) {
  uint64_t w[16], v[8];
  memcpy(w, block, 128);
  memcpy(v, h, 64);
#pragma GCC unroll 80
  for (int i = 0; i < 80; i++) {
    uint64_t *x = &w[i % 16], w1 = w[(i + 1) % 16], w14 = w[(i + 14) % 16];
    if (i < 16) *x = __builtin_bswap64(*x);
    else *x += (ror(w1, 1) ^ ror(w1, 8) ^ w1 >> 7) + w[(i + 9) % 16] + (ror(w14, 19) ^ ror(w14, 61) ^ w14 >> 6);
#define V(j) v[(80 + (j) - i) % 8]
    uint64_t t = V(7) + (ror(V(4), 14) ^ ror(V(4), 18) ^ ror(V(4), 41)) + (V(6) ^ (V(4) & (V(5) ^ V(6)))) + K[i] + *x;
    V(3) += t;
    V(7) = t + (ror(V(0), 28) ^ ror(V(0), 34) ^ ror(V(0), 39)) + ((V(0) & V(1)) | (V(2) & (V(0) | V(1))));
  }
  for (int i = 0; i < 8; i++) h[i] += v[i];
}

/* The digest of 'before' bytes, already in the state, and one last block with len < 112 bytes. */
static void finish(uint8_t *out, size_t size, const uint64_t state[8], size_t before, uint8_t block[128], size_t len) {
  uint64_t h[8], bits = __builtin_bswap64(8 * (before + len));
  memcpy(h, state, 64);
  memset(block + len, 0, 128 - len);
  block[len] = 0x80;
  memcpy(block + 120, &bits, 8);
  compress(h, block);
  for (size_t i = 0; i < 8; i++) h[i] = __builtin_bswap64(h[i]);
  memcpy(out, h, size);
}

void xmd_init(struct xmd *x, size_t size) {
  static const uint8_t zeros[128];
  x->size = size;
  x->iv = size == 48 ? IV384 : IV512;
  memcpy(x->padded, x->iv, 64);
  compress(x->padded, zeros);
}

void xmd(const struct xmd *x, uint8_t *out, size_t out_len, const uint8_t *msg, size_t len, const uint8_t *tag, size_t tag_len) {
  uint8_t block[128], b0[64], b[64] = {0};
  memcpy(block, msg, len);
  block[len] = out_len >> 8, block[len + 1] = out_len & 255, block[len + 2] = 0;
  memcpy(block + len + 3, tag, tag_len);
  block[len + 3 + tag_len] = tag_len;
  finish(b0, x->size, x->padded, 128, block, len + tag_len + 4);
  for (size_t i = 1, done = 0; done < out_len; i++, done += x->size) {
    for (size_t j = 0; j < x->size; j++) block[j] = b0[j] ^ b[j];
    block[x->size] = i;
    memcpy(block + x->size + 1, tag, tag_len);
    block[x->size + 1 + tag_len] = tag_len;
    finish(b, x->size, x->iv, 0, block, x->size + tag_len + 2);
    memcpy(out + done, b, out_len - done < x->size ? out_len - done : x->size);
  }
}
