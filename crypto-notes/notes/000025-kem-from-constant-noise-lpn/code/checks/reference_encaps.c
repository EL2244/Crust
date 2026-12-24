// Gen and Encaps, written plainly from the paper. It prints the test vector, and checks that the
// ciphertext expands to the matrix plus the noise. It has no decoder and is not constant-time.
// Usage: cc -O2 reference_encaps.c && ./a.out compress.tree (on a little-endian machine)
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

enum { K = 4032, N = 1371904, W = 27, P = 3456, L = 6 * P, TAG_STEPS = 128, SLOW_STEPS = 1 << 21 };
enum { ROW_BYTES = K / 8, PK_BYTES = 40 + ROW_BYTES * L, HEADER_BYTES = 152, Y_BYTES = 7718684 };
enum { POSITIONS = 64 * (N + L), BETA_BYTES = 1040 * 168 };
static const char LABEL[] = "constLPN";

static int bit(const u8 *string, long i) { return string[i >> 3] >> (i & 7) & 1; }
static void add_bit(u8 *string, long i, int value) { string[i >> 3] ^= value << (i & 7); }

// ---- SHAKE

enum { SHAKE128 = 168, SHAKE256 = 136 };  // the rates, in bytes

#define EACH(i) _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++)

static u64 rotate(u64 x, unsigned n) { return x << n | x >> (-n & 63); }

// Keccak-f[1600], FIPS 202, sections 3.2 to 3.4. Lane (x, y) is a[x + 5 * y].
static void keccak(u64 a[25]) {
  static const u8 rho[5][5] = {  // [y][x]
      {0, 1, 62, 28, 27}, {36, 44, 6, 55, 20}, {3, 10, 43, 25, 39}, {41, 45, 15, 21, 8}, {18, 2, 61, 56, 14}};
  static const u64 constant[24] = {
      0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
      0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
      0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
      0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
  for (int round = 0; round < 24; round++) {
    u64 b[25], c[5], d[5];
    EACH(x) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    EACH(x) d[x] = c[(x + 4) % 5] ^ rotate(c[(x + 1) % 5], 1);
    EACH(y) EACH(x) {  // theta, rho, pi
      int u = (x + 3 * y) % 5;
      b[x + 5 * y] = rotate(a[u + 5 * x] ^ d[u], rho[x][u]);
    }
    EACH(y) EACH(x) a[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);  // chi
    a[0] ^= constant[round];  // iota
  }
}

static void shake(size_t rate, const void *input, size_t length, void *output, size_t wanted) {
  u64 state[25] = {0};
  u8 *bytes = (u8 *)state, *out = output;
  const u8 *in = input;
  for (; length >= rate; in += rate, length -= rate) {
    for (size_t i = 0; i < rate; i++) bytes[i] ^= in[i];
    keccak(state);
  }
  for (size_t i = 0; i < length; i++) bytes[i] ^= in[i];
  bytes[length] ^= 0x1f;
  bytes[rate - 1] ^= 0x80;
  for (size_t done = 0; done < wanted; done += rate) {
    keccak(state);
    memcpy(out + done, bytes, wanted - done < rate ? wanted - done : rate);
  }
}

// SHAKE on seed || [domain] || [index].
static void derive(int rate, const u8 *seed, int length, u64 domain, u64 index, void *output,
                   int wanted) {
  u8 input[80];
  memcpy(input, seed, length);
  memcpy(input + length, (u64[]){domain, index}, 16);
  shake(rate, input, length + 16, output, wanted);
}

// The last hash block of a chain of xi.
static void chain_end(const u8 xi[88], u64 chain, u64 steps, u8 block[SHAKE256]) {
  u8 input[128] = {0};  // xi, the chain and the step, and the link
  memcpy(input, xi, 88);
  for (u64 step = 1; step <= steps; step++) {
    u64 position = (chain << 32) + step;
    memcpy(input + 88, &position, 8);
    shake(SHAKE256, input, 128, block, SHAKE256);
    memcpy(input + 96, block, 32);
  }
}

// ---- The streams of the compression

typedef struct {
  int rate, seed_length;
  const u8 *seed;
  u64 domain, blocks_made;
  int pieces_left;
  u64 blocks[8][SHAKE128 / 8];
} Stream;

static Stream stream(int rate, const u8 *seed, int seed_length, u64 domain) {
  return (Stream){.rate = rate, .seed = seed, .seed_length = seed_length, .domain = domain};
}

static void next_piece(Stream *s, u8 piece[64]) {
  if (s->pieces_left == 0) {
    for (int i = 0; i < 8; i++)
      derive(s->rate, s->seed, s->seed_length, s->domain, s->blocks_made++, s->blocks[i], s->rate);
    s->pieces_left = s->rate / 8;
  }
  int r = s->rate / 8 - s->pieces_left--;
  for (int i = 0; i < 8; i++) memcpy(piece + 8 * i, &s->blocks[i][r], 8);
}

static u8 *read_bits(Stream *s, long bits) {
  long pieces = (bits + 511) / 512;
  u8 *string = malloc(64 * pieces);
  for (long i = 0; i < pieces; i++) next_piece(s, string + 64 * i);
  return string;
}

// ---- Compress and Expand

static u32 tree[8192];
static const u32 *node;  // the next node
static u8 *part;         // the next part of the compressed string
static Stream coins, offsets;
static u8 *beta;

static int round_bias(long x, long b, long d) { return x < 0 ? -((d - x) / b) : (x + d) / b; }

// One digit below bound[r] from each of the 32 registers.
static void draw_digits(const int bound[32], int digit[32]) {
  static uint16_t limbs[26][32];
  static int draw = 16;
  if (draw == 16) {
    for (int i = 0; i < 26; i++) next_piece(&coins, (u8 *)limbs[i]);
    draw = 0;
  }
  for (int r = 0; r < 32; r++) digit[r] = 0;
  for (int i = draw; i < 26; i++)
    for (int r = 0; r < 32; r++) {
      int product = limbs[i][r] * bound[r] + digit[r];
      limbs[i][r] = product;
      digit[r] = product >> 16;
    }
  draw++;
}

static long window_start(long slope, long i) { return 8 * (slope * (i / 16) >> 19); }

// The bits that the subtree at the next node sends. Exits unless the subtree fits the buffers.
static long sent_bits(const u32 *end, long l) {
  if (node == end || l < 64 || l % 64) exit(1);
  long kind = *node++;
  if (kind == 0) return sent_bits(end, l / 2) + sent_bits(end, l / 2);
  if (kind == 1) return l;
  long g = window_start(kind - 2, l - 1) + 192;
  if (l + g - 1 > 8L * BETA_BYTES) exit(1);
  return g;
}

// The 192 bits of a string from a given position. The string has spare bytes at its end.
static void window(const u8 *string, long position, u64 bits[3]) {
  for (int k = 0; k < 3; k++) {
    unsigned __int128 x;
    memcpy(&x, string + position / 8 + 8 * k, 16);
    bits[k] = x >> position % 8;
  }
}

static int dot(const u64 a[3], const u64 b[3]) {
  return __builtin_parityll((a[0] & b[0]) ^ (a[1] & b[1]) ^ (a[2] & b[2]));
}

// Adds G z to a word with l positions.
static void add_product(long slope, long l, const u8 *z, u8 *word) {
  for (long i = 0; i < l; i++) {
    long start = window_start(slope, i);
    u64 row[3], entries[3];
    window(beta, i + start, row);
    window(z, start, entries);
    add_bit(word, i, dot(row, entries));
  }
}

// An equation on the 192 columns from some column on.
typedef struct {
  u64 row[3];
  int value;
} Equation;

// Adds an equation to an echelon form, where echelon[c] begins at column c or is zero.
static void insert(Equation *echelon, long column, Equation e) {
  u64 *r = e.row;
  for (;;) {
    assert(r[0] | r[1] | r[2]);  // otherwise the compression aborts
    while (!(r[0] & 1)) {
      int shift = r[0] ? __builtin_ctzll(r[0]) : 63;
      r[0] = r[0] >> shift | r[1] << (64 - shift);
      r[1] = r[1] >> shift | r[2] << (64 - shift);
      r[2] >>= shift;
      column += shift;
    }
    if (!echelon[column].row[0]) break;
    for (int k = 0; k < 3; k++) r[k] ^= echelon[column].row[k];
    e.value ^= echelon[column].value;
  }
  echelon[column] = e;
}

// In the next four functions, t has the scaled biases of a node with l positions, Z is its word
// of the matrix, and e receives the word that the visit returns.
static void visit(const int8_t *t, const u8 *Z, long l, u8 *e);

static void inner_node(const int8_t *t, const u8 *Z, long l, u8 *e) {
  long half = l / 2;
  int8_t *child = calloc(half, 1);
  u8 *left = calloc(half / 8, 1), piece[64];
  for (long i = 0; i < half / 8; i++) left[i] = Z[i] ^ Z[half / 8 + i];
  for (long i = 0; i < half; i++) {
    if (i % 64 == 0) next_piece(&coins, piece);
    child[i] = round_bias(t[i] * t[half + i], 64, piece[i % 64] % 64);
  }
  visit(child, left, half, e);

  for (long i = 0; i < half; i += 32) {
    int b[32], sum[32], digit[32];
    for (int r = 0; r < 32; r++) {
      int v = (1 - 2 * bit(e, i + r)) * t[i + r];
      b[r] = 4096 + v * t[half + i + r];
      sum[r] = v + t[half + i + r];
      assert(1 <= b[r] && b[r] <= 8192);
    }
    draw_digits(b, digit);
    for (int r = 0; r < 32; r++) child[i + r] = round_bias(4096L * sum[r], b[r], digit[r]);
  }
  visit(child, Z + half / 8, half, e + half / 8);

  for (long i = 0; i < half / 8; i++) e[i] ^= e[half / 8 + i];
  free(child), free(left);
}

static void plain_leaf(const int8_t *t, const u8 *Z, long l, u8 *e) {
  u8 *c = read_bits(&coins, 8 * l);
  memset(e, 0, l / 8);
  for (long i = 0; i < l; i++) add_bit(e, i, c[i] % 128 < 64 - t[i]);
  for (long i = 0; i < l / 8; i++) *part++ = Z[i] ^ e[i];
  free(c);
}

static void coded_leaf(const int8_t *t, const u8 *Z, long l, u8 *e, long slope) {
  long g = window_start(slope, l - 1) + 192;
  u8 *c = read_bits(&coins, 8 * l), *offset = read_bits(&offsets, l);
  for (long i = 0; i < l / 8; i++) e[i] = Z[i] ^ offset[i];

  Equation *echelon = calloc(g, sizeof(Equation));
  for (long i = 0; i < l; i++) {
    if (c[i] % 64 >= abs(t[i])) continue;  // not forced
    long start = window_start(slope, i);
    Equation equation = {.value = bit(e, i) ^ (t[i] < 0)};
    window(beta, i + start, equation.row);
    insert(echelon, start, equation);
  }

  u8 *free_bits = read_bits(&coins, g), *z = calloc(g / 8 + 64, 1);
  for (long column = g - 1; column >= 0; column--) {
    const Equation *equation = &echelon[column];
    u64 known[3];
    window(z, column, known);
    int value = equation->row[0] ? dot(equation->row, known) ^ equation->value
                                 : bit(free_bits, g - 1 - column);
    add_bit(z, column, value);
    add_bit(part, g - 1 - column, value);
  }
  part += g / 8;
  add_product(slope, l, z, e);
  free(c), free(offset), free(echelon), free(free_bits), free(z);
}

static void visit(const int8_t *t, const u8 *Z, long l, u8 *e) {
  assert(l >= 64);
  u32 kind = *node++;
  if (kind == 0)
    inner_node(t, Z, l, e);
  else if (kind == 1)
    plain_leaf(t, Z, l, e);
  else
    coded_leaf(t, Z, l, e, kind - 2);
}

static void expand(long l, u8 *Y) {
  u32 kind = *node++;
  if (kind == 0) {
    expand(l / 2, Y);
    expand(l / 2, Y + l / 16);
    for (long i = 0; i < l / 16; i++) Y[i] ^= Y[l / 16 + i];
  } else if (kind == 1) {
    memcpy(Y, part, l / 8);
    part += l / 8;
  } else {
    long slope = kind - 2, g = window_start(slope, l - 1) + 192;
    u8 *offset = read_bits(&offsets, l), *z = calloc(g / 8 + 64, 1);
    for (long column = 0; column < g; column++) add_bit(z, column, bit(part, g - 1 - column));
    part += g / 8;
    memcpy(Y, offset, l / 8);
    add_product(slope, l, z, Y);
    free(offset), free(z);
  }
}

// ---- The code

static int field_multiply(int a, int b) {
  int x = 0;
  for (int i = 0; i < 10; i++)
    if (b >> i & 1) x ^= a << i;
  for (int i = 18; i >= 10; i--)
    if (x >> i & 1) x ^= 0x409 << (i - 10);
  return x;
}

static void make_message(const u32 c[5], u32 symbol[6]) {
  // The polynomial phi(g) = f0 + a g + b g^2 has the values f0, f1 and f2 at 0, 1 and 2.
  int f0 = c[0] >> 20 & 1023, f1 = c[1] >> 20 & 1023, f2 = c[2] >> 20 & 1023, a = 0;
  while ((f0 ^ field_multiply(a, 2) ^ field_multiply(f0 ^ f1 ^ a, 4)) != f2) a++;
  for (int g = 0; g < 6; g++) {
    u32 high = f0 ^ field_multiply(a, g) ^ field_multiply(f0 ^ f1 ^ a, field_multiply(g, g));
    u32 low = g < 5 ? c[g] : c[0] ^ c[1] ^ c[2] ^ c[3] ^ c[4];
    symbol[g] = high << 20 | low % (1 << 20);
  }
}

static void add_codeword(const u8 r0[48], const u32 symbol[6], u64 rows[L]) {
  static u32 vectors[5267 * 42];
  u8 input[56];
  memcpy(input, r0, 48);
  for (u64 g = 0; g < 6; g++) {
    for (u64 i = 0; i < 5267; i++) {
      u64 index = (g << 32) + i;
      memcpy(input + 48, &index, 8);
      shake(SHAKE128, input, 56, vectors + 42 * i, 168);
    }
    for (long i = 0; i < 64 * P; i++)
      rows[g * P + i / 64] ^= (u64)__builtin_parity(vectors[i] & symbol[g]) << i % 64;
  }
}

// ---- The KEM

static void row_of_A(const u8 seed_A[32], u64 i, void *row) {
  derive(SHAKE256, seed_A, 32, 0, i, row, ROW_BYTES);
}

static u8 *generate(const u8 sk[64]) {
  u8 input[120], seeds[96], *seed_x = seeds, *seed_A = seeds + 64;
  memcpy(input, sk, 64);
  memcpy(input + 64, LABEL, 8);
  memcpy(input + 72, (u64[]){K, N, W, P, TAG_STEPS, Y_BYTES}, 48);
  shake(SHAKE256, input, 120, seeds, 96);

  u8 *pk = calloc(PK_BYTES, 1);
  memcpy(pk, LABEL, 8);
  memcpy(pk + 8, seed_A, 32);
  for (u64 j = 0; j < L; j++) {
    u32 integers[68], set[W];
    derive(SHAKE256, seed_x, 64, 10, j, integers, sizeof integers);
    for (int i = 0, found = 0; found < W; i++) {
      assert(i < 68);  // two hash blocks are enough, except with probability 2^-400
      int accept = integers[i] < 3130ULL * N;
      for (int k = 0; k < found; k++) accept &= set[k] != integers[i] % N;
      if (accept) set[found++] = integers[i] % N;
    }
    for (int k = 0; k < W; k++) {
      u8 row[ROW_BYTES];
      row_of_A(seed_A, set[k], row);
      for (int i = 0; i < ROW_BYTES; i++) pk[40 + ROW_BYTES * j + i] ^= row[i];
    }
  }
  return pk;
}

// The product M S, with one word for each row.
static u64 *parities(const u8 *pk, const u8 sigma_rnd[64]) {
  u64 S[64][K / 64], row[K / 64], *product = calloc(N + L, 8);
  for (int r = 0; r < 64; r++) derive(SHAKE256, sigma_rnd, 64, 3, r, S[r], ROW_BYTES);
  for (long i = 0; i < N + L; i++) {
    if (i < N)
      row_of_A(pk + 8, i, row);
    else
      memcpy(row, pk + 40 + ROW_BYTES * (i - N), ROW_BYTES);
    for (int r = 0; r < 64; r++) {
      u64 sum = 0;
      for (int k = 0; k < K / 64; k++) sum ^= row[k] & S[r][k];
      product[i] |= (u64)__builtin_parityll(sum) << r;
    }
  }
  return product;
}

// Writes the compressed string for Z to y, which is zero, and checks it by expanding it again.
static void compress(const u8 *Z, const u8 sigma_rnd[64], u8 *y) {
  Stream beta_stream = stream(SHAKE128, sigma_rnd, 32, 8);
  beta = read_bits(&beta_stream, 8 * BETA_BYTES);
  offsets = stream(SHAKE128, sigma_rnd, 32, 2);
  coins = stream(SHAKE256, sigma_rnd, 64, 5);
  int8_t *biases = memset(malloc(POSITIONS), 56, POSITIONS);
  u8 *noise = malloc(POSITIONS / 8), *Y = malloc(POSITIONS / 8);
  node = tree, part = y;
  visit(biases, Z, POSITIONS, noise);
  assert(part == y + Y_BYTES);
  printf("hash blocks: beta %ld, offsets %ld, coins %ld\n", (long)beta_stream.blocks_made,
         (long)offsets.blocks_made, (long)coins.blocks_made);

  offsets = stream(SHAKE128, sigma_rnd, 32, 2);
  node = tree, part = y;
  expand(POSITIONS, Y);
  long ones = 0;
  for (long i = 0; i < POSITIONS / 8; i++) {
    assert(Y[i] == (Z[i] ^ noise[i]));
    ones += __builtin_popcount(noise[i]);
  }
  printf("noise rate %.6f\n", (double)ones / POSITIONS);
  free(beta), free(biases), free(noise), free(Y);
}

static u8 *encapsulate(const u8 *pk, const u8 fresh[64], u8 key[32]) {
  u8 input[104] = {0}, xi[88], *salt = xi + 32;
  u32 drawn[13], symbol[6];
  shake(SHAKE256, pk, PK_BYTES, input, 32);  // h
  memcpy(input + 32, fresh, 64);
  shake(SHAKE256, input, 104, drawn, 52);
  make_message(drawn + 8, symbol);
  memcpy(xi, input, 32);
  memcpy(salt, drawn, 32);
  memcpy(xi + 64, symbol, 24);

  u8 tau[SHAKE256], slow[SHAKE256] = {0}, end[SHAKE256];
  chain_end(xi, 8, TAG_STEPS, tau);
  for (int chain = 0; chain < 8; chain++) {
    chain_end(xi, chain, SLOW_STEPS, end);
    for (int i = 0; i < SHAKE256; i++) slow[i] ^= end[i];
  }
  u8 *r0 = slow, *rnd = slow + 80, *r1 = slow + 112, sigma_rnd[64];
  memcpy(key, slow + 48, 32);
  memcpy(sigma_rnd, r0, 32);
  memcpy(sigma_rnd + 32, rnd, 32);

  u8 *ct = calloc(HEADER_BYTES + Y_BYTES, 1);
  memcpy(ct, salt, 32);
  memcpy(ct + 32, tau, 48);
  memcpy(ct + 80, r0, 48);
  memcpy(ct + 128, r1, 24);
  u64 *Z = parities(pk, sigma_rnd);
  add_codeword(r0, symbol, Z + N);
  compress((u8 *)Z, sigma_rnd, ct + HEADER_BYTES);
  free(Z);
  return ct;
}

static void print_digest(const char *name, const u8 *string, size_t length) {
  u8 digest[32];
  shake(SHAKE256, string, length, digest, 32);
  printf("%-2s ", name);
  for (int i = 0; i < 32; i++) printf("%02x", digest[i]);
  printf("\n");
}

int main(int argc, char **argv) {
  FILE *file = argc > 1 ? fopen(argv[1], "rb") : NULL;
  if (!file) return 1;
  const u32 *end = tree + fread(tree, 4, 8192, file);
  node = tree;
  if (fgetc(file) != EOF || sent_bits(end, POSITIONS) != 8L * Y_BYTES || node != end) return 1;
  u8 sk[64], fresh[64], key[32];
  shake(SHAKE256, (u64[]){1, 0, 0, 0, 8, 0}, 48, sk, 64);
  shake(SHAKE256, (u64[]){1, 0, 0, 0, 9, 0}, 48, fresh, 64);

  u8 *pk = generate(sk), *ct = encapsulate(pk, fresh, key);
  print_digest("pk", pk, PK_BYTES);
  print_digest("ct", ct, HEADER_BYTES + Y_BYTES);
  print_digest("K", key, 32);
}
