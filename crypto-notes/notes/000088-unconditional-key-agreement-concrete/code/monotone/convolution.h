/* Exact self-convolution of an array of non-negative integers, by number-theoretic
 * transforms modulo three primes.
 *
 * The array consists of planes, indexed by -reach <= d <= reach, of SIDE x SIDE entries.
 * Call put_plane for every d, then square_planes, then get_plane for any |d| <= reach.
 * The convolution is over d and the first index of a plane, and over the second index
 * if 'both' is set. The input must vanish where a convolved index of a plane is at least
 * SIDE/2. As 3 reach < LENGTH, no term then wraps around into the planes that are read.
 * The entries of the result must be less than the product of the primes.
 */
#include <assert.h>
#include <stdint.h>
#include <string.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;

enum { SIDE = 128, AREA = SIDE * SIDE, LENGTH = 512, MAX_REACH = 170, BLOCK = 64 };

/* In increasing order, less than 2^30, and congruent to 1 modulo LENGTH. */
static const u32 prime[3] = {1073731073, 1073732609, 1073738753};

typedef struct { u32 value, quotient; } factor; /* quotient = floor(2^32 value / p) */

static factor root[3][LENGTH + 1]; /* the powers of a root of unity of order LENGTH */
static _Alignas(64) u32 planes[3][2 * MAX_REACH + 1][AREA + 16];
static _Alignas(64) u32 scratch[LENGTH * BLOCK];

static u32 power(u64 x, u64 n, u32 p) {
    u64 result = 1;
    for (x %= p; n; n /= 2, x = x * x % p)
        if (n & 1) result = result * x % p;
    return result;
}
static u32 inverse(u64 x, u32 p) { return power(x, p - 2, p); }
static factor prepare(u64 x, u32 p) { return (factor){x % p, (x % p << 32) / p}; }

/* x mod p for x < 2p, and x w mod p for any x (Shoup's method). */
static inline u32 reduce(u32 x, u32 p) { return x - p < x ? x - p : x; }
static inline u32 times(u32 x, factor w, u32 p) {
    return reduce(x * w.value - (u32)((u64)x * w.quotient >> 32) * p, p);
}

static void prepare_roots(void) {
    for (int k = 0; k < 3; k++) {
        u32 p = prime[k], g = 2;
        for (u32 d = 2; d * d <= p; d++) assert(p % d);
        assert(p % LENGTH == 1);
        while (power(g, (p - 1) / 2, p) == 1) g++;
        for (int i = 0; i <= LENGTH; i++) root[k][i] = prepare(power(g, (p - 1) / LENGTH * i, p), p);
    }
}

/* The transform of length n along the first index of a[n][stride], on BLOCK columns.
 * The output is in bit-reversed order. 'backward' is n times the inverse map. */
static void forward(u32 *a, int n, int stride, int k) {
    u32 p = prime[k];
    for (int j = 0; j < n / 2; j++) {
        u32 *restrict u = a + j * stride, *restrict v = a + (j + n / 2) * stride;
        factor w = root[k][j * (LENGTH / n)];
#pragma GCC ivdep
        for (int i = 0; i < BLOCK; i++) {
            u32 x = u[i], y = v[i];
            u[i] = reduce(x + y, p);
            v[i] = j ? times(x + p - y, w, p) : reduce(x + p - y, p);
        }
    }
    if (n > 2) forward(a, n / 2, stride, k), forward(a + n / 2 * stride, n / 2, stride, k);
}

static void backward(u32 *a, int n, int stride, int k) {
    u32 p = prime[k];
    if (n > 2) backward(a, n / 2, stride, k), backward(a + n / 2 * stride, n / 2, stride, k);
    for (int j = 0; j < n / 2; j++) {
        u32 *restrict u = a + j * stride, *restrict v = a + (j + n / 2) * stride;
        factor w = root[k][LENGTH - j * (LENGTH / n)];
#pragma GCC ivdep
        for (int i = 0; i < BLOCK; i++) {
            u32 x = u[i], y = j ? times(v[i], w, p) : v[i];
            u[i] = reduce(x + y, p);
            v[i] = reduce(x + p - y, p);
        }
    }
}

static void transpose(u32 *a) {
    memcpy(scratch, a, AREA * sizeof *a);
    for (int c = 0; c < SIDE; c += 16)
        for (int i = 0; i < SIDE; i++)
            for (int j = c; j < c + 16; j++) a[i * SIDE + j] = scratch[j * SIDE + i];
}

/* 'in' is the first half of plane d; the second half is zero. */
static void put_plane(int d, const u64 *in, int both) {
    for (int k = 0; k < 3; k++) {
        u32 p = prime[k], *a = planes[k][d + MAX_REACH];
        factor low = prepare(1, p), high = prepare(1ULL << 32, p);
        for (int i = 0; i < AREA / 2; i++) {
            a[i] = reduce(times(in[i], low, p) + times(in[i] >> 32, high, p), p);
            a[i + AREA / 2] = 0;
        }
        if (both) forward(a, SIDE, SIDE, k), transpose(a); /* only BLOCK columns are non-zero */
        for (int c = 0; c < SIDE; c += BLOCK) forward(a + c, SIDE, SIDE, k);
    }
}

static void square_planes(int reach) {
    assert(3 * reach < LENGTH);
    for (int k = 0; k < 3; k++) {
        u32 p = prime[k], r = p;
        while (r * p != 1) r *= 2 - r * p; /* the inverse of p modulo 2^32 */
        for (int c = 0; c < AREA; c += BLOCK) {
            memset(scratch, 0, sizeof scratch);
            for (int d = -reach; d <= reach; d++)
                memcpy(scratch + (d + LENGTH) % LENGTH * BLOCK, planes[k][d + MAX_REACH] + c, 4 * BLOCK);
            forward(scratch, LENGTH, BLOCK, k);
            for (int i = 0; i < LENGTH * BLOCK; i++) { /* x^2 / 2^32 mod p (Montgomery's method) */
                u32 x = scratch[i], m = x * x * r;
                scratch[i] = reduce((u32)((u64)x * x >> 32) + p - (u32)((u64)m * p >> 32), p);
            }
            backward(scratch, LENGTH, BLOCK, k);
            for (int d = -reach; d <= reach; d++)
                memcpy(planes[k][d + MAX_REACH] + c, scratch + (d + LENGTH) % LENGTH * BLOCK, 4 * BLOCK);
        }
    }
}

/* Plane d of the result, divided by prime[0] and rounded down. Call at most once for each d. */
static void get_plane(int d, u64 *out, int both) {
    u32 *a[3], p0 = prime[0], p1 = prime[1], p2 = prime[2];
    factor scale[3];
    for (int k = 0; k < 3; k++) {
        a[k] = planes[k][d + MAX_REACH];
        for (int pass = 0; pass <= both; pass++) {
            if (pass) transpose(a[k]);
            for (int c = 0; c < SIDE; c += BLOCK) backward(a[k] + c, SIDE, SIDE, k);
        }
        scale[k] = prepare((1ULL << 32) / LENGTH / (both ? AREA : SIDE), prime[k]);
    }
    factor f01 = prepare(inverse(p0, p1), p1);
    factor f02 = prepare(inverse(p0, p2), p2), f12 = prepare(inverse(p1, p2), p2);
    for (int i = 0; i < AREA; i++) { /* the entry is x0 + p0 (x1 + p1 x2) */
        u32 x0 = times(a[0][i], scale[0], p0);
        u32 x1 = times(times(a[1][i], scale[1], p1) + p1 - x0, f01, p1);
        u32 x2 = times(times(times(a[2][i], scale[2], p2) + p2 - x0, f02, p2) + p2 - x1, f12, p2);
        out[i] = x1 + (u64)p1 * x2;
    }
}
