// Usage: ./run.sh rfc7693.txt > ../appendix.vec (the code of RFC 7693, Appendices C to E, and a C99 compiler)
// Prints vectors for the parts of the RFC's code, on states from xorshift64 and on counters that carry or wrap.
// With an argument, it prints the strings of these lengths from the Fibonacci generator of the self-test.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef bb
#include "blake2b.c"
#define NAME "BLAKE2b"
#define W 8
#define G B2B_G
#define F(f) blake2b_##f
typedef uint64_t word;
#else
#include "blake2s.c"
#define NAME "BLAKE2s"
#define W 4
#define G B2S_G
#define F(f) blake2s_##f
typedef uint32_t word;
#endif
#define BB (16 * W)
#define main selftest
#include "test_main.c"
#undef main

static uint64_t s = 7693;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; return s ^= s << 17; }
static void fill(void *p, int n) { for (int i = 0; i < n; i++) ((uint8_t *) p)[i] = rnd() >> 32; }
static void bytes(const uint8_t *p, int n) { printf(" x"); for (int i = 0; i < n; i++) printf("%02x", p[i]); }
static void words(const word *v, int n) { printf(" x"); for (int i = 0; i < n; i++) printf("%0*llx", 2 * W, (unsigned long long) v[i]); }
static void number(unsigned __int128 t) { if (t > 9) number(t / 10); else printf(" "); printf("%d", (int) (t % 10)); }
static unsigned __int128 join(const word *t) { return (unsigned __int128) t[1] << (8 * W) | t[0]; }

int main(int argc, char **argv) {
    F(ctx) c; word v[16], xy[2]; uint8_t key[BB] = {0}, out[1024];
    for (int i = 1; i < argc; i++) { int n = atoi(argv[i]); selftest_seq(out, n, n); bytes(out, n); }
    if (argc > 1) return printf("\n") < 0;
    for (int n = 0; n < 12; n++) {
        int a = rnd() % 16, b = (a + 1 + n % 3) % 16, cc = (a + 5) % 16, d = (a + 9 + n % 5) % 16;
        fill(v, sizeof v); fill(xy, sizeof xy);
        printf(NAME "-G"); words(v, 16); printf(" %d %d %d %d", a, b, cc, d); words(xy, 2);
        G(a, b, cc, d, xy[0], xy[1]);
        printf(" =>"); words(v, 16); printf("\n");

        fill(&c, sizeof c); memcpy(v, c.b, BB);
        printf(NAME "-F"); words(c.h, 8); words(v, 16); number(join(c.t)); printf(" b%d", n % 2);
        F(compress)(&c, n % 2);
        printf(" =>"); words(c.h, 8); printf("\n");

        // One block and a length ll near a multiple of 2^w.
        int kk = n % 2 ? 1 + rnd() % (8 * W) : 0, nn = 1 + rnd() % (8 * W);
        F(init)(&c, nn, key, kk); fill(c.b, BB); c.c = BB;
        c.t[0] = -(word) (n < 4 ? BB : 1 + rnd() % (2 * BB)); c.t[1] = n % 4 == 1 ? -1 : rnd() >> 1;
        printf(NAME "-padded"); bytes(c.b, BB); number(join(c.t) + (kk ? 0 : BB)); printf(" %d %d", kk, nn);
        F(final)(&c, out);
        printf(" =>"); bytes(out, nn); printf("\n");
    }
}
