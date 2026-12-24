/* Usage: vrf test | bench | vectors. Built with -DTAINT, it instead looks for branches on secrets. */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "lottery.h"

static long checks;
#define CHECK(x) do { checks++; if (!(x)) { printf("FAILED line %d: %s\n", __LINE__, #x); exit(1); } } while (0)
#define EVERY_FLIP_FAILS(buf, n, call) FOR(bit, 8 * (n)) { (buf)[bit / 8] ^= 1 << bit % 8; CHECK(!(call)); (buf)[bit / 8] ^= 1 << bit % 8; }
/* A seeded stream (SplitMix64), so that runs can be compared. It is not for real keys. */
static void fresh(void *p, size_t n) {
    static u64 state = 1;
    for (size_t i = 0; i < n; i += 8) {
        u64 x = state += 0x9e3779b97f4a7c15u;
        x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9u, x = (x ^ x >> 27) * 0x94d049bb133111ebu, x ^= x >> 31;
        memcpy((u8 *)p + i, &x, MIN(8, n - i));
    }
}
static u32 any(u32 n) { u64 x; fresh(&x, 8); return x % n; }

static const ratio RATE = {1, 1000};
static const struct { const char *name; terms t; } LOTTERIES[] = {
    {"lottery, one beacon", {SLOTS, 1498, SLOTS, 0, {1, 1000}}},
    {"lottery, 64 beacons", {SLOTS, 1498, SLOTS / 64, 0, {1, 1000}}},
    {"lottery, a beacon in each slot, one chain", {8192, 24, 1, 0, {1, 1000}}},
    {"lottery, a beacon in each slot, eight chains", {4096, 16, 1, 3, {1, 1000}}}};
static table_key tk;
static chain_key ck;
static lottery_key lk;
static candidate won[4097];
static u8 seed[32], pk[48], account[32], beacons[32 * SLOTS], m[256], y[32], z[32], proof[TABLE_PROOF + 1];

static u32 play(const terms *t) {
    u32 n = 0;
    CHECK(lottery_keygen(&lk, pk, seed, t, account));
    while (lottery_next(won + n, &lk, beacons, SLOTS / t->epoch)) n++;
    return n;
}
static int accepts(const terms *t, u32 slot, ratio rate) { return lottery_verify(z, pk, t, account, beacons, slot, rate, proof, ticket_bytes(t)); }
/* The largest draw whose gap is at least g, and so a boundary between two gaps. */
static node boundary(const powers *p, u32 g) {
    node u = {0};
    FOR(b, 256) { u.w[b / 32] ^= 1u << (31 - b % 32); if (gap_exact(p, &u) < g) u.w[b / 32] ^= 1u << (31 - b % 32); }
    return u;
}

static void test(void) {
    fresh(seed, 32), table_keygen(&tk, pk, seed);
    FOR(i, 4000) {
        u32 s = i == 0 ? 0 : i == 1 ? SLOTS - 1 : any(SLOTS), n = i % 200;
        CHECK(table_prove(y, proof, &tk, s, m, n) && table_verify(z, pk, s, m, n, proof, TABLE_PROOF) && !memcmp(y, z, 32));
        CHECK(table_verify(z, pk, s, m, n + 1, proof, TABLE_PROOF) && memcmp(y, z, 32));
        if (i >= 4) continue;
        EVERY_FLIP_FAILS(proof, TABLE_PROOF, table_verify(z, pk, s, m, n, proof, TABLE_PROOF));
        EVERY_FLIP_FAILS(pk, TABLE_PK, table_verify(z, pk, s, m, n, proof, TABLE_PROOF));
        EVERY_FLIP_FAILS((u8 *)&s, 4, table_verify(z, pk, s, m, n, proof, TABLE_PROOF));
        FOR(l, TABLE_PROOF + 2) CHECK(table_verify(z, pk, s, m, n, proof, l) == (l == TABLE_PROOF));
    }
    puts("Merkle table: passed");
    FOR(l, 2) {
        fresh(seed, 32), chain_keygen(&ck, pk, seed);
        FOR(i, 4000) {
            u32 s = i == 0 ? 0 : i == 1 ? SLOTS - 1 : i > 2000 ? i : any(SLOTS), n = i % 200;
            CHECK(chain_prove(y, proof, &ck, l, s, m, n) && chain_verify(z, pk, l, s, m, n, proof, CHAIN_PROOF) && !memcmp(y, z, 32));
            CHECK(chain_verify(z, pk, l, s, m, n + 1, proof, CHAIN_PROOF) && memcmp(y, z, 32));
            if (i >= 4) continue;
            EVERY_FLIP_FAILS(proof, CHAIN_PROOF, chain_verify(z, pk, l, s, m, n, proof, CHAIN_PROOF));
            EVERY_FLIP_FAILS(pk, CHAIN_PK, chain_verify(z, pk, l, s, m, n, proof, CHAIN_PROOF));
            EVERY_FLIP_FAILS((u8 *)&s, 4, chain_verify(z, pk, l, s, m, n, proof, CHAIN_PROOF));
            FOR(k, CHAIN_PROOF + 2) CHECK(chain_verify(z, pk, l, s, m, n, proof, k) == (k == CHAIN_PROOF));
        }
    }
    puts("chain tree, both layouts: passed");
    FOR(v, 4) {
        terms t = LOTTERIES[v].t;
        fresh(seed, 32);
        u32 n = play(&t), half = 0;
        FOR(i, n) {
            u32 s = won[i].slot;
            CHECK(lottery_prove(y, proof, &lk, won + i, RATE) && accepts(&t, s, RATE) && !memcmp(y, z, 32));
            CHECK(!accepts(&t, s + 1, RATE) && !accepts(&t, s - 1, RATE));
            CHECK(!accepts(&t, won[(i + 1) % n].slot, RATE) && !accepts(&t, won[(i + n - 1) % n].slot, RATE));
            CHECK(!accepts(&t, s, (ratio){0, 1}) && !accepts(&t, s, (ratio){0, 0}) && !accepts(&t, s, (ratio){1, 999}));
            CHECK(accepts(&t, s, (ratio){1, 2000}) == (y[0] < 128));
            half += y[0] < 128;
            if (i && i != n / 2 && i != n - 1) continue;
            EVERY_FLIP_FAILS(proof, ticket_bytes(&t), accepts(&t, s, RATE));
            EVERY_FLIP_FAILS(pk, 32, accepts(&t, s, RATE));
            EVERY_FLIP_FAILS((u8 *)&s, 4, accepts(&t, s, RATE));
            FOR(k, 200) CHECK(lottery_verify(z, pk, &t, account, beacons, s, RATE, proof, k) == (k == ticket_bytes(&t)));
            u8 *other[2] = {account, beacons + 32 * (s / t.epoch)}; /* It may win again by chance, with another value. */
            FOR(k, 2) { *other[k] ^= 1; CHECK(!accepts(&t, s, RATE) || memcmp(y, z, 32)); *other[k] ^= 1; }
        }
        t.cap = (ratio){1, 20}; /* Now every window runs out of positions. */
        u32 all = play(&t);
        CHECK(all == SLOTS / t.window * t.m);
        CHECK(lottery_prove(y, proof, &lk, won + all - 1, t.cap) && accepts(&t, won[all - 1].slot, t.cap));
        printf("%s: passed, with %u candidates, of which %u win at half the cap\n", LOTTERIES[v].name, n, half);
    }
    powers p;
    make_powers(&p, &LOTTERIES[0].t);
    FOR(i, SLOTS) { node u; load(u.w, beacons + 32 * i, 8); CHECK(gap_public(&p, &u) == gap_exact(&p, &u)); }
    FOR(i, 3000) {
        node u = boundary(&p, i < 1000 ? i : any(i < 2500 ? 45000 : 200000));
        u64 top = ((u64)u.w[0] << 32 | u.w[1]) - 150;
        FOR(d, 300) { u.w[0] = (top + d) >> 32, u.w[1] = top + d; CHECK(gap_public(&p, &u) == gap_exact(&p, &u)); }
    }
    puts("the 64-bit shortcut equals the 256-bit gap on 2^20 random draws and around 3,000 boundaries");
    double a = 0, b = 0;
    FOR(i, 4000) { fresh(seed, 32); double n = play(&LOTTERIES[0].t); a += n / 4000, b += n * n / 4000; }
    printf("candidates over 4,000 keys: mean %.1f (ideal 1048.6 +- 0.5), variance %.0f (ideal 1048 +- 23)\n", a, b - a * a);
    CHECK(a > 1046 && a < 1051.2);
    printf("all %ld checks passed\n", checks);
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static int by_size(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
/* Each of n samples runs setup, untimed, and then times reps calls, which must succeed. */
#define TIME(name, n, reps, setup, call) do {                                                  \
        static double ms[n];                                                                   \
        FOR(i, n) {                                                                            \
            setup;                                                                             \
            double t0 = now();                                                                 \
            FOR(r, reps) { CHECK(call); __asm__ volatile("" :: "r"(y), "r"(z), "r"(proof), "r"(pk), "r"(won) : "memory"); } \
            ms[i] = (now() - t0) / (reps);                                                     \
        }                                                                                      \
        qsort(ms, n, sizeof *ms, by_size);                                                     \
        printf("  %-46s %9.3g  (%.3g to %.3g, n = %d)\n", name, ms[n / 2], ms[n / 10], ms[n - 1 - n / 10], n); \
    } while (0)

static int cold_ticket(const terms *t, u32 slot) {
    candidate d;
    lottery_keygen(&lk, pk, seed, t, account);
    lk.slot = slot - slot % t->window;
    while (lottery_next(&d, &lk, beacons, slot / t->epoch + 1)) if (d.slot == slot) return lottery_prove(y, proof, &lk, &d, RATE);
    return 0;
}
static void bench(void) {
    u32 s = 0, n = 0;
    puts("Median ms (10th to 90th percentile, samples), on 32-byte messages. A cold prover starts from its seed.");
    printf("Merkle table: proof %d B, public key %d B, state %zu B\n", TABLE_PROOF, TABLE_PK, sizeof tk);
    TIME("key generation", 21, 1, fresh(seed, 32), (table_keygen(&tk, pk, seed), 1));
    TIME("prove, cold", 21, 1, s = any(SLOTS), (table_keygen(&tk, pk, seed), table_prove(y, proof, &tk, s, m, 32)));
    TIME("evaluate", 2001, 64, s = any(SLOTS), table_prove(y, NULL, &tk, s ^ r, m, 32));
    TIME("prove, cached", 5001, 1, s = any(SLOTS), table_prove(y, proof, &tk, s, m, 32));
    TIME("verify", 2001, 16, table_prove(y, proof, &tk, s = any(SLOTS), m, 32), table_verify(z, pk, s, m, 32, proof, TABLE_PROOF));

    printf("chain tree: proof %d B, public key %d B, state %zu B\n", CHAIN_PROOF, CHAIN_PK, sizeof ck);
    layout l = CONSECUTIVE;
    TIME("key generation", 51, 1, fresh(seed, 32), (chain_keygen(&ck, pk, seed), 1));
    TIME("prove, cold", 51, 1, s = any(SLOTS), (chain_keygen(&ck, pk, seed), chain_prove(y, proof, &ck, l, s, m, 32)));
    TIME("evaluate", 2001, 64, s ^= any(1024), chain_prove(y, NULL, &ck, l, s ^ r, m, 32));
    TIME("prove, cached", 2001, 64, s ^= any(1024), chain_prove(y, proof, &ck, l, s ^ r, m, 32));
    TIME("prove, entering a new chain", 2001, 1, s = (s + 1024) % SLOTS, chain_prove(y, proof, &ck, l, s, m, 32));
    TIME("prove, interleaved, slowest slot", 2001, 1, s = any(1024), chain_prove(y, proof, &ck, INTERLEAVED, s, m, 32));
    TIME("verify, random slot", 2001, 1, chain_prove(y, proof, &ck, l, s = any(SLOTS), m, 32), chain_verify(z, pk, l, s, m, 32, proof, CHAIN_PROOF));
    TIME("verify, slowest slot", 2001, 1, chain_prove(y, proof, &ck, l, s = any(SLOTS) | 1023, m, 32), chain_verify(z, pk, l, s, m, 32, proof, CHAIN_PROOF));

    FOR(v, 4) {
        terms t = LOTTERIES[v].t;
        printf("%s: ticket %u B, public key 32 B, cached chain %u B\n", LOTTERIES[v].name, ticket_bytes(&t), 32 * chain_length(&t));
        TIME("key generation", 1001, 1, fresh(seed, 32), lottery_keygen(&lk, pk, seed, &t, account));
        n = play(&t);
        TIME("prove, cold, last win", 501, 1, , cold_ticket(&t, won[n - 1].slot));
        TIME("find and prove a win, cached (mean of a life)", 11, n, lk.slot = lk.spent = lk.have_mid = 0,
             lottery_next(won + r, &lk, beacons, SLOTS / t.epoch) && lottery_prove(y, proof, &lk, won + r, RATE));
        if (t.epoch == 1) {
            TIME("evaluate one slot (mean of a life)", 11, SLOTS, lk.slot = lk.spent = lk.have_mid = 0, (lottery_next(won + n, &lk, beacons, r + 1), 1));
            TIME("prove, cached, in the winning slot", 2001, 64, , (lk.slot = won[n - 1].slot, lk.spent = (won[n - 1].j - 1) % t.m, lk.have_mid = 0,
                 lottery_next(won + n, &lk, beacons, lk.slot + 1) && lottery_prove(y, proof, &lk, won + n, RATE)));
        }
        TIME("verify, random win", 2001, 1, lottery_prove(y, proof, &lk, won + (s = any(n)), RATE), accepts(&t, won[s].slot, RATE));
        TIME("verify, last win", 1001, 1, lottery_prove(y, proof, &lk, won + n - 1, RATE), accepts(&t, won[n - 1].slot, RATE));
        TIME("reject a random ticket for the last slot", 1001, 1, fresh(proof, 128), !accepts(&t, SLOTS - 1, RATE));
        /* The slowest ticket spends the last position at the end of the last window. A higher cap makes one, and changes no step. */
        t.cap = (ratio){t.m, t.window};
        do {
            fresh(seed, 32), lottery_keygen(&lk, pk, seed, &t, account), lk.slot = SLOTS - t.window;
            for (n = 0; lottery_next(won + n, &lk, beacons, SLOTS / t.epoch);) n++;
        } while (n < t.m || won[n - 1].slot < SLOTS - t.window / 100);
        TIME("verify, slowest possible", 2001, 1, lottery_prove(y, proof, &lk, won + n - 1, t.cap), accepts(&t, won[n - 1].slot, t.cap));
    }
}

/* Lines for crosscheck.py. */
static void hex(const u8 *p, u32 n) { printf(" x"); FOR(i, n) printf("%02x", p[i]); }
static void opening(u32 s, u32 n, u32 size) { printf("open %u", s), hex(m, n), hex(y, 32), hex(proof, size), puts(""); }
static void vectors(void) {
    fresh(seed, 32), table_keygen(&tk, pk, seed);
    printf("tree 1 0"), hex(seed, 32), hex(pk, 48), puts("");
    FOR(n, 256) { u32 s = any(SLOTS); table_prove(y, proof, &tk, s, m, n), opening(s, n, TABLE_PROOF); }
    FOR(l, 2) {
        fresh(seed, 32), chain_keygen(&ck, pk, seed);
        printf("tree 1024 %u", l), hex(seed, 32), hex(pk, 32), puts("");
        FOR(n, 256) { u32 s = any(SLOTS); chain_prove(y, proof, &ck, l, s, m, n), opening(s, n, CHAIN_PROOF); }
    }
    FOR(e, SLOTS) { node b = hash_message(&e, 1, account, 32); store(beacons + 32 * e, b.w, 8); }
    FOR(v, 4) {
        const terms *t = &LOTTERIES[v].t;
        fresh(seed, 32);
        u32 n = play(t);
        printf("lottery %u %u %u %u %u", t->window, t->m, t->epoch, 1 << t->h, n), hex(seed, 32), hex(pk, 32), hex(account, 32), puts("");
        FOR(i, n) lottery_prove(y, proof, &lk, won + i, RATE), printf("win %u", won[i].slot), hex(y, 32), hex(proof, ticket_bytes(t)), puts("");
    }
    powers p;
    make_powers(&p, &LOTTERIES[0].t);
    FOR(i, 1000) {
        node u = boundary(&p, any(i % 2 ? 5000 : 200000));
        FOR(side, 2) {
            store(y, u.w, 8), printf("gap %u", gap_public(&p, &u)), hex(y, 32), puts("");
            for (int k = 7; k >= 0 && !++u.w[k];) k--;
        }
    }
}

#ifdef TAINT
#include "../../../code/taint/marks.h"
/* The seed is marked as secret. An argument names a control: a branch on the top bit of an output or a draw, or on a gap or a win
 * that a secret in the lowest byte of the draw reaches only through carries. */
int main(int argc, char **argv) {
    const char *control = argc > 1 ? argv[1] : "";
    SECRET(seed, 32);
    table_keygen(&tk, pk, seed), table_prove(y, proof, &tk, 777777, m, 32);
    chain_keygen(&ck, pk, seed);
    FOR(l, 2) chain_prove(y, proof, &ck, l, 777777, m, 32);
    if (!strcmp(control, "output")) leak(y[0] >> 7);
    FOR(v, 4) {
        lottery_keygen(&lk, pk, seed, &LOTTERIES[v].t, account);
        node u = draw(midstate(lk.tree + 1, 0, 1, lk.chain, account), 0, 0, beacons);
        if (!strcmp(control, "draw")) leak(u.w[0] >> 31);
        if (*control) PUBLIC(&u, 32), SECRET(u.w + 7, 1);
        volatile u32 gap = gap_exact(&lk.p, &u), win = wins(&lk.t, &u, (ratio){1, 2000});
        if (!strcmp(control, "gap")) leak(gap >> lk.p.top);
        if (!strcmp(control, "win")) leak(win);
    }
    puts("no branch or address reported as depending on the seed in key generation, tree proofs, draws, gaps or the test for a win");
}
#else
int main(int argc, char **argv) {
    fresh(m, sizeof m), fresh(account, 32), fresh(beacons, sizeof beacons);
    if (argc == 2 && !strcmp(argv[1], "test")) test();
    else if (argc == 2 && !strcmp(argv[1], "bench")) bench();
    else if (argc == 2 && !strcmp(argv[1], "vectors")) vectors();
    else return puts("usage: vrf test | bench | vectors"), 2;
}
#endif
