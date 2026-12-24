/* Tests of vrf.c. usage: driver vectors [N] | time N | flips | leak N | odds | check FILE | path SEED | ring | delay N */
#define _GNU_SOURCE
#include "vrf.c"
#include <signal.h>
#include <stdio.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec*1e3 + t.tv_nsec/1e6; }
static int order(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
static void hex(const u8 *p, int n) { FOR(i, n) printf("%02x", p[i]); printf(" "); }
static Secret sk; static Key key; static u8 pk[PK], proof[BODY + NMAX + 1], seed[32], rnd[32], y[32], y2[32];
static volatile u64 trace, steps;
static void trap(int sig, siginfo_t *info, void *at) { trace = (trace ^ trace >> 29)*0x9e3779b97f4a7c15 + ((ucontext_t *)at)->uc_mcontext.gregs[REG_RIP]; steps++; }
#define TOGGLE __asm__ volatile("sub $128, %%rsp; pushf; xorq $256, (%%rsp); popf; add $128, %%rsp" ::: "memory", "cc")
static u64 rng = 1;
static u64 next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }   // Marsaglia's xorshift64
static u64 pick(u64 top) { u64 r = next(), edge[] = {0, 1, top - 1, top/2, PRIME - 1, PRIME}; r = r%3 ? next() : edge[r/3%6]; return r%top; }   /* below top, often at an edge */
static u64 residue(u64 x) { return ((i64)x%PRIME + PRIME)%PRIME; }
static int ring(void) {                                       /* the stated ranges of the arithmetic, and products against the schoolbook */
    const u64 TOP = IFMA ? 1UL << 52 : 1UL << 62, q = PRIME; long bad = 0; static Poly in[37], was[37], o[4]; static i64 m[8*37*256];
    FOR(i, 200000) {
        V x, z; FOR(l, 8) x[l] = pick(TOP), z[l] = pick(2*q);
        V w = times(0, 1, ROOTS[i&1][i/2%256]), y = times(0, x, ROOTS[i&1][i/2%256]), f = fold(x), r = least(z);
        FOR(l, 8) bad += (i64)y[l] <= -PRIME || (i64)y[l] >= SPAN*PRIME || residue(y[l]) != (u128)x[l]*residue(w[l])%q || f[l]%q != x[l]%q || f[l] >= (1UL << 48) + (TOP >> 18) || r[l] != z[l]%q;
    }
    FOR(trial, 24) {
        int cols = trial & 1 ? 36 : 9, kind = trial/2%4; u64 top = q + (1UL << 33), fixed = pick(1UL << 48);
        FOR(j, 8*(cols + 1)*256) m[j] = kind < 2 ? pick(1UL << 48) : kind < 3 ? fixed : j%256 ? 0 : q - 1;
        FOR(c, cols + 1) { FOR(n, 256) FOR(l, 8) in[c][n][l] = l < 4 ? pick(top) : l < 5 ? top - 1 : l < 6 ? 0 : l < 7 ? (n ? 0 : q - 1) : (n & 1)*(top - 1); memcpy(was[c], in[c], sizeof(Poly)); ntt(in[c]); FOR(n, 256) FOR(l, 8) bad += in[c][n][l] >= (1UL << 48) + (1UL << 40); }
        Word *t = transform(m, 8, 1), *a = transform(m + 2048, 8, cols); rows4(o, t, a, 4, cols, in); free(t); free(a);
        FOR(r, 4) FOR(n, 256) FOR(l, 8) {
            u128 plus = 0, minus = 0; FOR(c, cols + 1) { const i64 *p = c ? m + 2048 + ((4 + r)*cols + c - 1)*256 : m + (4 + r)*256; FOR(k, 256) *(k <= n ? &plus : &minus) += (u128)p[k]*was[c][(n - k) & 255][l]; }
            bad += o[r][n][l] >= 2*q || o[r][n][l]%q != (plus%q + q - minus%q)%q;
        }
    }
    FOR(mask, 256) FOR(flip, 2) {                             /* the inverse transform at its extremes: 0 or 2q - 1, by the parity of n & mask or by whether it is zero */
        FOR(n, 256) FOR(l, 8) was[0][n][l] = in[0][n][l] = ((l & 1 ? __builtin_parity(n & mask) : !(n & mask)) ^ flip)*(2*q - 1 - l/2);
        intt(in[0]); FOR(n, 256) FOR(l, 8) bad += in[0][n][l] >= 2*q, in[0][n][l] %= q;
        ntt(in[0]); FOR(n, 256) FOR(l, 8) bad += in[0][n][l]%q != (u128)256*was[0][n][l]%q;
    }
    FOR(mask, 256) FOR(i, 2) {                                /* the greatest sums of products, or none, in the same patterns */
        static Word most[4*36*256]; int cols = i ? 36 : 9; if (!mask) FOR(j, 4*36*256) most[j] = word(q - 1);
        FOR(n, 256) FOR(l, 8) was[0][n][l] = ((l & 1 ? __builtin_parity(n & mask) : !(n & mask)) ^ l/2%2)*((1UL << 48) + (1UL << 40) - 1 - next()%4096);
        FOR(c, cols + 1) memcpy(in[c], was[0], sizeof(Poly));
        rows4(o, most, most, 0, cols, in); FOR(n, 256) FOR(l, 8) bad += o[3][n][l] >= 2*q, o[3][n][l] %= q;
        ntt(o[3]); FOR(n, 256) FOR(l, 8) bad += (((u128)o[3][n][l] << (IFMA ? 52 : 54)) + (u128)256*(cols + 1)*was[0][n][l])%q != 0;
    }
    FOR(i, 512) {                                             /* centring: an entry near q/2 times 1 */
        static int one[256] = {1}, none[3][256]; static i64 got[24][256]; FOR(j, 24*256) m[j] = (i & 1 ? q/2 : pick(q)) + (j & 1); Word *t = transform(m, 24, 1);
        single(got, t, A[0], 0, one, none); free(t); FOR(j, 24*256) bad += got[j/256][j%256] != (m[j] > q/2 ? m[j] - PRIME : m[j]);
    }
    big w[8][4], most = ((big)1 << 203) - 1; FOR(l, 36) { FOR(n, 259) FOR(d, 7) B[l][n][d] = ONES(29); FOR(n, 256) in[l][n] = ONES(23); }
    dot(w, in); bad += w[7][3] != (most*ONES(23)*9216 & WIDE);
    printf("%ld faults in the products, folds, reductions, transforms, rows and sums tried\n", bad); return bad > 0;
}
/* Times pairs of calls, one on special and one on random secrets, in random order. The signs of the differences are counted, and z is their excess in standard errors.
   They are counted again among the largest tenth of the differences. Two controls follow each test: on special secrets, the timed interval ends
   in a delay of a hundredth of the call, or in one case of 16 in a delay of half the call.
   If a control is missed, the machine is too noisy for the test, and the exit code is 77. */
static int delay(int n) {
    FLAGS_SET; static State s; static Secret k; static u64 coins[512]; static i64 phase[36][256]; static double t[200000], all[200000]; double usual; int fail = 0, z[9][256]; big w[4] = {0};
    const char *name[] = {"Gaussians, coins all zero", "ring products, responses all zero", "value, key all zero", "walk, key and bits all zero", "expansion and guard, state all zero"}; int calls[] = {n/2, n/2, n/2, n/2, n/4};
    input(&key, y, 0);
    FOR(op, 5) FOR(planted, 3) {
        int pairs = calls[op]/2, class = 0; u64 extra = planted ? usual/(planted < 2 ? 100 : 2) : 0; volatile int sink;
        FOR(i, calls[op]) {
            class = i & 1 ? !class : next() >> 40 & 1; u64 mask = -(u64)class, chain = extra & ~mask & -(u64)(planted < 2 || next() >> 60 == 0);
            if (op == 0 || op == 3) FOR(j, 512) coins[j] = next() & (op == 0 || j >= 256 ? mask : -1);
            if (op == 1 || op > 2) FOR(r, STATE) FOR(j, 256) s[r][j] = ((int)(next() >> 40)%(r ? 40 : j < 128 ? 4 : 1) - (r ? 20 : j < 128 ? 2 : 0)) & (op == 3 ? -1 : mask);
            if (op == 2) FOR(l, 36) FOR(j, 256) k.k[l][j] = ((int)(next() >> 40)%3 - 1) & mask;
            if (op == 3) { FOR(r, STATE) FOR(j, 512) k.move[r][j] = sk.move[r][j] & mask; k.N = sk.N & mask; }
            unsigned aux; u64 t0 = __builtin_ia32_rdtscp(&aux);
            if (op == 0) gauss(s[1], 256, coins, GZ, sizeof GZ/16);
            if (op == 1) single(phase, key.t[1], A[1], 1, s[0], s + 1);
            if (op == 2) value(w, &k);
            if (op == 3) sink = walk(s, &k, (u8 *)(coins + 256), coins);
            if (op == 4) stretch(z, &key, s, MASKS), sink = tests(&key, s[0], z, w, 33, 1);
            for (u64 end = __builtin_ia32_rdtsc() + chain; __builtin_ia32_rdtsc() < end;);
            all[i] = t[(i & ~1) + class] = __builtin_ia32_rdtscp(&aux) - t0;
        }
        qsort(all, 2*pairs, 8, order); if (!planted) usual = all[pairs]; double more = 0, less = 0; FOR(i, pairs) all[i] = t[2*i] - t[2*i+1], more += all[i] > 0, less += all[i] < 0;
        qsort(all, pairs, 8, order); double score = (more - less)/__builtin_sqrt(more + less); int top = pairs/10, high = 0;
        for (int lo = 0, hi = pairs - 1; lo + high < top;) if (all[hi] > -all[lo]) hi--, high++; else lo++;
        double tail = (2*high - top)/__builtin_sqrt(top); int seen = __builtin_fabs(score) > 4.5 || __builtin_fabs(tail) > 4.5; fail |= (seen != !!planted) << !!planted;
        printf("%s%s: %s (%d pairs, %.0f ticks a call, median difference %.0f, z = %.1f, in the tail %.1f)\n", planted ? planted < 2 ? "control, small delay: " : "control, rare delay: " : "", name[op], seen ? "differs" : "no difference", pairs, usual, all[pairs/2], score, tail);
    }
    return fail & 1 ? 1 : fail ? 77 : 0;
}
int main(int argc, char **argv) {
#if __has_feature(memory_sanitizer)
    __msan_scoped_disable_interceptor_checks();               /* OpenSSL and GMP are not instrumented */
#endif
    double t0 = now(); setup(); double once = now() - t0; int n = argc > 2 ? atoi(argv[2]) : 0; FOR(i, 32) seed[i] = i; keygen(&sk, pk, seed); parse(&key, pk);
    if (*argv[1] == 'r') return ring();
    if (*argv[1] == 'd') return delay(n);
    if (*argv[1] == 'v') FOR(i, n ? n : 12) { u8 x[12]; memset(x, i, i); memset(rnd, i, 32); int size = prove(proof, &sk, &key, x, i, rnd); u8 e[32]; evaluate(e, &sk, &key, x, i); if (!verify(y, &key, x, i, proof, size) || memcmp(e, y, 32)) return 1; hex(y, 32); hex(proof, size); puts(""); }
    if (*argv[1] == 'c') { FILE *f = fopen(argv[2], "rb"); int size = fread(proof, 1, sizeof proof, f); if (verify(y, &key, y2, 0, proof, size)) hex(y, 32); }
    if (*argv[1] == 't') {
        static double t[5][20000]; const char *name[] = {"keygen", "parse", "evaluate", "prove", "verify"}; long good = 0, bytes = 0, longest = 0;
        FOR(i, n) {
            int size, ok; u8 *x = (u8 *)&i; memcpy(seed, x, 4); forget(&key);
#define TIME(k, call) t0 = now(); call; t[k][i] = now() - t0
            TIME(0, keygen(&sk, pk, seed)); TIME(1, parse(&key, pk)); TIME(2, evaluate(y2, &sk, &key, x, 4)); TIME(3, size = prove(proof, &sk, &key, x, 4, rnd)); TIME(4, ok = verify(y, &key, x, 4, proof, size));
            good += ok && !memcmp(y, y2, 32); bytes += size; if (size > longest) longest = size;
        }
        printf("%ld of %d verified, each under its own key; mean %.2f B, longest %ld; %ld attempts, refused by walk %ld, bound %ld, guard %ld, coder %ld\nsetup ms: %.1f\n", good, n, bytes/(double)n, longest, attempts, refused[0], refused[1], refused[2], refused[3], once);
        FOR(k, 5) { double sum = 0; FOR(i, n) sum += t[k][i]; qsort(t[k], n, 8, order); printf("%s ms: mean %.2f, median %.2f, least %.2f, 99th centile %.2f\n", name[k], sum/n, t[k][n/2], t[k][0], t[k][n*99/100]); }
        return good < n;
    }
    if (*argv[1] == 'f') { int size = prove(proof, &sk, &key, y2, 0, rnd), good = 0; FOR(i, 8*size) { proof[i/8] ^= 1 << i%8; good += verify(y, &key, y2, 0, proof, size); proof[i/8] ^= 1 << i%8; } printf("%d of %d single-bit changes accepted\n", good, 8*size); return good > 0; }
    if (*argv[1] == 'o') for (i64 i = -403; i <= 403; i++) { u128 o[3]; i64 a = labs(i), I = a <= 400 ? sk.N*i/25 : i/a*((1L << (a - 371)) - sk.N); odds(o, I, sk.N); printf("%ld %ld ", I, sk.N); FOR(k, 3) hex((u8 *)(o + k), 16); puts(""); }
    if (*argv[1] == 'p') {                                    /* single-steps the machine code of 256 Gaussians, one walk, 24 rows of ring products and the value; run without ASLR */
        static State s; static u64 coins[2*(DRAWS + 129)]; static i64 phase[24][256]; big w[4]; volatile int verdict; seed[0] = n; keygen(&sk, pk, seed); forget(&key); parse(&key, pk);
        H(coins, sizeof coins, &key, y, 0, 3, 0, 0); draw(s, coins); input(&key, y, 0); sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = trap, .sa_flags = SA_SIGINFO}, 0);
        TOGGLE; gauss(s[1], 256, coins + 256, GZ, sizeof GZ/16); verdict = walk(s, &sk, (u8 *)(coins + 2*DRAWS + 256), coins + 2*DRAWS); single(phase, key.t[0], A[0], 0, s[0], s + 1); value(w, &sk); TOGGLE;
        printf("seed %d, verdict %d: %lu instructions, path %016lx\n", n, verdict, steps, trace);
    }
    if (*argv[1] == 'l') {                                    /* along each move with odd c_j, the end state must be a standard Gaussian */
        static State s; static u64 coins[2*(DRAWS + 129)]; double sum[2][3] = {0}, alpha = __builtin_sqrt((double)SS/sk.N);
        FOR(i, n) {
            H(coins, sizeof coins, &key, (u8 *)&i, 4, 3, 0, 0); draw(s, coins); int kept = walk(s, &sk, (u8 *)(coins + 2*DRAWS + 256), coins + 2*DRAWS);
            FOR(j, 128) if (s[0][j] & 1) {
                double I = 0; FOR(l, STATE) { int a = 0; FOR(m, 256) a += s[l][m]*sk.move[l][256-j+m]; I += (double)weight(l)*a; }
                double th = I/sk.N, *o = sum[kept]; o[0]++; o[1] += (th*th/alpha/alpha - 1)/1.41421356; o[2] += (__builtin_cos(3.14159265359*th) - __builtin_exp(-4.9348022*alpha*alpha))*1.41421356;
            }
        }
        printf("%d walks, alpha %.4f, %.0f kept steps. Standard errors from target (square, cosine): kept %.1f %.1f; refused walks, as a control, %.1f %.1f\n", n, alpha, sum[1][0],
            sum[1][1]/__builtin_sqrt(sum[1][0]), sum[1][2]/__builtin_sqrt(sum[1][0]), sum[0][1]/__builtin_sqrt(sum[0][0]), sum[0][2]/__builtin_sqrt(sum[0][0]));
        return __builtin_fabs(sum[1][1]) > 4*__builtin_sqrt(sum[1][0]) || __builtin_fabs(sum[1][2]) > 4*__builtin_sqrt(sum[1][0]);
    }
}
