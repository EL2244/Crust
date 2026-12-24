// ringvrf time REPS | test STRIDE | taint.   'test' alters every STRIDE-th bit of a proof and of the witness.
#include "ringvrf.c"
static u8 keys[RING][40], sk[RING][20], x[32], m[32], proof[PROOF + 1], out[32], want[32];
static Ring ring, other; static Statement s = {&ring, x, 32, m, 32};
static int ok(const Statement *t) { return vrf_verify(out, t, proof, PROOF); }
static int cheats;
#define REFUSED(c) { CHECK(!(c)); cheats++; }

static void test(int stride) {
  int honest = 0, flips = 0, wires = 0; Witness w; u8 pk[40], outsider[20]; static u8 copy[RING][40];
  for (int i = RING - 1; i >= 0; i -= stride, honest++) {
    fill(x, 32); CHECK(vrf_prove(proof, sk[i], &s) && ok(&s)); vrf_eval(want, sk[i], x, 32); CHECK(!memcmp(out, want, 32));
  }
  for (int j = 0; j < 8 * PROOF; j += stride, flips++) { add(proof, j, 1, 1); CHECK(!ok(&s)); add(proof, j, 1, 1); }
  CHECK(ok(&s));
  REFUSED(vrf_verify(out, &s, proof, PROOF - 1)) REFUSED(vrf_verify(out, &s, proof, PROOF + 1))
  x[0] ^= 1; REFUSED(ok(&s)) x[0] ^= 1; m[0] ^= 1; REFUSED(ok(&s)) m[0] ^= 1;
  Statement t = s; t.ring = &other; memcpy(copy, keys, sizeof keys); copy[500][39] ^= 1; ring_load(&other, *copy); REFUSED(ok(&t))
  CHECK(vrf_prove(proof, sk[7], &t) && ok(&t)); vrf_eval(want, sk[7], x, 32); CHECK(!memcmp(out, want, 32));      // the output ignores the ring
  FOR(i, 100000) { K c; int open[TAU * 24]; fill(&c, 16); CHECK(opening_size(&c) == copath(open, &c)); }
  memset(proof + oChal, 0, 16); REFUSED(ok(&s))

  // The honest algorithm on false witnesses.
  make_witness(&w, sk[500], &s); prove(proof, &t, &w); REFUSED(ok(&t))                    // the listed key differs in one bit
  vrf_keygen(pk, outsider); CHECK(!make_witness(&w, outsider, &s)); prove(proof, &s, &w); REFUSED(ok(&s))
  make_witness(&w, sk[777], &s); w.value[39] ^= 1; prove(proof, &s, &w); REFUSED(ok(&s)) w.value[39] ^= 1;
  for (int j = 0; j < WIRES; j += stride, wires++) { add(w.wires, j, 1, 1); prove(proof, &s, &w); CHECK(!ok(&s)); add(w.wires, j, 1, 1); }
  FOR(j, SELBITS) { w.selector ^= 1 << j; prove(proof, &s, &w); CHECK(!ok(&s)); w.selector ^= 1 << j; wires++; }
  prove(proof, &s, &w); CHECK(ok(&s));
  FOR(j, 40) copy[0][j] = pk[j] ^ copy[1][j] ^ copy[2][j];                                // a selector that sums three keys
  ring_load(&other, *copy); make_witness(&w, outsider, &t); w.selector |= 3; prove(proof, &t, &w); REFUSED(ok(&t))
  printf("accepted %d honest proofs; rejected %d altered proofs, %d altered witnesses and %d other cheats\n", honest, flips, wires, cheats);
}

static void timing(int reps) {
  static const char *name[] = {"keygen", "eval", "prove", "verify", "prove_cold", "verify_cold"}; static double t[6][4096]; double trials = 0;
#define TIME(k, n, ...) { double t0 = now(); FOR(r, n) { __VA_ARGS__; } t[k][i] = (now() - t0) / n / 1e6; }
  FOR(i, reps) {
    u8 a[40], b[20], *k = sk[rnd() % RING]; fill(x, 32); fill(m, 32);
    TIME(0, 64, vrf_keygen(a, b); KEEP(a)) TIME(1, 64, vrf_eval(want, k, x, 32); KEEP(want))
    TIME(2, 1, CHECK(vrf_prove(proof, k, &s))) TIME(3, 1, CHECK(ok(&s))) trials += get(proof + oCtr, 0, 32) + 1;
    TIME(4, 1, ring_load(&ring, *keys); CHECK(vrf_prove(proof, k, &s))) TIME(5, 1, ring_load(&ring, *keys); CHECK(ok(&s)))
    CHECK(!memcmp(out, want, 32));
  }
  double mean = 0; FOR(i, reps) mean += t[2][i] / reps;
  printf("{\"bytes\": %d", PROOF);
  FOR(k, 6) { qsort(t[k], reps, 8, dcmp); printf(", \"%s\": %.4g", name[k], t[k][reps / 2]); }
  printf(", \"prove_mean\": %.4g, \"trials\": %.0f, \"memory_kB\": %zu}\n", mean, trials / reps, (sizeof S + sizeof P + sizeof ring) / 1000);
}

int main(int argc, char **argv) {
  int n = argc == 3 ? atoi(argv[2]) : 0;
  if (argc < 2 || (strcmp(argv[1], "taint") && (n < 1 || n > 4096 || (strcmp(argv[1], "time") && strcmp(argv[1], "test"))))) return puts("usage: ringvrf time RUNS | test STRIDE | taint [CONTROL]"), 2;
  vrf_init(); FOR(i, RING) vrf_keygen(keys[i], sk[i]);
  ring_load(&ring, *keys);
  if (!strcmp(argv[1], "time")) timing(n);
  else if (!strcmp(argv[1], "test")) test(n);
#ifdef TAINT
  else if (argc > 2) {                           // a control: a branch on the top bit of the output, or on the selector's, which the index reaches through carries
    Witness w; vrf_eval(want, sk[341], x, 32); make_witness(&w, sk[341], &s);
    leak(strcmp(argv[2], "output") ? w.selector >> (SELBITS - 1) : want[31] >> 7);
  } else {
    u64 sum = 0;
    FOR(i, 3) { vrf_eval(want, sk[341 * i], x, 32); CHECK(vrf_prove(proof, sk[341 * i], &s) && ok(&s)); HASH(&sum, 8, 0, {&sum, 8}, {proof, PROOF}); }
    printf("no branch or address reported as depending on a secret, in three proofs that hash to %016lx\n", sum);
  }
#endif
}
