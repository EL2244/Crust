/* The adapter of vrf.c for tools/ct/valgrind. The marks begin after the hashes, and come from the first input. */
#include "ct.h"
#define MEMCHECK
#include "vrf.c"
static int proves(const u8 *in, const u8 *seed, const u8 *rnd) {
    static Secret sk; static Key key; static u8 pk[PK], proof[BODY + NMAX + 1]; u8 y[32], e[32];
    marked = *in; marked ^= *(volatile const u8 *)in; attempts = 0;
    keygen(&sk, pk, seed); forget(&key); parse(&key, pk);
    int size = prove(proof, &sk, &key, y, 0, rnd); evaluate(e, &sk, &key, y, 0);
    return !verify(y, &key, y, 0, proof, size) || memcmp(e, y, 32);
}
static int any(const struct ct_op *op, u8 *out, const u8 *in) { return proves(in, in + 1, in + 33); }
static int vector(const struct ct_op *op, u8 *out, const u8 *in) { u8 seed[32], rnd[32] = {0}; FOR(i, 32) seed[i] = i; return proves(in, seed, rnd) || attempts != 5; }
static const struct ct_op ops[] = {{"c", "any", "Zero:1,seed:32,coins:32", .run = any}, {"c", "vector", "Zero:1", .run = vector}};
const struct ct_lib *ct_open(const char *arg) { static const struct ct_lib lib = {CT_ABI, "lattice-vrf", 2, ops}; setup(); return &lib; }
