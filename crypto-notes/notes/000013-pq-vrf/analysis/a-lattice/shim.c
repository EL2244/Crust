/* Exposes the design's C code to c_code.py. */
#include "vrf.c"
static Key key; static Secret sk;
int load(const u8 *pk) { forget(&key); return parse(&key, pk); }
void fresh(u8 *pk, const u8 *seed) { keygen(&sk, pk, seed); load(pk); }
int check(u8 *y, const u8 *proof, int n) { return verify(y, &key, (const u8 *)"x", 1, proof, n); }
void last(u8 *bits, int n) { H(bits, 16, &key, (const u8 *)"x", 1, 1, message, 2 + n + CELLS + 12800); }
int make(u8 *proof, const u8 *rnd) { return prove(proof, &sk, &key, (const u8 *)"x", 1, rnd); }
long tries(void) { return attempts; }
