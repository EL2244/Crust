// Times the scan of a ring on random data, in ns for the unit named.   clang -O3 -march=native bench.c
#include "../../model/bench/prims.h"
#include "kernel.c"
static void *junk(size_t n) { void *p = aligned_alloc(64, (n+63)/64*64); fill(p, n); return p; }
volatile K sink_;
NOINL void scan(const K *ring, const K *col, const K *row) {         // the table polynomial: 2^20 keys of three elements
  Acc t = {0};
  FOR(r, 1024) { Acc s = {0}; FOR(c, 3072) mac(&s, *ring++, col[c]); mac(&t, red(s), row[r]); }
  sink_ = red(t);
}
#define MEDIAN(name, units, call) { double t[15]; FOR(r,15) { t[r] = -now(); call; t[r] += now(); } qsort(t, 15, 8, dcmp); printf("%.4f %s\n", t[7]/(units), name); }
int main(void) {
  K *big = junk(48 << 20), *x = junk(1 << 18);
  MEDIAN("scan: one element of a key", 3 << 20, scan(big, x, x+4096));
}
