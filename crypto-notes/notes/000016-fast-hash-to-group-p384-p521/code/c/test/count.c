/* Prints the operations of each map, counted in one run of a build with -DFE_CHECK. */
#include <stdio.h>
#include <string.h>
#include "../derive.h"

extern long fe_count[128];

int main(void) {
  static const char *const form[] = {"projective", "x only", "affine"};
  static uint8_t in[264] = {1, 2, 3};
  static uint64_t out[54];
  puts("M, S: products and squares; C: products by constants; k: by small integers; a: sums and differences;");
  puts("s, m: squares and products inside powers; L: symbols; I: inversions; G: inversions with a symbol. For all inputs of a call.");
  for (int curve = 0; curve < 2; curve++)
    for (const struct map *m = curve ? p521_maps : p384_maps; m->name; m++) {
      memset(fe_count, 0, sizeof fe_count);
      m->run(out, in);
      printf("%s %-29s %-10s %zu", curve ? "P-521" : "P-384", m->name, form[m->form], m->count);
      for (const char *c = "MSCkasmLIG"; *c; c++) printf(" %4ld%c", fe_count[(int)*c], *c);
      puts("");
    }
}
