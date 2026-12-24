/* A libFuzzer target: every map gives a point of the curve, and the forms of one function agree. */
#include <stdlib.h>
#include <string.h>
#include "../curve.h"
#include "../derive.h"

/* Prefixes or lists of names that compute the same function of their first input. */
static const char *const families[] = {"derive_", "fourth_root_written fourth_root_shared fourth_root_forward fourth_root_forward_x2",
                                       "sswu_hash sswu_hash_serial sswu_hash_forward", "sswu_encode", "total_twice"};
static int family(const char *name) {
  for (int i = 0; i < 5; i++)
    if (!strncmp(name, families[i], strlen(families[i])) || strstr(families[i], name)) return i;
  return -1;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  uint8_t in[4 * L] = {0}, first[5][2 * L];
  int seen[5] = {0};
  memcpy(in, data, size < sizeof in ? size : sizeof in);
  for (const struct map *m = JOIN(p, CURVE, _maps); m->name; m++) {
    uint64_t out[6 * W];
    uint8_t xy[2 * L];
    fe x, y, g;
    point p;
    m->run(out, in);
    if (m->form == AFFINE) {
      memcpy(xy, out, 2 * L);
    } else {
      memcpy(p.X->v, out, 8 * W), memcpy(p.Y->v, out + W, 8 * W), memcpy(p.Z->v, out + (m->form == X_ONLY ? 1 : 2) * W, 8 * W);
      GIVE(p.X, 8), GIVE(p.Y, 8), GIVE(p.Z, 8);
      point_to_affine(x, y, &p);
      fe_to_bytes(xy, x), fe_to_bytes(xy + L, y);
    }
    fe_from_bytes(x, xy), fe_from_bytes(y, xy + L);
    curve_rhs(g, x);
    int f = family(m->name), identity = fe_is_zero(x) && fe_is_zero(y);
    if (m->form != X_ONLY && !is_root(y, g) && (f == 0 || !identity)) abort();
    if (f >= 0 && seen[f] && memcmp(first[f], xy, m->form == X_ONLY ? L : 2 * L)) abort();
    if (f >= 0 && !seen[f]++) memcpy(first[f], xy, 2 * L);
  }
  return 0;
}
