/* Reads lines "map input output" (code/reference/cases.py) and runs every form of the map on them, guarded.
 * Fails if a result differs, if a map has no case, or if a write passes the end of a result. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../curve.h"
#include "../derive.h"

static size_t unhex(uint8_t *out, const char *s) {
  size_t n = strlen(s) / 2;
  for (size_t i = 0; i < n; i++) sscanf(s + 2 * i, "%2hhx", out + i);
  return n;
}

static void element(fe r, const uint64_t *w) {
  memcpy(r->v, w, sizeof r->v);
  GIVE(r, 8);
}

/* The bytes that the reference prints for a result. */
static size_t normal(uint8_t *out, const struct map *m, const uint64_t *got) {
  point p;
  fe x, y;
  if (m->form == AFFINE) {
    memcpy(out, got, 2 * L * m->count);
    return 2 * L * m->count;
  }
  for (size_t i = 0; i < m->count; i++) {
    element(p.X, got + 3 * W * i);
    element(p.Y, got + 3 * W * i + W);
    element(p.Z, got + 3 * W * i + (m->form == X_ONLY ? 1 : 2) * W);
    if (fe_is_zero(p.Z) && (m->form == X_ONLY || !fe_is_zero(p.X) || fe_is_zero(p.Y))) return 0; /* not a point */
    point_to_affine(x, y, &p);
    fe_to_bytes(out + 2 * L * i, x);
    fe_to_bytes(out + 2 * L * i + L, y);
  }
  return m->form == X_ONLY ? L : 2 * L * m->count;
}

int main(void) {
  static char name[64], in_hex[1024], out_hex[1024];
  static int seen[64];
  const struct map *maps = JOIN(p, CURVE, _maps);
  long runs = 0, wrong = 0;
  while (scanf("%63s %1023s %1023s", name, in_hex, out_hex) == 3) {
    uint8_t want[4 * L], have[4 * L], *in = malloc(strlen(in_hex) / 2); /* of the exact size, for the sanitizers */
    size_t in_len = unhex(in, in_hex), out_len = unhex(want, out_hex);
    for (const struct map *m = maps; m->name; m++) {
      if (strcmp(m->name, name)) continue;
      size_t size = m->count * (m->form == AFFINE ? 2 * L : m->form == X_ONLY ? 16 * W : 24 * W);
      uint64_t got[6 * W + 1];
      memset(got, 0xa5, sizeof got);
      guarded(m->run, got, in);
      int ok = in_len == m->bytes * m->count && normal(have, m, got) == out_len && !memcmp(have, want, out_len) &&
               ((uint8_t *)got)[size] == 0xa5;
      if (!ok && wrong++ < 10) printf("wrong: %s form %d %s\n", name, m->form, in_hex);
      seen[m - maps] = 1;
      runs++;
    }
    if (!strcmp(name, "derive_b")) { /* the public entry, in place */
      JOIN(p, CURVE, _derive)(in, in);
      if (memcmp(in, want, 2 * L) && wrong++ < 10) printf("wrong: public entry %s\n", in_hex);
    }
    free(in);
  }
  for (const struct map *m = maps; m->name; m++)
    if (!seen[m - maps]) wrong++, printf("no case: %s\n", m->name);
  printf("%ld runs, %ld wrong\n", runs, wrong);
  return wrong != 0;
}
