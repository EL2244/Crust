/* The adapter of tools/ct: the public entry, every map behind the guard, and the symbols by themselves.
 * Two controls: opened with "bare" it leaves the guard out, with "branch" it branches on the result. */
#include <stdio.h>
#include <string.h>
#include "ct.h"
#include "derive.h"
#include "symbol.h"

static int entry(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
  ((void (*)(uint8_t *, const uint8_t *))op->arg)(out, in);
  return 0;
}
static int with_guard(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
  guarded(((const struct map *)op->arg)->run, out, in);
  return 0;
}
static int bare(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
  ((const struct map *)op->arg)->run(out, in);
  return 0;
}
static int branch(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
  with_guard(op, out, in);
  if (out[op->out_len - 1] & 1) __asm__ volatile("nop");
  return 0;
}
static int (*map)(const struct ct_op *, uint8_t *, const uint8_t *) = with_guard;

#define SYMBOLS(p, w) \
  static void p##_one(void *out, const uint8_t *in) { *(uint8_t *)out = (uint8_t)p##_is_square((const uint64_t *)in); } \
  static void p##_two(void *out, const uint8_t *in) { \
    uint64_t m[2]; \
    p##_is_square2(m, (const uint64_t *)in, (const uint64_t *)in + w); \
    *(uint8_t *)out = (uint8_t)((m[0] & 15) | (m[1] & 240)); \
  } \
  static void p##_inverse(void *out, const uint8_t *in) { \
    ((uint64_t *)out)[w] = p##_invert_is_square(out, (const uint64_t *)in); \
  } \
  static const struct map p##_symbols[] = { \
      {"is_square", p##_one, 0, 1, 1}, {"is_square2", p##_two, 0, 1, 2}, {"invert_is_square", p##_inverse, 0, 8 * w + 8, 1}, {0}};
SYMBOLS(p384, 6)
SYMBOLS(p521, 9)

static struct ct_op ops[128];
static char text[128][2][64];
static struct ct_lib lib = {CT_ABI, BACKEND, 0, ops};

static void add(const char *set, const char *name, const char *form, const char *inputs, size_t bytes, size_t out_len,
                int (*run)(const struct ct_op *, uint8_t *, const uint8_t *), const void *arg) {
  char (*t)[64] = text[lib.n_ops];
  snprintf(t[0], 64, "%s%s", name, form);
  snprintf(t[1], 64, inputs, bytes, bytes);
  ops[lib.n_ops++] = (struct ct_op){set, t[0], t[1], out_len, 0, 0, 0, run, arg, 0};
}

static void curve(const char *set, size_t w, size_t l, const void *derive, const struct map *maps, const struct map *symbols) {
  static const char *form[] = {"_projective", "_x_only", "_affine"};
  add(set, "derive", "_entry", "Bytes:%zu", 2 * l, 2 * l, entry, derive);
  for (const struct map *m = maps; m->name; m++) {
    size_t out[] = {24 * w, 16 * w, 2 * l};
    add(set, m->name, form[m->form], m->count == 1 ? "Bytes:%zu" : "Bytes:%zu,More:%zu", m->bytes, m->count * out[m->form], map, m);
  }
  for (const struct map *m = symbols; m->name; m++) add(set, m->name, "", m->count == 1 ? "X:%zu" : "X:%zu,Y:%zu", 8 * w, m->bytes, map, m);
}

const struct ct_lib *ct_open(const char *arg) {
  if (!lib.n_ops) {
    if (!strcmp(arg, "bare")) map = bare, lib.name = BACKEND "-bare";
    if (!strcmp(arg, "branch")) map = branch;
    curve("p384", 6, 48, (const void *)p384_derive, p384_maps, p384_symbols);
    curve("p521", 9, 66, (const void *)p521_derive, p521_maps, p521_symbols);
  }
  return &lib;
}
