/* bench CPUS ROUNDS SEED DIGEST: times every map of one curve and backend, the steps they are made of, and the maps
 * from a message: after SHAKE256, or after expand_message_xmd for those of RFC 9380.  It first compares its results with the reference (digest.py) and stops if they differ. */
#define _GNU_SOURCE
#include "curve.h"
#include "derive.h"
#include "hash.h"
#include "timer.h"

#define maps JOIN(p, CURVE, _maps)
#define MESSAGE 32
#define TAG 24
static uint8_t in[256][4 * L], message[256][TAG + MESSAGE]; /* the tag comes first */
static uint64_t out[6 * W];
static fe a[256], r, s;
static point points[256], sum;
static struct xmd sha;
static volatile mask sink;

static void run_map(unsigned i) { ((const struct map *)current)->run(out, in[i & 255]); }
static void nothing(void *o, const uint8_t *i) { (void)o, (void)i; }
static void guard(unsigned i) { guarded(nothing, out, in[i & 255]); }
static void entry(unsigned i) { JOIN(p, CURVE, _derive)((uint8_t *)out, in[i & 255]); }

/* Products, sums and tests in dependent chains of 100.  On P-521 the sums outgrow their bounds and wrap, which changes
 * values only. */
#define CHAINED(name, op)                       \
  static void name(unsigned i) {                \
    const fe *b = &a[i & 255];                  \
    for (int k = 0; k < 50; k++) {              \
      op(s, r);                                 \
      op(r, s);                                 \
    }                                           \
    (void)b;                                    \
  }
#define MUL(x, y) fe_mul(x, y, *b)
#define ADD(x, y) fe_add(x, y, *b)
CHAINED(mul, MUL)
CHAINED(sqr, fe_sqr)
CHAINED(add, ADD)
#define PARITY(x, y) fe_cneg(x, *b, fe_is_odd(y))
#define EQUAL(x, y) fe_cneg(x, *b, fe_equal(y, *b))
CHAINED(parity, PARITY)
CHAINED(equal, EQUAL)
#define ONE_POWER(e) static void one_##e(unsigned i) { pow_##e(r, a[i & 255]); }
#define TWO_POWERS(e) static void two_##e(unsigned i) { pow2_##e(r, s, a[i & 255], a[(i + 1) & 255]); }
ONE_POWER(p1d4) ONE_POWER(m3d4) ONE_POWER(p1d8) ONE_POWER(m7d8) TWO_POWERS(p1d4) TWO_POWERS(m3d4)
static void symbol(unsigned i) { sink = fe_is_square(a[i & 255]); }
static void symbol_chained(unsigned i) { sink = fe_is_square(a[(i + sink) & 255]); } /* waits for the last result */
static void symbol2(unsigned i) { fe_is_square2(out, a[i & 255], a[(i + 1) & 255]); }
static void inverse(unsigned i) { fe_inv(r, a[i & 255]); }
static void inverse_symbol(unsigned i) { sink = fe_inv_is_square(r, a[i & 255]); }
static void addition(unsigned i) { point_add(&sum, &points[i & 255], &points[(i + 1) & 255]); }

static uint8_t expanded[2 * WIDE];
static void by_shake(unsigned i) { shake256(expanded, 2 * L, message[i & 255], TAG + MESSAGE); }
static void by_xmd(unsigned i) { xmd(&sha, expanded, 2 * WIDE, message[i & 255] + TAG, MESSAGE, message[0], TAG); }
static void shake_map(unsigned i) { by_shake(i), ((const struct map *)current)->run(out, expanded); }
static void xmd_map(unsigned i) { by_xmd(i), ((const struct map *)current)->run(out, expanded); }

/* Eight bytes of SHAKE256 over the results on 16 inputs, written as the reference writes them. */
static uint64_t digest(void (*run)(unsigned), enum form form, size_t count) {
  static uint8_t all[16 * 4 * L];
  uint8_t *p = all;
  uint64_t d;
  for (unsigned i = 0; i < 16; i++) {
    run(i);
    for (size_t k = 0; k < count; k++) {
      point q;
      fe x, y;
      if (form == AFFINE) {
        memcpy(p, (uint8_t *)out + 2 * L * k, 2 * L);
      } else {
        memcpy(&q, out + 3 * W * k, sizeof q);
        if (form == X_ONLY) memcpy(q.Z, q.Y, sizeof q.Z);
        point_to_affine(x, y, &q);
        fe_to_bytes(p, x);
        fe_to_bytes(p + L, y);
      }
      p += form == X_ONLY ? L : 2 * L;
    }
  }
  shake256((uint8_t *)&d, 8, all, p - all);
  return d;
}

int main(int argc, char **argv) {
  static const char *forms[] = {"projective", "x_only", "affine"};
  static struct item items[100] = {
      {"control", "step", control, 0, 1}, {"mul", "step", mul, 0, 100}, {"sqr", "step", sqr, 0, 100},
      {"add", "step", add, 0, 100}, {"parity_cneg", "step", parity, 0, 100}, {"equal_cneg", "step", equal, 0, 100},
      {"pow_p1d4", "step", one_p1d4, 0, 1}, {"pow_m3d4", "step", one_m3d4, 0, 1},
      {"pow_p1d8", "step", one_p1d8, 0, 1}, {"pow_m7d8", "step", one_m7d8, 0, 1}, {"pow2_p1d4", "step", two_p1d4, 0, 1},
      {"pow2_m3d4", "step", two_m3d4, 0, 1}, {"symbol", "step", symbol, 0, 1}, {"symbol_chained", "step", symbol_chained, 0, 1}, {"symbol2", "step", symbol2, 0, 1},
      {"inverse", "step", inverse, 0, 1}, {"inverse_symbol", "step", inverse_symbol, 0, 1},
      {"point_add", "step", addition, 0, 1}, {"guard", "step", guard, 0, 1}, {"derive", "guarded", entry, 0, 1},
      {"shake256", "message", by_shake, 0, 1}, {"xmd", "message", by_xmd, 0, 1}};
  if (argc != 5) return 2;
  set_modes();
  srand(atoi(argv[3]));
  xmd_init(&sha, CURVE == 384 ? 48 : 64);
  for (unsigned i = 0; i < 256; i++) {
    uint8_t seed = i;
    shake256(in[i], sizeof in[i], &seed, 1);
    memset(message[i], 'x', TAG);
    memcpy(message[i] + TAG, in[i], MESSAGE);
    fe_from_bytes(a[i], in[i]);
    maps[0].run(&points[i], in[i]);
  }
  fe_carry(r, a[0]);

  unsigned n = 0;
  while (items[n].name) n++;
  uint64_t total = digest(entry, AFFINE, 1), last = 0;
  for (const struct map *m = maps; m->name; m++) {
    current = m;
    uint64_t d = digest(run_map, m->form, m->count);
    if (m == maps || strcmp(m->name, m[-1].name)) total += d;
    else if (d != last) total++;
    last = d;
    items[n++] = (struct item){m->name, forms[m->form], run_map, m, m->count, 0, 0, 0};
    if (m->form == AFFINE && m->count == 1 && m->bytes > WIDE) { /* from a message to an affine point */
      void (*run)(unsigned) = m->bytes == 2 * L ? shake_map : xmd_map;
      total += digest(run, AFFINE, 1);
      items[n++] = (struct item){m->name, "message", run, m, 1, 0, 0, 0};
    }
  }
  if (total != strtoull(argv[4], 0, 16)) return puts("wrong"), 1;
  measure(items, n, atoi(argv[2]), argv[1]);
}
