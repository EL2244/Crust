/* Runs symbol.c on the lines of its input and prints what it computes, with the state after each pass.
 *
 *   step a g c s t         one step on these registers
 *   N op x y [m]           op = 1, 2, i: is_square(x), is_square2(x, y), invert_is_square(x) for
 *                          N = 384 or 521, modulo p or, with the same counts, modulo the odd number m
 */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static void words(const uint64_t *x, int n) {
  for (int i = 0; i < n; i++) printf(" %" PRIx64, x[i]);
}

#define TRACE(z, pass, n)                                                     \
  for (int j = 0; j < k; j++) {                                               \
    uint64_t w[6] = {z[j].w.a, z[j].w.g, z[j].w.c, z[j].w.s, z[j].w.t, z[j].turns}; \
    printf("pass %d", (int)pass), words(w, 6);                                     \
    printf(" f"), words(z[j].f, n), printf(" g"), words(z[j].g, n);           \
    if (invert) printf(" d"), words(z[j].d, F->limbs), printf(" e"), words(z[j].e, F->limbs); \
    printf("\n");                                                             \
  }
#include "../symbol.c"

static void number(uint64_t *x, const char *s) {
  size_t n = strlen(s);
  memset(x, 0, 80);
  for (size_t i = 0; i < n; i++) {
    uint64_t d = (uint64_t)(s[n - 1 - i] <= '9' ? s[n - 1 - i] - '0' : s[n - 1 - i] - 'a' + 10);
    x[i / 16] |= d << i % 16 * 4;
  }
}

int main(void) {
  char line[600], a[140], b[140], c[140], op;
  while (fgets(line, sizeof line, stdin)) {
    regs w;
    int bits, got;
    uint64_t x[10], y[10], m[10], out[2];
    if (sscanf(line, "step %" SCNx64 " %" SCNx64 " %" SCNx64 " %" SCNx64 " %" SCNx64, &w.a, &w.g, &w.c, &w.s, &w.t) == 5) {
      step(&w);
      uint64_t r[5] = {w.a, w.g, w.c, w.s, w.t};
      printf("step"), words(r, 5), printf("\n");
      continue;
    }
    if ((got = sscanf(line, "%d %c %139s %139s %139s", &bits, &op, a, b, c)) < 4) return 2;
    int big = bits == 521, n = big ? 9 : 6;
    number(x, a), number(y, b);
    x[n] = y[n] = UINT64_MAX; /* not to be read or written */
    if (got == 5) {
      field F = big ? P521 : P384;
      number(m, c);
      F.inv = m[0];
      for (int i = 0; i < 5; i++) F.inv *= 2 - m[0] * F.inv;
      F.inv = -F.inv & LOW60;
      for (int i = 0; i < F.limbs; i++) F.p[i] = (uint64_t)(((u128)m[60 * i / 64 + 1] << 64 | m[60 * i / 64]) >> 60 * i % 64) & LOW60;
      if (op == '1') out[0] = is_square(x, &F);
      if (op == '2') is_square2(out, x, y, &F);
      if (op == 'i') out[0] = invert_is_square(x, x, &F);
    } else {
      if (op == '1') out[0] = (big ? p521_is_square : p384_is_square)(x);
      if (op == '2') (big ? p521_is_square2 : p384_is_square2)(out, x, y);
      if (op == 'i') out[0] = (big ? p521_invert_is_square : p384_invert_is_square)(x, x);
    }
    if (x[n] != UINT64_MAX) return 3;
    printf("out"), words(out, op == '2' ? 2 : 1);
    if (op == 'i') words(x, n);
    printf("\n");
  }
}
