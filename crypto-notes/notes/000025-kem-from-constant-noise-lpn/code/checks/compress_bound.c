// The constants in the analysis of the compression, for a given tree, in floating point.
// Usage: cc -O2 compress_bound.c -lm && ./a.out compress.tree
//
// It carries the distribution of the scaled bias from the root to each leaf, and adds up the
// bounds on the probability that the forced rows of a coded leaf are dependent.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t tree[8192];
static long nodes, next_node;

// Totals over the tree.
static long inner_nodes, plain_leaves, coded_leaves, max_depth;
static long sent_bits, pairs, coded_positions, columns, max_columns;
static long beta_bits, offset_pieces, coin_pieces;
static double dependent;

static long divide_up(long a, long b) { return (a + b - 1) / b; }

// The lemma on dependent rows, for l positions that are forced with probability a and the slope
// mu, minimized over x = 1.005, 1.010, ..., 2.
static double leaf_bound(double l, double a, double mu) {
  double lambda = mu / 1048576, width = mu ? 184 - 15 * lambda : 192, best = 1;
  for (int i = 1; i <= 200; i++) {
    double x = 1 + i / 200., gamma = 1 + a * (x - 1);
    // The sum of (l - j) r^j over 0 < j < l, where r = gamma x^-lambda = 1 + d.
    long double log_r = log1pl((long double)a * (x - 1)) - lambda * logl(x);
    long double d = expm1l(log_r), sum;
    if (log_r * l > 600) continue;
    if (fabsl(log_r * l) < 1e-4)
      sum = 1.001 * l * l / 2;  // an upper bound, to avoid cancellation
    else
      sum = (1 + d) * (expm1l(log_r * l) - l * d) / (d * d);
    best = fmin(best, l * a * exp2(-192) + a * a / gamma * pow(x, -width) * sum);
  }
  return best;
}

// In a distribution, entry 64 + t is the probability of the scaled bias t.
// This adds the mass p to the two integers next to x / b, keeping the mean.
static void round_into(double *distribution, long x, long b, double p) {
  int sign = x < 0 ? -1 : 1;
  long quotient = labs(x) / b, remainder = labs(x) % b;
  distribution[64 + sign * quotient] += p * (b - remainder) / b;
  if (remainder) distribution[64 + sign * (quotient + 1)] += p * remainder / b;
}

static void coded_leaf(const double *distribution, long l, long mu) {
  long g = 8 * (mu * ((l - 1) / 16) >> 19) + 192;
  double forced = 0;
  for (int t = -64; t <= 64; t++) forced += distribution[64 + t] * abs(t) / 64;
  dependent += leaf_bound(l, forced, mu);

  coded_leaves++;
  sent_bits += g;
  columns += g;
  coded_positions += l;
  offset_pieces += divide_up(l, 512);
  coin_pieces += l / 64 + divide_up(g, 512);
  if (l + g - 1 > beta_bits) beta_bits = l + g - 1;
  if (g > max_columns) max_columns = g;
}

static void visit(const double *distribution, long l, long depth) {
  if (next_node >= nodes || l % 64 || !l) exit(1);
  long kind = tree[next_node++];
  if (depth > max_depth) max_depth = depth;
  if (kind >= 2) {
    coded_leaf(distribution, l, kind - 2);
  } else if (kind == 1) {
    plain_leaves++;
    sent_bits += l;
    coin_pieces += l / 64;
  } else {
    inner_nodes++;
    pairs += l / 2;
    coin_pieces += l / 128;
    double left[129] = {0}, right[129] = {0};
    for (int t = -64; t <= 64; t++)
      for (int t2 = -64; t2 <= 64; t2++) {
        double p = distribution[64 + t] * distribution[64 + t2];
        if (p == 0) continue;
        round_into(left, t * t2, 64, p);
        for (int u = 0; u < 2; u++) {
          int v = u ? -t : t, b = 4096 + v * t2;  // the bit u has probability b / 8192
          if (b) round_into(right, 4096L * (v + t2), b, p * b / 8192);
        }
      }
    visit(left, l / 2, depth + 1);
    visit(right, l / 2, depth + 1);
  }
}

int main(int argc, char **argv) {
  FILE *file = argc > 1 ? fopen(argv[1], "rb") : NULL;
  if (!file) return 1;
  nodes = fread(tree, 4, 8192, file);
  if (fgetc(file) != EOF) return 1;
  double n = 85L << 20, root[129] = {0};
  root[64 + 56] = 1;
  visit(root, n, 0);
  if (next_node != nodes) return 1;

  // The lemma on digits. All 32 registers are filled together, from 26 pieces.
  long fillings = divide_up(pairs, 512);
  coin_pieces += 26 * fillings;
  double each = 0;
  for (int j = 0; j < 16; j++) each += 8. / 7 * exp2(13 + 16 * j - 416);
  double inexact = 32 * fillings * each;

  printf("nodes %ld: inner %ld, plain leaves %ld, coded leaves %ld; depth %ld\n", nodes,
         inner_nodes, plain_leaves, coded_leaves, max_depth);
  printf("output %ld bytes (%.5f of the input); most columns in a leaf %ld\n", sent_bits / 8,
         sent_bits / n, max_columns);
  printf(
      "per input bit: pairs %.4f, positions in coded leaves %.4f, columns %.5f, coin bits %.2f\n",
      pairs / n, coded_positions / n, columns / n, 512. * coin_pieces / n);
  printf("hash blocks: beta %ld, offsets %ld, coins %ld\n",
         8 * divide_up(divide_up(beta_bits, 512), 21), 8 * divide_up(offset_pieces, 21),
         8 * divide_up(coin_pieces, 17));
  printf("dependent rows: 2^%.3f\n", log2(dependent));
  printf("inexact digits: 2^%.3f registers filled, 2^%.3f each, 2^%.3f\n", log2(32. * fillings),
         log2(each), log2(inexact));
  printf("total: 2^%.3f\n", log2(dependent + inexact));
}
