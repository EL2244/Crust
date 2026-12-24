// Generates the tree of the compression. The file, and not this program, defines the scheme, and
// compress_bound.c evaluates the paper's bound for the file.
// Usage: cc -O2 compress_tree.c -lm && ./a.out > compress.tree
//
// Each node becomes a plain leaf, a coded leaf or an inner node, whichever is cheapest. The cost
// is the number of bits sent, plus small penalties for running time.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { ROOT_BIAS = 56, POSITIONS = 85 << 20, WIDTH = 192, MAX_COLUMNS = 32768, SLOPES = 1 << 20 };
static const double ABORT_BITS = 140;  // a coded leaf aborts with probability at most 2^-140
static const double FORCED_PENALTY = 0.005, INNER_PENALTY = 0.0003;  // for each position

// The nodes in preorder: 0 for an inner node, 1 for a plain leaf, 2 + slope for a coded leaf.
static uint32_t tree[1 << 20];
static long nodes;

// The logarithm of an upper bound on the sum of (l - j) exp(r j) over 0 < j < l.
static double log_sum(double r, double l) {
  double bound = log(l * l / 2) + (r > 0 ? r * l : 0);
  if (r > 0) bound = fmin(bound, r * l + r - 2 * log(expm1(r)));
  if (r < 0) bound = fmin(bound, log(l) - log(expm1(-r)));
  return bound;
}

// The logarithm of the bound of the lemma on dependent rows, for l positions that are forced with
// probability a, minimized over 41 values of x.
static double log_dependent(double a, long l, long slope) {
  double lambda = (double)slope / SLOPES, best = 1e9;
  for (int j = 0; j <= 40; j++) {
    double log_x = M_LN2 * (1 - j / 100.), log_gamma = log1p(a * expm1(log_x));
    double one_row = log(l * a) - WIDTH * M_LN2;
    double more_rows = 2 * log(a) - log_gamma - log_x * (WIDTH - (slope ? 15 * lambda + 8 : 0)) +
                       log_sum(log_gamma - lambda * log_x, l);
    double larger = fmax(one_row, more_rows);
    best = fmin(best, larger + log(exp(more_rows - larger) + exp(one_row - larger)));
  }
  return best;
}

// The least slope at which a leaf aborts rarely enough, or SLOPES if there is none.
static long least_slope(double a, long l) {
  long too_small = -1, enough = SLOPES;
  while (enough - too_small > 1) {
    long middle = (too_small + enough) / 2;
    if (log_dependent(a, l, middle) <= -ABORT_BITS * M_LN2)
      enough = middle;
    else
      too_small = middle;
  }
  return enough;
}

// In a distribution, entry i is the probability that the scaled bias is i or -i.
// This adds the mass p b / 8192 to the two integers next to x / b, keeping the mean.
static void round_into(double *distribution, long x, long b, double p) {
  if (b == 0) return;
  distribution[x / b] += p * ((b - x % b) / 8192.);
  distribution[x / b + 1] += p * (x % b / 8192.);
}

// Appends the cheapest subtree for a node with l positions, and returns its cost.
static double build(const double *distribution, long l, int depth) {
  // The probability that a position is forced, rounded up to a grid so that slopes can be reused.
  double a = 0;
  for (int i = 0; i <= 64; i++) a += distribution[i] * i / 64;
  a = fmin(a * (1 + 1e-9) + 1e-300, 1 - 1e-12);
  int point = fmax(0, fmin(1290, ceil(log(a / (1 - a)) * 40) + 800));
  a = 1 / (1 + exp(-(point - 800) / 40.));
  static long known[40][1291];  // one more than the slope
  if (!known[depth][point]) known[depth][point] = 1 + (point < 1290 ? least_slope(a, l) : SLOPES);
  long slope = known[depth][point] - 1;

  long columns = 8 * (slope * (l / 16 - 1) >> 19) + WIDTH;
  double coded_cost = columns + FORCED_PENALTY * a * l;
  int coded = slope < SLOPES && coded_cost < l && columns <= MAX_COLUMNS && l <= 1 << 25;
  double leaf_cost = coded ? coded_cost : l;

  long here = nodes;
  if (l % 128 == 0 && l >= 1024 && (1 - a) * l >= 150 && !(coded && a * l < 40)) {
    double left[66] = {0}, right[66] = {0};
    for (long i = 0; i <= 64; i++)
      for (long j = 0; j <= i; j++) {
        double p = distribution[i] * distribution[j] * (i == j ? 1 : 2);
        if (p == 0) continue;
        round_into(left, 64 * i * j, 4096, 2 * p);
        round_into(right, 4096 * (i + j), 4096 + i * j, p);
        round_into(right, 4096 * (i - j), 4096 - i * j, p);
      }
    tree[nodes++] = 0;
    double cost = build(left, l / 2, depth + 1);
    cost += build(right, l / 2, depth + 1);
    cost += INNER_PENALTY * l;
    if (cost < leaf_cost) return cost;
  }
  nodes = here;
  tree[nodes++] = coded ? 2 + slope : 1;
  return leaf_cost;
}

int main(void) {
  double root[66] = {0};
  root[ROOT_BIAS] = 1;
  build(root, POSITIONS, 0);
  fwrite(tree, 4, nodes, stdout);
}
