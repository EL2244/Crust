// Builds the look-up circuit as the proof of its lemma describes it, for a pseudorandom table, and
// checks it.
//
//   cc -O2 -o circuit circuit.c -lm; for x in $(./circuit); do ./circuit $x || echo FAILED; done > circuit.out
//
// This takes a few minutes. Without arguments the program lists the names of its cases.
// Other sizes: ./circuit P P' [r [seed]].
//
// The circuit is executed layer by layer on basis states, with random values for the output register and for the
// ancillas in the state |+>. The program checks that
//   - the numbers of gates, ancillas and layers satisfy the bounds of the lemma and of its proof,
//   - no qubit is used twice in a layer,
//   - the output register is used only as the target of CNOT gates, in layer 20 and in one chosen layer,
//   - the addressed block is added to the output register, or nothing if the control bit is 0 or the address is not
//     in the table,
//   - the address and the control bit are unchanged, and the ancillas other than u and u' return to 0.
// In the output, "x <= y" compares a count x with its bound y; the bounds for the whole circuit are h_+ - 2^15, n_anc
// and 453. The letters are those of the proof; its types are called families here. Layers are numbered from 1 and steps
// from 0.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 1088            // bits in a block
#define CL 8              // groups in a class
#define COPIES (64 / CL)  // copies of the indicators of groups and of their sums
#define STEPS (17 * CL + 17)
#define FIRST (17 * CL + 214)  // the first layer allowed for the second addition to the output register
#define LAST (17 * CL + 317)   // the bound on the number of layers
#define USED 370               // a layer between these two
#define SETS 65536             // sets of values of iota
#define STAGE 120              // layers for the first stage
#define BATCH 64               // basis states that are simulated at once, one in each bit of a word
#define CEIL(a, b) (((a) + (b) - 1) / (b))
#ifdef __GNUC__
#define PREFETCH(p) __builtin_prefetch(p, 0, 2)  // affects only the running time
#else
#define PREFETCH(p) ((void)0)
#endif
typedef uint64_t Word;
typedef long long Count;

// ---------- The cases ----------

// The row numbers are consecutive from 0, or their upper 11 bits are random and include the greatest value.
enum { CONSECUTIVE, SCATTERED };

// The number of addresses that are tested in each group, in addition to a sample of at least BATCH inputs.
enum { SAMPLE = 0, EVERY_GROUP = 1, EVERY_ADDRESS = 512 };

enum {
  NO_FAULT,
  EXTRA_COPY,           // the bits d have r + 1 copies
  FEWER_COPIES,         // one copy of the sums of indicators is not used
  EARLY_ADDITION,       // the first addition to the output register is in layer 19
  WRONG_SET,            // in one product, one set differs from that of the table by one element
  TREE_NOT_UNCOMPUTED,  // the first tree is not uncomputed
  GATE_NOT_UNCOMPUTED   // one gate of the first stage is not uncomputed
};

typedef struct {
  const char *name;
  int P, blocks;  // P and P'
  int r;          // 0 stands for the least value that the lemma allows
  int rows;       // CONSECUTIVE or SCATTERED
  int second;     // the layer of the second addition to the output register
  int per_group, seed, fault;
} Case;

static const Case cases[] = {
    // Small tables.
    {"one-group", 1, 1, 0, CONSECUTIVE, FIRST, EVERY_ADDRESS, 1, NO_FAULT},
    {"one-class", 4, 4, 0, SCATTERED, LAST, EVERY_GROUP, 2, NO_FAULT},
    {"incomplete-class", 3, 7, 0, SCATTERED, USED, EVERY_GROUP, 3, NO_FAULT},
    {"incomplete-squares", 37, 19, 0, SCATTERED, FIRST, EVERY_GROUP, 4, NO_FAULT},
    // The greatest values of P and of P'.
    {"all-rows", 2048, 1, 0, CONSECUTIVE, FIRST, SAMPLE, 5, NO_FAULT},
    {"all-blocks", 1, 512, 0, SCATTERED, LAST, EVERY_GROUP, 6, NO_FAULT},
    // Fewer copies than the lemma requires, so that steps take several layers. In the second case they take more
    // than 153 + 60 layers, which is the exceptional case.
    {"few-copies", 9, 27, 4, SCATTERED, FIRST, EVERY_GROUP, 15, NO_FAULT},
    {"one-copy", 37, 19, 1, SCATTERED, FIRST, SAMPLE, 9, NO_FAULT},
    // Circuits with an inserted fault, which the checks must detect.
    {"fault-extra-copy", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, EXTRA_COPY},
    {"fault-fewer-copies", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, FEWER_COPIES},
    {"fault-early-addition", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, EARLY_ADDITION},
    {"fault-wrong-set", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, WRONG_SET},
    {"fault-tree-not-uncomputed", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, TREE_NOT_UNCOMPUTED},
    {"fault-gate-not-uncomputed", 3, 7, 0, SCATTERED, USED, SAMPLE, 3, GATE_NOT_UNCOMPUTED},
    // The tables of the parameter sets, with the second addition in a layer that the simulation of a query uses.
    {"level1", 164, 59, 0, CONSECUTIVE, 449, SAMPLE, 31, NO_FAULT},
    {"level3", 263, 100, 0, CONSECUTIVE, 355, SAMPLE, 32, NO_FAULT},
    {"level5", 416, 168, 0, CONSECUTIVE, 449, SAMPLE, 33, NO_FAULT},
};

static Case test;
static int groups, M, r;  // groups: P P', the number of groups that are not empty
static int added;         // the number of consecutive classes whose ancillas u' one tree adds

// The number of times that each check has failed.
static struct {
  Count bound, used_twice, output_use, output_value, not_restored;
} errors;

// Prints a count and checks it against the limit, unless the limit is 0.
static void show(const char *text, Count n, Count limit) {
  printf("%s %lld", text, n);
  if (limit) printf(" %s %lld", n <= limit ? "<=" : ">", limit);
  if (limit && n > limit) errors.bound++;
}

static void stop(const char *message) {
  fprintf(stderr, "%s\n", message);
  exit(2);
}

static void *allocated(void *p) {
  if (!p) stop("out of memory");
  return p;
}

static int max(int x, int y) { return x > y ? x : y; }

// ---------- The table ----------

// An input has the row number in bits 0 to 19, the block number in bits 20 to 28 and the control bit in bit 29.
#define CONTROL_SET (1u << 29)
static int upper[2048];          // the P values of the upper 11 bits of the row numbers
static uint32_t *group_address;  // the first address of each group; group g of class c has the index CL c + g

// Output number n of the generator SplitMix64. The table uses n < 2^38, and all other choices use greater n.
static inline uint64_t pseudorandom(uint64_t n) {
  uint64_t x = (((uint64_t)test.seed << 40) + n) * 0x9e3779b97f4a7c15u;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9u;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebu;
  return x ^ (x >> 31);
}

static Word random_word(void) {
  static uint64_t n = (uint64_t)1 << 38;
  return pseudorandom(n++);
}

// The bits at position chi of the 32 blocks whose addresses agree with the given one except in the last five bits.
static inline uint32_t table(uint32_t address, int chi) { return pseudorandom((uint64_t)(address / 32) * W + chi); }

static int in_table(uint32_t address) {
  for (int j = 0; j < test.P; j++)
    if (upper[j] == (int)(address / 512 % 2048)) return (int)(address >> 20) < test.blocks;
  return 0;
}

static void choose_rows(void) {
  for (int x = 0, n = 0; n < test.P; x++)
    if (test.rows != SCATTERED || x == 2047 || (int)(random_word() % (2047 - x)) < test.P - 1 - n) upper[n++] = x;
  group_address = allocated(calloc(groups, sizeof *group_address));
  for (int j = 0; j < groups; j++)
    group_address[j] = (uint32_t)((upper[j / test.blocks] << 9) | ((j % test.blocks) << 20));
}

// ---------- Qubits and lists of gates ----------

// The qubits are numbered: first the output register, then the input, lowest bit first, then the ancillas.
typedef uint32_t Qubit;

enum {
  OUTPUT = 0,
  INPUT = W,
  IOTA = INPUT,
  TAU = IOTA + 4,
  I0 = TAU + 1,
  I1 = I0 + 2,
  UPPER = I1 + 2,
  BLOCK = UPPER + 11,
  CONTROL = BLOCK + 9,
  ANCILLAS
};

static Qubit qubits = ANCILLAS;

// Gates on registers of n consecutive qubits. A CNOT gate has the control x, a Toffoli gate the controls x and y.
enum { NOT, CNOT, TOFFOLI, HADAMARD };

typedef struct {
  int kind, n;
  Qubit x, y, target;
} Gates;

typedef struct {
  Gates *item;
  size_t n, room;
} GateList;

static void append(GateList *list, Gates g) {
  if (list->n == list->room) {
    list->room = 2 * list->room + 64;
    list->item = allocated(realloc(list->item, list->room * sizeof g));
  }
  list->item[list->n++] = g;
}

// ---------- The first stage (paragraph "Indicators" of the proof) ----------

static GateList stage[STAGE + 1];  // the gates of each layer

// The results, as the first qubit of each copy: the indicators a_g and the sums a_{g-1} + a_g (CL M qubits), and
// the bits d of the family with the number 4 beta + i (2^16 qubits).
static Qubit indicator[COPIES], sum[COPIES], d[8][512];

// Counts for the current part of the first stage and for all finished parts.
static struct {
  Count gates, ancillas;
  int first_layer, last_layer;
} part, all_parts;

// Prints the counts of the current part, checks them against the given bounds and starts the next part.
static void end_part(const char *name, Count gates, Count ancillas, int layers) {
  printf("  %s:", name);
  show(" gates", part.gates, gates);
  show(", ancillas", part.ancillas, ancillas);
  show(", layers", part.gates ? part.last_layer - part.first_layer + 1 : 0, layers);
  printf("\n");
  all_parts.gates += part.gates;
  all_parts.ancillas += part.ancillas;
  all_parts.last_layer = max(all_parts.last_layer, part.last_layer);
  memset(&part, 0, sizeof part);
}

// Returns the first of n consecutive new ancillas.
static Qubit new_ancillas(int n) {
  part.ancillas += n;
  qubits += n;
  return qubits - n;
}

// Adds n gates to a layer of the first stage.
static void put(int layer, int kind, int n, Qubit x, Qubit y, Qubit target) {
  if (layer > STAGE) stop("the first stage has too many layers");
  append(&stage[layer], (Gates){kind, n, x, y, target});
  if (!part.gates || layer < part.first_layer) part.first_layer = layer;
  part.last_layer = max(part.last_layer, layer);
  part.gates += n;
}

static void put_cnot(int layer, int n, Qubit x, Qubit target) { put(layer, CNOT, n, x, 0, target); }

// Extends a register of n qubits to m copies, including the original, by fan-out trees that start after the given
// layer. Returns their last layer.
static int fan_out(int layer, int n, Qubit original, int m, Qubit *copy) {
  copy[0] = original;
  for (int have = 1; have < m; have *= 2) {
    layer++;
    for (int j = have; j < 2 * have && j < m; j++) {
      copy[j] = new_ancillas(n);
      put_cnot(layer, n, copy[j - have], copy[j]);
    }
  }
  return layer;
}

// A list of n qubits, which are available after the given layer.
typedef struct {
  int n, layer;
  Qubit *qubit;
} List;

static List new_list(int n, int layer) { return (List){n, layer, allocated(calloc(n, sizeof(Qubit)))}; }

enum { PRODUCTS = 1, SUMS = 2 };  // the number of gates for a pair

// Computes all products or all sums of a qubit of a and a qubit of b in consecutive ancillas, and checks the numbers
// of gates and ancillas. The result for qubit x of a and qubit y of b has the index x + a.n * y.
static List all_pairs(List a, List b, int operation) {
  static Qubit copy_a[512][128], copy_b[2048][32];  // a has at most 2^9 qubits and b at most 2^11
  Count gates = part.gates, ancillas = part.ancillas, ab = a.n * b.n;
  int start = max(a.layer, b.layer), end_a = start, end_b = start;
  for (int x = 0; x < a.n; x++) end_a = fan_out(start, 1, a.qubit[x], CEIL(b.n, 16), copy_a[x]);
  for (int y = 0; y < b.n; y++) end_b = fan_out(start, 1, b.qubit[y], CEIL(a.n, 16), copy_b[y]);
  start = max(end_a, end_b);

  int side = a.n <= 16 && b.n <= 16 ? max(a.n, b.n) : 16;
  List result = new_list(a.n * b.n, start + operation * side);
  for (int y = 0; y < b.n; y++)
    for (int x = 0; x < a.n; x++) {
      Qubit p = copy_a[x][y / 16], q = copy_b[y][x / 16], target = new_ancillas(1);
      int layer = start + 1 + operation * ((x + y) % side);
      if (operation == PRODUCTS) {
        put(layer, TOFFOLI, 1, p, q, target);
      } else {
        put_cnot(layer, 1, p, target);
        put_cnot(layer + 1, 1, q, target);
      }
      result.qubit[x + a.n * y] = target;
    }

  Count limit = 9 * ab / 8 + a.n + b.n;
  if (part.gates - gates > limit + (operation == SUMS ? ab : 0) || part.ancillas - ancillas > limit) errors.bound++;
  return result;
}

// Applies all_pairs to neighbouring lists, level by level, until one list remains.
static List combine(List *list, int n, int operation) {
  for (; n > 1; n = CEIL(n, 2))
    for (int j = 0; j < n; j += 2) list[j / 2] = j + 1 < n ? all_pairs(list[j], list[j + 1], operation) : list[j];
  return list[0];
}

// Computes the complement and a copy of each of n consecutive qubits in the two layers after the given one.
static void complements_and_copies(int layer, int n, Qubit x, List *list) {
  for (int j = 0; j < n; j++) {
    list[j] = new_list(2, layer + 2);
    list[j].qubit[0] = new_ancillas(1);
    list[j].qubit[1] = new_ancillas(1);
    put(layer + 1, NOT, 1, 0, 0, list[j].qubit[0]);
    put_cnot(layer + 1, 1, x + j, list[j].qubit[1]);
    put_cnot(layer + 2, 1, x + j, list[j].qubit[0]);
  }
}

// The indicators a_g of the lemma, in consecutive qubits.
static List block_indicators(void) {
  List list[11];
  complements_and_copies(0, 11, UPPER, list);
  List all_rows = combine(list, 11, PRODUCTS);
  complements_and_copies(0, 9, BLOCK, list);
  list[9] = new_list(1, 0);  // the control bit is a tenth bit, without its complement
  list[9].qubit[0] = CONTROL;
  List all_blocks = combine(list, 10, PRODUCTS);
  end_part("indicators of rows and blocks", 4500 - 1, 0, 2 + 2 + 4 + 16 + 20);

  // Only the P and P' indicators that occur in the table are multiplied.
  List rows = new_list(test.P, all_rows.layer), blocks = new_list(test.blocks, all_blocks.layer);
  for (int j = 0; j < rows.n; j++) rows.qubit[j] = all_rows.qubit[upper[j]];
  for (int j = 0; j < blocks.n; j++) blocks.qubit[j] = all_blocks.qubit[j];
  List products = all_pairs(blocks, rows, PRODUCTS);
  new_ancillas(CL * M - groups);  // the indicators of the empty groups, directly after the others
  end_part("indicators of groups", 0, 0, 7 + 16);
  return products;
}

// The indicators a_g and the sums a_{g-1} + a_g, with eight copies each.
static void build_group_indicators(void) {
  List products = block_indicators();
  Qubit a = products.qubit[0], s = new_ancillas(CL * M);
  put_cnot(products.layer + 1, CL * M, a, s);
  for (int c = 0; c < M; c++)
    for (int g = 0; g < CL; g++) put_cnot(products.layer + 2, 1, a + CL * c + (g + CL - 1) % CL, s + CL * c + g);
  fan_out(products.layer + 2, CL * M, a, COPIES, indicator);
  fan_out(products.layer + 2, CL * M, s, COPIES, sum);
  if (test.fault == FEWER_COPIES) sum[COPIES - 1] = sum[0];
  end_part("their sums and copies", 0, 0, 5);
}

// The bits d of the eight families, with r copies each.
static void build_families(void) {
  List list[16], i_tau[2];  // i_tau[beta]: the indicators of (i_beta, tau), with the index i_beta + 4 tau
  Qubit tau[2];
  int layer = fan_out(0, 1, TAU, 2, tau);
  complements_and_copies(layer, 4, IOTA, list);
  List iota = combine(list, 4, PRODUCTS);
  for (int beta = 0; beta < 2; beta++) {
    complements_and_copies(layer, 2, beta ? I1 : I0, list);
    complements_and_copies(layer, 1, tau[beta], list + 2);
    i_tau[beta] = combine(list, 3, PRODUCTS);
  }
  List factor = new_list(8, i_tau[0].layer);  // [i_beta = i] [tau = beta]
  Qubit first_term[8];                        // [i_beta = i] [tau != beta]
  for (int beta = 0; beta < 2; beta++)
    for (int i = 0; i < 4; i++) {
      factor.qubit[4 * beta + i] = i_tau[beta].qubit[i + 4 * beta];
      first_term[4 * beta + i] = i_tau[beta].qubit[i + 4 * (1 - beta)];
    }
  List terms = all_pairs(iota, factor, PRODUCTS);
  end_part("terms of the bits d", 300 - 1, 0, 9 + 16);

  // For one value of iota, the two subsets give 0 and one term. For the value 0 the first term is added to both.
  List family[8];
  for (int f = 0; f < 8; f++) {
    for (int x = 0; x < 16; x++) {
      list[x] = new_list(2, terms.layer + 2);
      list[x].qubit[0] = new_ancillas(1);
      list[x].qubit[1] = terms.qubit[x + 16 * f];
    }
    put_cnot(terms.layer + 1, 1, first_term[f], list[0].qubit[0]);
    put_cnot(terms.layer + 2, 1, first_term[f], list[0].qubit[1]);
    family[f] = combine(list, 16, SUMS);
  }
  end_part("eight families", 8 * (22 * SETS / 10), 8 * (12 * SETS / 10), 2 + 4 + 8 + 32 + 36);

  int copies = test.fault == EXTRA_COPY ? r + 1 : r;
  for (int f = 0; f < 8; f++) fan_out(family[f].layer, SETS, family[f].qubit[0], copies, d[f]);
  end_part("their r copies", 0, 0, 9);
}

// ---------- Execution of gates ----------

static Word *value;     // the value of each qubit in BATCH basis states
static uint64_t *used;  // one bit for each qubit: whether the current layer has used it

// Counts for one execution of the circuit.
static struct {
  Count gates[4];                 // of each kind
  int layer;                      // the current layer
  int first_output, last_output;  // the first and the last layer with a gate on the output register
  int last_other;                 // the last layer with another gate
  int second_sum;                 // the layer after which the second, final sum of the u' is available
  int step_layers, longest_step;  // the layers of all steps, and the most in one step
  int occurrences;                // the most occurrences of a set in a family in one step
} run;

static void next_layer(void) {
  run.layer++;
  memset(used, 0, CEIL(qubits, 64) * sizeof *used);
}

static inline int is_used(Qubit q) { return (used[q / 64] >> (q % 64)) & 1; }

static inline void use(Qubit q) {
  if (is_used(q)) errors.used_twice++;
  used[q / 64] |= (uint64_t)1 << (q % 64);
}

static inline Word use_as_control(Qubit q) {
  use(q);
  if (q < INPUT) errors.output_use++;
  return value[q];
}

static void use_output(int kind) {
  if (kind != CNOT || (run.layer != 20 && run.layer != test.second)) errors.output_use++;
  if (!run.first_output) run.first_output = run.layer;
  run.last_output = run.layer;
}

// Applies one gate in the current layer. Every gate of the circuit is counted and checked here. Hadamard gates act
// only in layer 1, on ancillas in the state |0>, and are simulated by random bits.
static inline void gate(int kind, Qubit x, Qubit y, Qubit target) {
  Word change = kind == HADAMARD ? random_word() : ~(Word)0;
  if (kind == CNOT || kind == TOFFOLI) change &= use_as_control(x);
  if (kind == TOFFOLI) change &= use_as_control(y);
  use(target);
  value[target] ^= change;
  run.gates[kind]++;
  if (target < INPUT)
    use_output(kind);
  else
    run.last_other = run.layer;
}

static void apply(GateList list) {
  for (size_t j = 0; j < list.n; j++) {
    Gates g = list.item[j];
    for (int k = 0; k < g.n; k++) gate(g.kind, g.x + k, g.y + k, g.target + k);
  }
}

// ---------- Reading the table (paragraphs "Reading the table" and "Depth" of the proof) ----------

// The ancillas u and u' of class c and position chi. They are the last 2 w M qubits, and those of the positions
// chi, chi + 17, chi + 34, ... are consecutive.
static Qubit first_u;

static inline Qubit u(int c, int chi) { return first_u + (chi % 17 * M + c) * (W / 17) + chi / 17; }

static inline Qubit u_prime(int c, int chi) { return u(c, chi) + W * M; }

// Level j < 16 of the trees that add the ancillas u' of all classes, or of all classes with one block number, to
// those of the first. Returns 0 if it is empty.
static int tree_level(int j) {
  for (int first = 0; first < M; first += added)
    for (int c = first + (1 << j); c < first + added; c += 2 << j)
      for (int chi = 0; chi < W; chi++) gate(CNOT, u_prime(c, chi), 0, u_prime(c - (1 << j), chi));
  return (1 << j) < added;
}

static void add_to_output(void) {
  for (int chi = 0; chi < W; chi++) gate(CNOT, u_prime(0, chi), 0, OUTPUT + chi);
}

static uint16_t occurrences[8][SETS];  // of each set in each family in the current step
static int most_occurrences;           // their maximum
static GateList waiting;               // the products of the current step that have no layer yet

// The copies of a bit d are used cyclically.
static inline Qubit next_copy(int family, uint32_t set) {
  int n = occurrences[family][set]++;
  if (n == most_occurrences) most_occurrences++;
  Qubit q = d[family][n < r ? n : n % r] + set;
  PREFETCH(value + q);
  return q;
}

// Goes through n products, applies those whose factors are free in the current layer and lets the others wait.
// Repeated in the following layers, this puts each product into the first layer in which both factors are free.
static void place_products(const Gates *product, size_t n) {
  for (size_t j = 0; j < n; j++) {
    if (is_used(product[j].x) || is_used(product[j].y))
      append(&waiting, product[j]);
    else
      gate(TOFFOLI, product[j].x, product[j].y, product[j].target);
  }
}

// The next two functions treat gate number n <= 17 CL of class c at the 64 positions chi = start + 17 j.
// If 17 divides n, this gate adds the product of u with an indicator, or with a sum of two indicators, to u'.
static void add_to_u_prime(int c, int start, unsigned n) {
  for (unsigned j = 0; j < W / 17; j++) {
    unsigned g = (j + n / 17) % CL, copy = j / CL;
    Qubit factor = n == 0 ? indicator[copy] + g : n < 17 * CL ? sum[copy] + g : indicator[copy] + (g + CL - 1) % CL;
    gate(TOFFOLI, factor + CL * c, u(c, start) + j, u_prime(c, start) + j);
  }
}

// Otherwise it adds one of the 16 products of f_g to u. For an empty group the step has no gate.
static void add_to_u(int c, int start, unsigned n) {
  unsigned i0 = (n % 17 - 1) % 4, i1 = (n % 17 - 1) / 4, count = 0;
  Qubit target = u(c, start);
  Gates product[W / 17];
  for (unsigned j = 0; j < W / 17; j++) {
    int group = CL * c + (j + n / 17) % CL, chi = start + 17 * j;
    if (group >= groups) continue;
    uint32_t sets = table(group_address[group] | (i1 << 7) | (i0 << 5), chi);
    if (test.fault == WRONG_SET && group == 0 && chi == 0 && n == 1) sets ^= 1;
    product[count++] = (Gates){TOFFOLI, 1, next_copy(i0, sets % SETS), next_copy(4 + i1, sets / SETS), target + j};
  }
  place_products(product, count);
}

// Executes step s and checks that it takes at most 2 X_s + 1 layers.
static void step(int s) {
  int before = run.layer;
  memset(occurrences, 0, sizeof occurrences);
  most_occurrences = 0;
  next_layer();
  for (int start = max(0, s - 17 * CL); start < 17 && start <= s; start++)
    for (int c = 0; c < M; c++) {
      if ((s - start) % 17 == 0)
        add_to_u_prime(c, start, s - start);
      else
        add_to_u(c, start, s - start);
    }
  while (waiting.n) {
    GateList rest = waiting;
    waiting = (GateList){NULL, 0, 0};
    next_layer();
    place_products(rest.item, rest.n);
    free(rest.item);
  }
  int layers = run.layer - before, X = max(0, CEIL(most_occurrences, r) - 1);
  if (layers > 2 * X + 1) errors.bound++;
  run.step_layers += layers;
  run.longest_step = max(run.longest_step, layers);
  run.occurrences = max(run.occurrences, most_occurrences);
}

// Executes the first stage with the first addition, the steps, and the uncomputation of the first stage with the
// second addition. Returns 0 in the exceptional case.
static int execute(void) {
  memset(&run, 0, sizeof run);
  for (int j = 1; j <= STAGE; j++) {
    next_layer();
    apply(stage[j]);
    if (j == 1)
      for (Qubit q = first_u; q < qubits; q++) gate(HADAMARD, 0, 0, q);
    if (2 <= j && j <= 17) tree_level(j - 2);
    if (j == (test.fault == EARLY_ADDITION ? 19 : 20)) add_to_output();
    if (21 <= j && j <= 36 && test.fault != TREE_NOT_UNCOMPUTED) tree_level(36 - j);
  }

  for (int s = 0; s < STEPS; s++) step(s);
  if (run.step_layers > STEPS + 60) return 0;

  run.second_sum = run.layer;
  for (int j = 1; j <= STAGE || run.layer < test.second; j++) {
    next_layer();
    if (j <= STAGE) {
      GateList list = stage[STAGE + 1 - j];
      if (test.fault == GATE_NOT_UNCOMPUTED && j == STAGE) list.n--;
      apply(list);
    }
    if (j <= 16 && tree_level(j - 1)) run.second_sum = run.layer;
    if (run.layer == test.second) add_to_output();
  }
  return 1;
}

// ---------- Inputs and results ----------

static struct {
  Count inside, outside, control_0;
} tested;

// Input number j: first the addresses for each group, then five addresses at the boundaries, then random inputs.
static uint32_t choose_input(int j) {
  int listed = test.per_group * groups;
  if (j < listed && test.per_group == EVERY_ADDRESS) return CONTROL_SET | group_address[j / 512] | j % 512;
  if (j < listed) return CONTROL_SET | group_address[j] | random_word() % 512;

  uint32_t last = group_address[groups - 1] | 511, row_bits = (1 << 20) - 1;
  switch (j - listed) {
    case 0:
      return CONTROL_SET | group_address[0];  // the first address of the table
    case 1:
      return CONTROL_SET | last;  // its last address
    case 2:
      return CONTROL_SET | (last & ~row_bits) | ((last + 1) & row_bits);  // the next row number
    case 3:
      return CONTROL_SET | (last + (1 << 20));  // the next block number
    case 4:
      return CONTROL_SET | (CONTROL_SET - 1);  // the greatest address
  }
  uint32_t x = random_word(), inside = group_address[random_word() % groups] | x % 512;
  switch (j % 8) {
    case 0:
      return inside;  // the control bit is 0
    case 1:
      return CONTROL_SET | (inside ^ (512u << (x / 512 % 20)));  // one of the upper 20 address bits is changed
    case 2:
      return x % (2 * CONTROL_SET);  // a uniform input
    default:
      return CONTROL_SET | inside;
  }
}

// Executes the circuit on BATCH inputs and compares the result with the table. Returns 0 in the exceptional case.
static int test_inputs(int first) {
  Word expected[ANCILLAS] = {0};
  memset(value, 0, qubits * sizeof *value);
  for (int chi = 0; chi < W; chi++) expected[OUTPUT + chi] = value[OUTPUT + chi] = random_word();
  for (int j = 0; j < BATCH; j++) {
    uint32_t input = choose_input(first + j), address = input % CONTROL_SET;
    for (int k = 0; k < 30; k++) expected[INPUT + k] = value[INPUT + k] |= (Word)((input >> k) & 1) << j;
    if (!(input & CONTROL_SET)) {
      tested.control_0++;
    } else if (!in_table(address)) {
      tested.outside++;
    } else {
      tested.inside++;
      for (int chi = 0; chi < W; chi++)
        expected[OUTPUT + chi] ^= (Word)((table(address, chi) >> (address % 32)) & 1) << j;
    }
  }
  if (!execute()) return 0;
  for (Qubit q = OUTPUT; q < INPUT; q++) errors.output_value += value[q] != expected[q];
  for (Qubit q = INPUT; q < ANCILLAS; q++) errors.not_restored += value[q] != expected[q];
  for (Qubit q = ANCILLAS; q < first_u; q++) errors.not_restored += value[q] != 0;
  return 1;
}

static void show_circuit(void) {
  Count wM = (Count)W * M, gates = run.gates[NOT] + run.gates[CNOT] + run.gates[TOFFOLI] + run.gates[HADAMARD];
  Count h_plus = (17 * CL + 7) * wM + (16LL * r + 20) * SETS, n_anc = 22 * wM / 10 + (8LL * r + 2) * SETS;
  show("  reading the table: gates", gates - 2 * all_parts.gates, (2 + 3 + 17 * CL + 1) * wM);
  show(", second sum after layer", run.second_sum, FIRST - 1);
  show(", uncomputation ends in layer", run.last_other, LAST);
  printf("\n  additions to the output register: layers %d and %d\n", run.first_output, run.last_output);
  show("  whole circuit: gates", gates, h_plus - (1 << 15));
  show(", ancillas", qubits - ANCILLAS, n_anc);
  show(", layers", max(run.last_other, run.last_output), LAST);
  printf("\n  gates: NOT %lld, CNOT %lld, Toffoli %lld, Hadamard %lld\n", run.gates[NOT], run.gates[CNOT],
         run.gates[TOFFOLI], run.gates[HADAMARD]);
  printf("  inputs: %lld in the table, %lld outside, %lld with the control bit 0\n", tested.inside, tested.outside,
         tested.control_0);
}

int main(int argc, char **argv) {
  for (size_t j = 0; j < sizeof cases / sizeof *cases; j++) {
    if (argc == 1) printf("%s\n", cases[j].name);
    if (argc == 2 && !strcmp(argv[1], cases[j].name)) test = cases[j];
  }
  if (argc == 1) return 0;
  if (argc > 2) test = (Case){"table", atoi(argv[1]), atoi(argv[2]), 0, SCATTERED, FIRST, SAMPLE, 0, NO_FAULT};
  if (argc > 3) test.r = atoi(argv[3]);
  if (argc > 4) test.seed = atoi(argv[4]);
  if (test.P < 1 || test.P > 2048 || test.blocks < 1 || test.blocks > 512 || test.r < 0 || test.r > 512)
    stop("usage: circuit [NAME | P P' [r [seed]]] with 1 <= P <= 2048, 1 <= P' <= 512 and r <= 512");

  groups = test.P * test.blocks;
  M = CEIL(groups, CL);
  added = M;
  double mu = M / 256.0;
  int least_r = M / 256 + 1;
  while (least_r * log(least_r / mu) - least_r + mu < 30) least_r++;
  r = test.r ? test.r : least_r;
  if (r > 512) stop("the table is too large: the least r exceeds 512");
  printf("%s: P = %d, P' = %d, M = %d, r = %d (least value in the lemma: %d), empty groups %d\n", test.name, test.P,
         test.blocks, M, r, least_r, CL * M - groups);

  choose_rows();
  build_group_indicators();
  build_families();
  show("  first stage: gates", all_parts.gates, 146LL * M + (80LL * r + 96) * SETS / 10 + (1 << 13));
  show(", ancillas", all_parts.ancillas, 130LL * M + (80LL * r + 16) * SETS / 10 + (1 << 13));
  show(", layers", all_parts.last_layer, STAGE);
  first_u = new_ancillas(2 * W * M);
  value = allocated(calloc(qubits, sizeof *value));
  used = allocated(calloc(CEIL(qubits, 64), sizeof *used));

  int built = 1;
  for (int j = 0; built && j < test.per_group * groups + BATCH; j += BATCH) built = test_inputs(j);
  printf("\n  steps: layers %d, in one step at most %d, occurrences of a set at most %d\n", run.step_layers,
         run.longest_step, run.occurrences);
  if (built) show_circuit();

  printf(
      "  errors: bounds %lld, qubits used twice %lld, use of the output register %lld, its value %lld, "
      "qubits not restored %lld\n",
      errors.bound, errors.used_twice, errors.output_use, errors.output_value, errors.not_restored);
  int failed = errors.bound || errors.used_twice || errors.output_use || errors.output_value || errors.not_restored;
  int as_expected = test.fault ? failed : !failed && (built || r < least_r);
  printf("  %s\n\n", !as_expected ? "FAILED" : failed ? "fault detected" : built ? "passed" : "exceptional case");
  return !as_expected;
}
