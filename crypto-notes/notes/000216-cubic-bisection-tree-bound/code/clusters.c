/* Sums for the probabilities of stars and pairs (Appendix A of the paper).
 *
 * Reads the files that sums.c wrote for eta = 1 and eta = -1, and carries out the
 * instructions that patterns.py generates.  Only integers are used.  Apart from
 * the exact subtraction in start(), every operation adds, multiplies, rounds down
 * or omits non-negative numbers, so an overflow could only lower a result. */
#include "tables.h"

#define MAX_S 320 /* we keep |x' + x'' + y| <= MAX_S */
#define MAX_TABLES 32
#define MAX_TERMS 1024
enum { END, VERTEX, EDGE };

typedef u32 Table[MAX_TYPES][POINTS][POINTS]; /* [type][x][y]: delta D(x, y), scale 2^35 */
typedef u32 Slice[MAX_TYPES][POINTS];         /* [type][x]: delta P(x, s - x), scale 2^35 */
/* This label and these sets of types of the two branches give this type. */
typedef struct { int label, left, right, type; } Term;

static Table tables[MAX_TABLES];
static int types[MAX_TABLES];

/* Table 0: the arc is stable, and its type is its message. */
static void start(char **names) {
    static u32 tails[2][POINTS][POINTS][MESSAGES];
    for (int i = 0; i < 2; i++) {
        FILE *file = fopen(names[i], "rb");
        if (!file || fread(tails[i], sizeof tails[i], 1, file) != 1) exit(2);
        fclose(file);
    }
    types[0] = MESSAGES;
    for (int x = 0; x < POINTS; x++) {
        int64_t density = read_number(); /* an UPPER bound for delta phi(x) */
        for (int y = 0; y < POINTS; y++)
            for (int m = 0; m < MESSAGES; m++) {
                int64_t both = -density + tails[0][x][y][m]
                               + tails[1][POINTS - 1 - x][POINTS - 1 - y][MESSAGES - 1 - m];
                tables[0][m][x][y] = both > 0 ? both : 0;
            }
    }
}

/* From D to P, for one value of s. */
static void compute_slice(int table, int s, Slice slice) {
    memset(slice, 0, sizeof(Slice));
    for (int x = 0; x < POINTS; x++) {
        int z = s - (x - MAX_X) + 2 * MAX_X;
        if (z < 0 || z >= PAIRS) continue;
        int y = first[z] + MAX_X;
        for (int t = 0; t < types[table]; t++) {
            u64 sum = 0;
            for (int i = max(0, -y); i < min(BAND, POINTS - y); i++)
                sum += (noise[z][i] >> 31) * tables[table][t][x][y + i];
            slice[t][x] = sum >> 32;
        }
    }
}

static void add_types(Slice slice, int set, u32 sum[POINTS]) {
    for (int t = 0; t < MAX_TYPES; t++)
        if (set >> t & 1)
            for (int x = 0; x < POINTS; x++)
                sum[x] += slice[t][x];
}

/* Adds a multiple of the sum for one vertex to a table. */
static void vertex(void) {
    static Term terms[MAX_TERMS];
    static u64 result[MAX_TYPES][POINTS][POINTS]; /* [type][y][x], scale 2^70 */
    int target = read_index(MAX_TABLES), left = read_index(target), right = read_index(target);
    u32 multiple = read_number();
    int count = read_index(MAX_TERMS + 1);
    for (Term *term = terms; term < terms + count; term++) {
        term->label = read_index(LABELS);
        term->left = read_number();
        term->right = read_number();
        term->type = read_index(MAX_TYPES);
        types[target] = max(types[target], term->type + 1);
    }
    memset(result, 0, sizeof result);
    for (int s = -MAX_S; s <= MAX_S; s++) {
        Slice left_slice, right_slice;
        int sliced = 0;
        int z_from = max(0, s + MAX_X); /* the range of z = x' + x'' in which |y| <= MAX_X */
        int z_to = min(PAIRS - 1, s + 3 * MAX_X);
        u64 inner[MAX_TYPES][PAIRS] = {{0}};
        for (const Term *term = terms; term < terms + count; term++) {
            u64 lambda = label[s + 3 * MAX_X][term->label];
            if (!(lambda >> 40)) continue; /* omit very small terms */
            if (!sliced++) {
                compute_slice(left, s, left_slice);
                compute_slice(right, s, right_slice);
            }
            u32 a[POINTS] = {0}, b[POINTS] = {0};
            u64 convolution[PAIRS] = {0};
            add_types(left_slice, term->left, a);
            add_types(right_slice, term->right, b);
            for (int x = 0; x < POINTS; x++)
                if (a[x])
                    add_multiple(convolution + x, a[x], b, max(0, z_from - x), min(POINTS - 1, z_to - x));
            for (int z = z_from; z <= z_to; z++)
                inner[term->type][z] += times(convolution[z], lambda);
        }
        for (int t = 0; t < types[target]; t++)
            for (int z = z_from; z <= z_to; z++) {
                if (!inner[t][z]) continue;
                int x = first[z] + MAX_X, y = s - (z - 2 * MAX_X) + MAX_X;
                for (int i = max(0, -x); i < min(BAND, POINTS - x); i++)
                    result[t][y][x + i] += times(inner[t][z], noise[z][i]);
            }
    }
    for (int t = 0; t < types[target]; t++)
        for (int x = 0; x < POINTS; x++)
            for (int y = 0; y < POINTS; y++)
                tables[target][t][x][y] += multiple * (u32)(result[t][y][x] >> 35);
}

/* Prints the sum for an edge over a list of pairs of types, at scale 2^62. */
static void edge(void) {
    int left = read_index(MAX_TABLES), right = read_index(MAX_TABLES);
    u128 sum = 0;
    for (int count = read_number(); count > 0; count--) {
        int t = read_index(MAX_TYPES), u = read_index(MAX_TYPES);
        for (int x = 0; x < POINTS; x++)
            for (int y = 0; y < POINTS; y++)
                sum += (u64)tables[left][t][x][y] * tables[right][u][y][x];
    }
    printf("%" PRIu64 "\n", (u64)(sum >> 8));
}

int main(int argc, char **argv) {
    if (argc != 3) exit(2);
    read_tables();
    start(argv + 1);
    for (int instruction; (instruction = read_number()) != END;)
        instruction == VERTEX ? vertex() : edge();
    return 0;
}
