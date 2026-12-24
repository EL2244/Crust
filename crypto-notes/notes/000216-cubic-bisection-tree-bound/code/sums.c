/* Sums over the grid for the local rule (Section 7 of the paper).
 *
 * Reads its tables from check.py and prints lower bounds for the sums that
 * check.py needs.  Only integers are used.  Every operation is exact, rounds a
 * non-negative number down, or omits non-negative terms.
 *
 * The table J_k(x, y; l, a, b) of the paper is only needed summed over all
 * (l, a, b) of one "type"; check.py defines the types.  One round is also written
 * to the file that is named on the command line, for use by clusters.c. */
#include "tables.h"

#define MAX_S 82 /* for the labels -1, 1 we keep |x' + x'' + y| <= MAX_S */
#define SUMS (2 * MAX_S + 1)

typedef struct { int count; int of[LABELS][MESSAGES][MESSAGES]; } Types;

/* A lower bound for delta phi(x), scale 2^35. */
static u32 density[POINTS];
/* p[s][m][x] = delta p_k(x, s - x; m), scale 2^35; the sum over m is density[x]. */
static u32 p[SUMS][MESSAGES][POINTS];
/* inner[z][s][type]: sum of lambda_l(s) p p over x' + x'' = z and l = -1, 1, scale 2^70. */
static u64 inner[PAIRS][SUMS][MAX_TYPES];
/* outer[x][y][i]: delta J_k(x, y) for l = -2 (i = 0) and l = 2 (i = 1), scale 2^70. */
static u64 outer[POINTS][POINTS][2];
/* last[x][y][type]: delta J_k(x, y) in the last round, scale 2^70. */
static u64 last[POINTS][POINTS][MAX_TYPES];

static void read_types(Types *types) {
    types->count = read_index(MAX_TYPES + 1);
    for (int l = 0; l < LABELS; l++)
        for (int a = 0; a < MESSAGES; a++)
            for (int b = 0; b < MESSAGES; b++)
                types->of[l][a][b] = read_index(types->count);
}

/* The labels -2 and 2 ignore the messages, so their terms are the same in all rounds. */
static void compute_outer(void) {
    u64 convolution[PAIRS] = {0};
    for (int x = 0; x < POINTS; x++)
        add_multiple(convolution + x, density[x], density, 0, POINTS - 1);
    for (int z = 0; z < PAIRS; z++)
        for (int i = 0; i < BAND; i++) {
            int x = first[z] + i + MAX_X;
            if (x < 0 || x >= POINTS) continue;
            u64 weight = times(convolution[z], noise[z][i]);
            for (int y = 0; y < POINTS; y++) {
                outer[x][y][0] += times(weight, label[z + y][0]);
                outer[x][y][1] += times(weight, label[z + y][3]);
            }
        }
}

/* Fills inner[.][s] from p[s].  The types are symmetric in a and b. */
static void compute_inner(int s, const Types *types) {
    const u64 *lambda = label[s - MAX_S + 3 * MAX_X];
    int z_from = s - MAX_S + MAX_X; /* the range of z in which |y| <= MAX_X */
    int z_to = z_from + 2 * MAX_X;
    u64 by_type[2][MAX_TYPES][POINTS] = {{{0}}};
    for (int b = 0; b < MESSAGES; b++) {
        int from = 0;
        int to = POINTS - 1;
        while (from <= to && !p[s][b][from]) from++;
        while (from <= to && !p[s][b][to]) to--;
        for (int a = 0; a <= b; a++) {
            u64 convolution[PAIRS] = {0};
            for (int x = 0; x < POINTS; x++)
                if (p[s][a][x])
                    add_multiple(convolution + x, p[s][a][x] * (a < b ? 2 : 1), p[s][b],
                                 max(from, z_from - x), min(to, z_to - x));
            for (int l = 1; l <= 2; l++) {
                u64 *sum = by_type[l - 1][types->of[l][a][b]];
                for (int i = 0; i < POINTS; i++)
                    sum[i] += convolution[z_from + i];
            }
        }
    }
    for (int i = 0; i < POINTS; i++)
        for (int t = 0; t < types->count; t++)
            inner[z_from + i][s][t] = times(by_type[0][t][i], lambda[1]) + times(by_type[1][t][i], lambda[2]);
}

/* row[y][type] = a lower bound for delta J_k(x, y; type), scale 2^70. */
static void compute_row(int x, const Types *types, u64 row[POINTS][MAX_TYPES]) {
    memset(row, 0, POINTS * sizeof row[0]);
    for (int y = 0; y < POINTS; y++) {
        row[y][types->of[0][0][0]] += outer[x][y][0];
        row[y][types->of[3][0][0]] += outer[x][y][1];
    }
    for (int z = 0; z < PAIRS; z++) {
        int i = x - MAX_X - first[z];
        if (i < 0 || i >= BAND) continue;
        u64 weight = noise[z][i];
        for (int s = 0; s < SUMS; s++) {
            int y = (s - MAX_S) - (z - 2 * MAX_X) + MAX_X;
            if (y < 0 || y >= POINTS) continue;
            for (int t = 0; t < types->count; t++)
                row[y][t] += times(inner[z][s][t], weight);
        }
    }
}

/* Sets p[.][.][x] to p_(k+1), from a row of J_k whose types are the outgoing messages. */
static void update(int x, u64 row[POINTS][MAX_TYPES]) {
    for (int s = 0; s < SUMS; s++) {
        int z = (s - MAX_S) - (x - MAX_X) + 2 * MAX_X;
        int y = first[z] + MAX_X;
        int from = max(0, -y);
        int to = min(BAND - 1, POINTS - 1 - y);
        u64 tail = 0;     /* the mass on the messages >= m, rounded down */
        u32 assigned = 0; /* the mass on the messages > m */
        for (int m = MESSAGES - 1; m > 0; m--) {
            for (int i = from; i <= to; i++)
                tail += times(row[y + i][m], noise[z][i]);
            u32 total = min(tail >> 35, density[x]);
            assert(total >= assigned);
            p[s][m][x] = total - assigned;
            assigned = total;
        }
        p[s][0][x] = density[x] - assigned;
    }
}

/* Writes the sums of a row of J_k over the outgoing messages >= m, at scale 2^35. */
static void write_tails(FILE *file, u64 row[POINTS][MAX_TYPES]) {
    u32 tails[POINTS][MESSAGES];
    for (int y = 0; y < POINTS; y++) {
        u64 tail = 0;
        for (int m = MESSAGES - 1; m >= 0; m--) {
            tail += row[y][m];
            tails[y][m] = tail >> 35;
        }
    }
    if (fwrite(tails, sizeof tails, 1, file) != 1) exit(2);
}

int main(int argc, char **argv) {
    static Types round_types, last_types;
    static u64 row[POINTS][MAX_TYPES];
    static u128 joint[MAX_TYPES][MAX_TYPES];
    FILE *file = argc == 2 ? fopen(argv[1], "wb") : NULL;
    if (!file) exit(2);
    read_tables();
    int rounds = read_number();
    int written_round = read_number();
    read_types(&round_types);
    read_types(&last_types);
    for (int x = 0; x < POINTS; x++)
        density[x] = read_number();

    compute_outer();
    for (int s = 0; s < SUMS; s++) /* p_0: all mass on the message -5 */
        memcpy(p[s][0], density, sizeof density);
    for (int k = 0; k < rounds; k++) {
        for (int s = 0; s < SUMS; s++)
            compute_inner(s, &round_types);
        for (int x = 0; x < POINTS; x++) {
            compute_row(x, &round_types, row);
            if (k + 1 == written_round) write_tails(file, row);
            update(x, row);
        }
    }
    if (fclose(file)) exit(2);

    /* joint[t][u] = delta^2 sum over x, y of J(x, y; t) J(y, x; u), printed at scale 2^62. */
    for (int s = 0; s < SUMS; s++)
        compute_inner(s, &last_types);
    for (int x = 0; x < POINTS; x++)
        compute_row(x, &last_types, last[x]);
    for (int x = 0; x < POINTS; x++)
        for (int y = 0; y < POINTS; y++)
            for (int t = 0; t < last_types.count; t++)
                for (int u = 0; u < last_types.count; u++)
                    joint[t][u] += (u128)last[x][y][t] * last[y][x][u] >> 64;
    for (int t = 0; t < last_types.count; t++)
        for (int u = 0; u < last_types.count; u++)
            printf("%" PRIu64 "\n", (u64)(joint[t][u] >> 14));
    return 0;
}
