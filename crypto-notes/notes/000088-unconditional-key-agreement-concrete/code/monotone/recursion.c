/* Density evolution for one monotone rule; the input is written by check_rules.py.
 *
 * Prints a lower bound, in units of 2^-56, on the probability that a vertex has a type
 * that is not extreme and three edges of sign +1. All real numbers are non-negative and
 * are stored as integer multiples of 2^-56, and every operation is exact or rounds down.
 *
 * Values of the field are integer multiples z h of the step h. The types -81, -79, ..., 81
 * are numbered from 0, and so are the possible values of each message.
 */
#include <stdio.h>
#include <stdlib.h>
#include "convolution.h"

enum { LEVELS = 64, TYPES = 82, MAX_DEPTH = 20, MAX_TOP = 160, MAX_Z = 80, FAR = MAX_Z + MAX_REACH };
#define SMALL (1 << 12) /* terms below 2^-44 are omitted */

static int depth, top;         /* R, and the number of the largest value of the last message */
static int inner;              /* for |z| > inner only the extreme types are kept */
static int reach;              /* neighbors with |z_i - centre(z)| > reach are omitted */
static int64_t b1, b2, cutoff; /* b_1 and b_2 in millionths */
static int table[MAX_DEPTH + 1][TYPES][SIDE - 1];
static u64 type_mass[2 * FAR + 1][TYPES], vertex_weight[MAX_Z + 1];
static u64 child_weight[MAX_REACH + 1], sum_weight[MAX_REACH + 1], sum_decay[64], edge_decay[64];

/* Lower bounds on P_t(m, m' | z, z_0), for z >= 0 and without the extreme types.
 * An entry holds m LEVELS + m' in its low 16 bits and the mass, in units of 2^-47, above. */
typedef struct { int length; u64 *entry; } list;
static list current[MAX_Z + 1][2 * MAX_Z + 1], next[MAX_Z + 1][2 * MAX_Z + 1];

static u64 law[MAX_TOP * LEVELS], plane[AREA];

static inline u64 mul(u64 a, u64 b) { return (u128)a * b >> 56; }
static int centre(int z) { return b1 * z / (1000000 + b2); }
static int pairs(int t) { return (t < depth ? LEVELS : top + 1) * LEVELS; }

/* exp(-k n^2), given decay[i] <= exp(-k 2^i). */
static u64 gauss(int64_t n, const u64 *decay) {
    assert(llabs(n) < 1LL << 31);
    u64 result = 1ULL << 56;
    for (u64 e = n * n; e; e /= 2, decay++)
        if (e & 1) result = mul(result, *decay);
    return result;
}

/* The factor of kappa(z_1, z_2 | z, z_0) that depends on z_0, for z_1 + z_2 = 2 centre(z) + d. */
static u64 sum_factor(int z, int z0, int d) {
    int64_t n = 500000LL * (2 * centre(z) + d) - b1 * z + b2 * z0;
    return llabs(n) > cutoff ? 0 : gauss(n, sum_decay);
}

/* law[m LEVELS + m'] = the lower bound on P_t(m, m' | z, z_0), for all types. */
static void load_law(int t, int z, int z0) {
    int n = pairs(t);
    memset(law, 0, n * sizeof *law);
    law[0] = type_mass[z + FAR][0];
    law[n - 1] = type_mass[z + FAR][TYPES - 1];
    if (abs(z) > inner) return;
    list l = current[abs(z)][(z < 0 ? -z0 : z0) + MAX_Z];
    for (int i = 0; i < l.length; i++) {
        int k = l.entry[i] & 0xffff;
        law[z < 0 ? n - 1 - k : k] += l.entry[i] >> 16 << 9;
    }
}

static list compress(const u64 *mass, int n) {
    list l = {0, NULL};
    for (int k = 0; k < n; k++) l.length += mass[k] >= SMALL;
    l.entry = malloc((l.length + 1) * sizeof *l.entry);
    assert(l.entry);
    for (int k = 0, i = 0; k < n; k++)
        if (mass[k] >= SMALL) l.entry[i++] = mass[k] >> 9 << 16 | k;
    return l;
}

/* The input of the convolution is in units of 2^-42, so its output is in units of 2^-84. */
static inline u64 weigh(u64 mass, int d) { return mul(mass, child_weight[abs(d)]) >> 14; }

static void load_sums(int d, int both) {
    u64 weight = (u128)sum_weight[abs(d)] * prime[0] >> 28;
    get_plane(d, plane, both);
    for (int i = 0; i < AREA; i++) plane[i] = mul(plane[i], weight);
}

/* Computes P_t( . | z, z_0) for all z_0 from P_{t-1}. */
static void update(int t, int z) {
    static u64 total[2 * MAX_Z + 1][MAX_TOP * LEVELS], run_mass[AREA * TYPES];
    static int run_start[AREA + 1], run_pair[AREA * TYPES], pair[MAX_TOP * LEVELS];
    const u64 *q = type_mass[z + FAR];
    int n = pairs(t), runs = 0;
    for (int z0 = -inner; z0 <= inner; z0++) memset(total[z0 + MAX_Z], 0, n * sizeof(u64));
    if (t == 0) {
        for (int z0 = -inner; z0 <= inner; z0++)
            for (int j = 1; j < TYPES - 1; j++) total[z0 + MAX_Z][table[0][j][0] * (LEVELS + 1)] += q[j];
    } else {
        /* For each pair (a, b) of sums, merge the consecutive types that give the same messages. */
        for (int i = 0; i < AREA; run_start[++i] = runs) {
            int a = i / SIDE, b = i % SIDE;
            for (int j = 1; j < TYPES - 1 && a < SIDE - 1 && b < SIDE - 1; j++) {
                if (!q[j]) continue;
                int k = table[t][j][a] * LEVELS + table[t - 1][j][b];
                if (runs == run_start[i] || run_pair[runs - 1] != k) run_pair[runs] = k, run_mass[runs++] = 0;
                run_mass[runs - 1] += q[j];
            }
        }
        memset(plane, 0, sizeof plane);
        for (int d = -reach; d <= reach; d++) {
            load_law(t - 1, centre(z) + d, z);
            for (int a = 0; a < LEVELS; a++)
                for (int b = 0; b < LEVELS; b++) plane[a * SIDE + b] = weigh(law[a * LEVELS + b], d);
            put_plane(d, plane, 1);
        }
        square_planes(reach);
        for (int d = -reach; d <= reach; d++) {
            u64 g[2 * MAX_Z + 1], needed = 0;
            for (int z0 = -inner; z0 <= inner; z0++) needed |= g[z0 + MAX_Z] = sum_factor(z, z0, d);
            if (!needed) continue;
            load_sums(d, 1);
            memset(law, 0, n * sizeof *law);
            for (int i = 0; i < AREA; i++)
                if (plane[i] >= SMALL)
                    for (int r = run_start[i]; r < run_start[i + 1]; r++)
                        law[run_pair[r]] += mul(plane[i], run_mass[r]);
            int length = 0;
            for (int k = 0; k < n; k++)
                if (law[k] >= SMALL) pair[length++] = k;
            for (int p = MAX_Z - inner; p <= MAX_Z + inner; p++)
                if (g[p])
                    for (int i = 0; i < length; i++) total[p][pair[i]] += mul(law[pair[i]], g[p]);
        }
    }
    for (int p = MAX_Z - inner; p <= MAX_Z + inner; p++) next[z][p] = compress(total[p], n);
}

/* The terms of the final sum with f_v = z h and first <= T < first + SIDE. Here T is
 * table[R][type][0] plus the numbers of the three messages of round R - 1 that enter v.
 * If one of these has the number b, then v answers along that edge with the number T - b. */
static u64 final_terms(int z, int first) {
    static u32 positive[2 * MAX_REACH + 1][AREA / 2], others[AREA / 2]; /* in units of 2^-31 */
    u64 shift_mass[MAX_TOP] = {0}, result = 0;
    for (int j = 1; j < TYPES - 1; j++) shift_mass[table[depth][j][0]] += type_mass[z + FAR][j];
    for (int d = -reach; d <= reach; d++) {
        load_law(depth, centre(z) + d, z);
        for (int k = top * LEVELS - 1; k >= 0; k--) law[k] += law[k + LEVELS]; /* upper tails in m */
        for (int i = 0; i < AREA / 2; i++) {
            int b = i / SIDE, T = first + i % SIDE, tie = top - (T - b);
            u64 mass = 0 < tie && tie < top ? (law[tie * LEVELS + b] + law[(tie + 1) * LEVELS + b]) / 2 : 0;
            positive[d + MAX_REACH][i] = mass >> 25;
            plane[i] = weigh(mass, d);
        }
        put_plane(d, plane, 0);
    }
    square_planes(reach);
    for (int d = -reach; d <= reach; d++) {
        load_sums(d, 0);
        memset(others, 0, sizeof others);
        for (int shift = 0; shift < MAX_TOP; shift++)
            for (int i = 0; shift_mass[shift] && i < AREA / 2; i++) {
                int b = i / SIDE, T = first + i % SIDE, rest = T - shift - b;
                if (0 <= rest && rest < SIDE)
                    others[i] += mul(plane[rest * SIDE + T - first], shift_mass[shift]) >> 25;
            }
        for (int d0 = -reach; d0 <= reach; d0++) {
            int z0 = centre(z) + d0;
            u64 g = sum_factor(z, z0, d), sum = 0;
            if (!g) continue;
            for (int i = 0; i < AREA / 2; i++) sum += (u64)positive[d0 + MAX_REACH][i] * others[i];
            result += mul(mul(sum >> 6, g), gauss((1000000 + b2) * z0 - b1 * z, edge_decay));
        }
    }
    return mul(result, vertex_weight[abs(z)]);
}

static u64 number(void) {
    unsigned long long x;
    if (scanf("%llu", &x) != 1) exit(1);
    return x;
}

int main(void) {
    depth = number(), top = number(), inner = number(), reach = number();
    b1 = number(), b2 = number(), cutoff = number();
    assert(1 <= depth && depth <= MAX_DEPTH && top < MAX_TOP && inner <= MAX_Z && reach <= MAX_REACH);
    assert(0 <= top && 0 <= inner && 0 <= reach);
    for (int t = 0; t <= depth; t++)
        for (int j = 0; j < TYPES; j++)
            for (int s = 0; s < SIDE - 1; s++) table[t][j][s] = number();
    for (int z = -inner - reach; z <= inner + reach; z++)
        for (int j = 0; j < TYPES; j++) type_mass[z + FAR][j] = number();
    for (int z = 0; z <= inner; z++) vertex_weight[z] = number();
    for (int d = 0; d <= reach; d++) child_weight[d] = number(), sum_weight[d] = number();
    for (int i = 0; i < 64; i++) sum_decay[i] = number(), edge_decay[i] = number();

    /* The convolved entries of plane d add up to at most weigh(1, d), since they bound
     * probabilities of disjoint events. By Cauchy-Schwarz, the result is at most 'bound'. */
    u128 bound = 0;
    for (int d = -reach; d <= reach; d++) bound += (u128)weigh(1ULL << 56, d) * weigh(1ULL << 56, d);
    assert(bound < (u128)prime[0] * prime[1] * prime[2]);

    prepare_roots();
    for (int t = 0; t <= depth; t++) {
        for (int z = 0; z <= inner; z++) update(t, z);
        for (int z = 0; z <= inner; z++)
            for (int p = 0; p <= 2 * MAX_Z; p++) free(current[z][p].entry);
        memcpy(current, next, sizeof current);
        fprintf(stderr, "round %d of %d\n", t, depth);
    }
    u64 result = 0;
    for (int z = -inner; z <= inner; z++)
        for (int first = 0; first < top + LEVELS; first += SIDE) result += final_terms(z, first);
    printf("%llu\n", (unsigned long long)result);
    return 0;
}
