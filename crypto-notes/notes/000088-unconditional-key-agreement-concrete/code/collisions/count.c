/* An upper bound on the sum of 2^-(rho_2(e) + rho_3(e) + rho_4(e)) over the non-zero e in K.
 *
 * Vectors of K and linear forms on K are words of 64 bits.  The levels 0, 1, 2 stand for
 * k = 2, 3, 4.  For each level the input lists functionals, and for each functional the
 * linear equations in e which say that it vanishes on the polynomials Omega'_w(e).
 * The output is an integer, the bound multiplied by 2^40 and rounded up.
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t word;
typedef unsigned __int128 wide;

enum { LEVELS = 3, MAX_FUNCTIONALS = 30, MAX_ROWS = 120, SCALE = 74 };
enum { LG_BATCH = 5, BATCH = 1 << LG_BATCH }; /* matrices that are reduced together */

static int functionals[LEVELS], rows[LEVELS], effort;
static word equations[LEVELS][MAX_FUNCTIONALS][MAX_ROWS];
static wide total; /* in units of 2^-SCALE */

static void require(int condition)
{
    if (!condition) {
        fputs("FAILED\n", stderr);
        exit(1);
    }
}

/* Gaussian elimination: min(x, x ^ y) clears in x the leading bit of y. */
static void ranks(int n, word matrix[][BATCH], word rank[BATCH])
{
    _Alignas(64) word reduced[MAX_ROWS][BATCH];
    for (int l = 0; l < BATCH; l++)
        rank[l] = 0;
    for (int i = 0; i < n; i++) {
        word x[BATCH];
        for (int l = 0; l < BATCH; l++)
            x[l] = matrix[i][l];
        for (int j = 0; j < i; j++)
            for (int l = 0; l < BATCH; l++) {
                word y = x[l] ^ reduced[j][l];
                x[l] = y < x[l] ? y : x[l];
            }
        for (int l = 0; l < BATCH; l++) {
            reduced[i][l] = x[l];
            rank[l] += x[l] != 0;
        }
    }
}

/* A basis of the vectors in the span of basis[] that are annihilated by matrix number l,
 * whose bit i in each row refers to basis[i].  Returns the dimension. */
static int kernel(int n, word matrix[][BATCH], int l, const word *basis, int d, word *result)
{
    word row[MAX_ROWS], pivots = 0;
    for (int i = 0; i < n; i++)
        row[i] = matrix[i][l];
    for (int i = 0; i < n; i++) {
        word x = row[i], pivot = x & -x;
        if (!x)
            continue;
        pivots |= pivot;
        for (int j = i + 1; j < n; j++)
            row[j] ^= row[j] & pivot ? x : 0;
    }
    int size = 0;
    for (int c = 0; c < d; c++) {
        if (pivots >> c & 1)
            continue;
        word solution = (word)1 << c, vector = 0;
        for (int i = n - 1; i >= 0; i--)
            solution ^= __builtin_parityll(row[i] & solution) ? row[i] & -row[i] : 0;
        for (; solution; solution &= solution - 1)
            vector ^= basis[__builtin_ctzll(solution)];
        result[size++] = vector;
    }
    return size;
}

/* How many functionals to use.  Every choice gives a valid bound. */
static int choose(int level, int d, int weight)
{
    int excess = d - weight + effort;
    int used = level == 0 ? MAX_FUNCTIONALS : level == 1 ? excess / 3 - 1 : excess / 2;
    return used < LG_BATCH ? LG_BATCH : used > functionals[level] ? functionals[level] : used;
}

/* Adds to the total 2^-weight times an upper bound on the sum, over the non-zero e in the
 * span of basis[], of the product of the 2^-rho_k(e) for this and the later levels. */
static void bound(int level, const word *basis, int d, int weight)
{
    const int n = rows[level], used = choose(level, d, weight);
    word restricted[MAX_FUNCTIONALS][MAX_ROWS], rank[BATCH], count[65] = {0};
    _Alignas(64) word matrix[MAX_ROWS][BATCH];
    weight += used;

    for (int j = 0; j < used; j++)
        for (int i = 0; i < n; i++) {
            restricted[j][i] = 0;
            for (int c = 0; c < d; c++)
                restricted[j][i] |= (word)__builtin_parityll(equations[level][j][i] & basis[c]) << c;
        }

    /* A batch holds all sums of the first LG_BATCH functionals, plus one sum of the others. */
    for (int i = 0; i < n; i++) {
        matrix[i][0] = 0;
        for (int l = 1; l < BATCH; l++)
            matrix[i][l] = matrix[i][l & (l - 1)] ^ restricted[__builtin_ctz(l)][i];
    }
    for (word step = 0; step < (word)1 << (used - LG_BATCH); step++) {
        if (step) /* Gray code */
            for (int i = 0; i < n; i++)
                for (int l = 0; l < BATCH; l++)
                    matrix[i][l] ^= restricted[LG_BATCH + __builtin_ctzll(step)][i];
        ranks(n, matrix, rank);
        for (int l = 0; l < BATCH; l++) {
            const int size = d - (int)rank[l];
            if (level == LEVELS - 1) {
                count[size]++;
            } else if (size > 0) {
                word subspace[64];
                require(kernel(n, matrix, l, basis, d, subspace) == size);
                bound(level + 1, subspace, size, weight);
            }
        }
    }

    for (int size = 1; size <= d; size++)
        if (count[size]) {
            require(weight <= SCALE && size <= weight + 16 && total >> 100 == 0); /* no overflow */
            total += count[size] * (((wide)1 << size) - 1) << (SCALE - weight);
        }
}

int main(void)
{
    int d;
    word basis[64];
    require(scanf("%d %d", &d, &effort) == 2 && 0 < d && d <= 64);
    for (int level = 0; level < LEVELS; level++) {
        require(scanf("%d %d", &functionals[level], &rows[level]) == 2);
        require(LG_BATCH <= functionals[level] && functionals[level] <= MAX_FUNCTIONALS);
        require(0 < rows[level] && rows[level] <= MAX_ROWS);
        for (int j = 0; j < functionals[level]; j++)
            for (int i = 0; i < rows[level]; i++)
                require(scanf("%" SCNu64, &equations[level][j][i]) == 1);
    }
    for (int c = 0; c < d; c++)
        basis[c] = (word)1 << c;
    bound(0, basis, d, 0);
    require(total >> (SCALE + 20) == 0);
    printf("%" PRIu64 "\n", (word)(total >> (SCALE - 40)) + 1);
    return 0;
}
