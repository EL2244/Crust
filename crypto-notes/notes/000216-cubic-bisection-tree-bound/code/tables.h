/* The tables that check.py passes to sums.c and clusters.c.
 *
 * The integer x stands for the grid point x * delta, and arrays are indexed from
 * the smallest value.  An integer n "at scale 2^s" stands for n / 2^s. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_X 192   /* values on arcs range over -MAX_X..MAX_X */
#define BAND 21     /* number of values of phi_tau that we keep */
#define POINTS (2 * MAX_X + 1)
#define PAIRS (4 * MAX_X + 1)
#define MESSAGES 11 /* the index m stands for the message m - 5 */
#define LABELS 4    /* the indices 0, 1, 2, 3 stand for -2, -1, 1, 2 */
#define MAX_TYPES 16

typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;

/* Lower bounds for the following numbers. */
static u64 label[6 * MAX_X + 1][LABELS]; /* lambda_l(s), scale 2^63 */
static int first[PAIRS];
static u64 noise[PAIRS][BAND]; /* kappa^2 delta phi_tau(first[z] + i - beta z), scale 2^63 */

static int min(int a, int b) { return a < b ? a : b; }
static int max(int a, int b) { return a > b ? a : b; }

/* Multiplies by a factor at scale 2^63. */
static u64 times(u64 value, u64 factor) { return (u128)value * factor >> 63; }

static void add_multiple(u64 *restrict sum, u32 factor, const u32 *restrict terms, int from, int to) {
    for (int i = from; i <= to; i++)
        sum[i] += (u64)factor * terms[i];
}

static int64_t read_number(void) {
    int64_t value;
    if (scanf("%" SCNd64, &value) != 1) exit(2);
    return value;
}

/* A number from 0 to bound - 1. */
static int read_index(int bound) {
    int64_t value = read_number();
    if (value < 0 || value >= bound) exit(2);
    return value;
}

static void read_tables(void) {
    if (read_number() != MAX_X || read_number() != BAND) exit(2);
    for (int s = 0; s <= 6 * MAX_X; s++)
        for (int l = 0; l < LABELS; l++)
            label[s][l] = read_number();
    for (int z = 0; z < PAIRS; z++) {
        first[z] = read_number();
        for (int i = 0; i < BAND; i++)
            noise[z][i] = read_number();
    }
}
