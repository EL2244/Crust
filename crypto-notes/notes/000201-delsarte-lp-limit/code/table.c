// The curve R* and the classical bounds, in interval arithmetic.
// Build and run: cc -O1 -ffp-contract=off table.c -lm && ./a.out
// The certified part uses only IEEE + - * / and sqrt, widened outward, and its own logarithm.
#include <math.h>
#include <stdio.h>

// ---- Intervals ----

typedef struct { double lo, hi; } I;

static inline double min(double a, double b) { return a < b ? a : b; }
static inline double max(double a, double b) { return a > b ? a : b; }
static inline I num(double x) { return (I){x, x}; }
static inline I widen(double lo, double hi) {
    return (I){lo - fabs(lo) * 0x1p-51 - 1e-140, hi + fabs(hi) * 0x1p-51 + 1e-140};
}
static inline I add(I a, I b) { return widen(a.lo + b.lo, a.hi + b.hi); }
static inline I sub(I a, I b) { return widen(a.lo - b.hi, a.hi - b.lo); }
static inline I mul(I a, I b) {
    double p = a.lo * b.lo, q = a.lo * b.hi, r = a.hi * b.lo, s = a.hi * b.hi;
    return widen(min(min(p, q), min(r, s)), max(max(p, q), max(r, s)));
}
static inline I quot(I a, I b) { return mul(a, widen(1 / b.hi, 1 / b.lo)); }  // b > 0
static I root(I a) { return widen(sqrt(max(a.lo, 0)), sqrt(max(a.hi, 0))); }
static I one_minus(I a) { return sub(num(1), a); }
static I half(I a) { return mul(num(.5), a); }
static I twice(I a) { return mul(num(2), a); }

static I ln2;

// ln((1 + y) / (1 - y)) for |y| <= 0.34. The rest of the series, divided by y^37, lies in [0, 1].
static I log_ratio(I y) {
    I s = {0, 1};
    for (int n = 17; n >= 0; n--) s = add(quot(num(1), num(2 * n + 1)), mul(s, mul(y, y)));
    return twice(mul(s, y));
}

static I ln(double x) {
    int e;
    I m = num(frexp(x, &e));
    return add(mul(num(e), ln2), log_ratio(quot(sub(m, num(1)), add(m, num(1)))));
}

static I entropy_at(double x) {
    if (x <= 0) return num(0);
    I y = one_minus(num(x)), ln_y = {ln(y.lo).lo, ln(y.hi).hi};
    return quot(sub(num(0), add(mul(num(x), ln(x)), mul(y, ln_y))), ln2);
}

static I entropy(I x) {
    I a = entropy_at(x.lo), b = entropy_at(x.hi);
    return (I){min(a.lo, b.lo), x.lo <= .5 && .5 <= x.hi ? 1 : max(a.hi, b.hi)};
}

// ---- The curve ----
// Let c_n = (binom(2n, n) / 4^n)^2, d_0 = 2 ln 2 and d_n = d_(n-1) - 1 / (n (2n - 1)). Then
//   K(x) - E(x)     = (pi / 2) sum c_n 2n / (2n - 1) x^2n,
//   K(sqrt(1 - x^2)) = sum c_n (d_n - ln x) x^2n.
// Multiplying these and integrating term by term gives 2 R(k) ln 2 = plain(k) - with_log(k) ln k.

#define TERMS 7000
static I alpha[TERMS + 1], b_over_k[TERMS + 1], plain[TERMS + 1], with_log[TERMS + 1];

static void make_series(void) {
    static I c[TERMS + 1], cd[TERMS + 1], k_minus_e[TERMS + 1];
    I d = twice(ln2);
    c[0] = num(1), cd[0] = d, b_over_k[0] = num(.5);
    for (int n = 1; n <= TERMS; n++) {
        I ratio = quot(num(2 * n - 1), num(2 * n));
        k_minus_e[n] = mul(c[n - 1], ratio);
        c[n] = mul(k_minus_e[n], ratio);
        d = sub(d, quot(num(1), num(n * (2.0 * n - 1))));
        cd[n] = mul(c[n], d);
        b_over_k[n] = quot(c[n], num(2 * n + 2));
        alpha[n] = quot(c[n], num(4 * n - 2));
    }
    for (int m = 1; m <= TERMS; m++) {
        I u = num(0), v = num(0);
        for (int n = 1; n <= m; n++) {
            u = add(u, mul(k_minus_e[n], c[m - n]));
            v = add(v, mul(k_minus_e[n], cd[m - n]));
        }
        with_log[m] = quot(u, num(2 * m));
        plain[m] = quot(add(v, with_log[m]), num(2 * m));
    }
}

// Sums a series in k^2. All coefficients lie in [0, 2], which bounds the tail.
static I series(const I *a, double k) {
    I x = mul(num(k), num(k)), s = {0, quot(num(2), one_minus(x)).hi};
    for (int m = min(TERMS, 20 + 45 / (1 - k * k)); m >= 0; m--) s = add(a[m], mul(s, x));
    return s;
}

static I rate(double k) { return quot(sub(series(plain, k), mul(ln(k), series(with_log, k))), twice(ln2)); }

// alpha(k) on the branch of high rates, and b = 1 - 2 beta(k) on the other. Both increase with k.
static I position(int high, double k) { return high ? series(alpha, k) : mul(num(k), series(b_over_k, k)); }

// R*(delta), by bisection on k. Very near 1/2 - 1/pi the series are too slow, and the result is [0, 1].
static I curve(I delta) {
    int high = delta.hi < .18169;
    I target = high ? delta : one_minus(twice(delta));
    double k[2];
    for (int upper = 0; upper < 2; upper++) {
        double a = 1e-4, b = .9995;
        for (int i = 0; i < 46; i++) {
            double mid = (a + b) / 2;
            I v = position(high, mid);
            if (upper ? v.lo <= target.hi : v.hi < target.lo) a = mid; else b = mid;
        }
        k[upper] = upper ? b : a;
    }
    if (!(position(high, k[0]).hi < target.lo && position(high, k[1]).lo > target.hi)) return (I){0, 1};
    I r = {rate(k[0]).lo, rate(k[1]).hi};
    return high ? one_minus(r) : r;
}

// ---- The classical bounds ----

static I deviation(I delta) { return root(mul(delta, one_minus(delta))); }
static I gilbert_varshamov(I delta) { return one_minus(entropy(delta)); }
static I mrrw1(I delta) { return entropy(sub(num(.5), deviation(delta))); }
static I samorodnitsky(I delta) { return half(add(mrrw1(delta), gilbert_varshamov(delta))); }
static I navon_samorodnitsky(I delta) { return half(entropy(one_minus(twice(deviation(delta))))); }

// The second MRRW bound is the minimum of this function over 0 <= v <= 1 - 2 delta.
static I g(I x) { return entropy(half(one_minus(root(one_minus(x))))); }
static I objective(I delta, I v) {
    I square = mul(v, v);
    return sub(add(num(1), g(square)), g(add(square, mul(twice(delta), add(v, num(1))))));
}

static int objective_exceeds(I delta, double a, double b, double level, int depth) {
    if (objective(delta, (I){a, b}).lo > level) return 1;
    double mid = (a + b) / 2;
    return depth <= 32 && objective_exceeds(delta, a, mid, level, depth + 1)
                       && objective_exceeds(delta, mid, b, level, depth + 1);
}

// Proves, by subdivision, that the second MRRW bound exceeds the level.
static int mrrw2_exceeds(I delta, double level) {
    return objective_exceeds(delta, 0, one_minus(twice(delta)).hi, level, 0);
}

// An upper bound on the second MRRW bound, from a search on finer and finer grids.
static double mrrw2_upper(I delta) {
    double end = one_minus(twice(delta)).lo, a = 0, b = end, best = 2, at = 0;
    for (int round = 0; round < 6; round++) {
        double step = (b - a) / 60;
        for (int i = 0; i <= 60; i++) {
            double v = min(a + i * step, end), value = objective(delta, num(v)).hi;
            if (value < best) best = value, at = v;
        }
        a = max(0, at - step), b = min(end, at + step);
    }
    return min(best, mrrw1(delta).hi);
}

// ---- Output ----

// Prints seven decimals, followed by a question mark if the interval is too wide for them.
static void show(I x) { printf(" %.7f%c", x.lo, x.hi - x.lo < 1e-8 ? ' ' : '?'); }

static void row(I delta, I r) {
    double upper = ceil(mrrw2_upper(delta) * 1e7) / 1e7, lower = upper - 2e-6;
    show(delta), show(gilbert_varshamov(delta)), show(samorodnitsky(delta));
    show(navon_samorodnitsky(delta)), show(r);
    printf(" [%.7f, %.7f]%s\n", lower, upper, mrrw2_exceeds(delta, lower) ? "" : "?");
}

int main(void) {
    ln2 = log_ratio(quot(num(1), num(3)));
    make_series();

    puts(" delta      GV         Sam01      NS05       R*         second MRRW bound");
    for (int i = 5; i <= 45; i += 5) {
        // The value R* = 1/2 at 1/2 - 1/pi is taken from the paper.
        if (i == 20) row(sub(num(.5), quot(num(1), widen(M_PI, M_PI))), num(.5));
        I delta = quot(num(i), num(100));
        row(delta, curve(delta));
    }

    int failures = 0;
    for (int i = 2; i <= 48; i++) {
        I delta = quot(num(i), num(100)), r = curve(delta);
        failures += !(samorodnitsky(delta).hi < r.lo && navon_samorodnitsky(delta).hi < r.lo
                      && mrrw2_exceeds(delta, r.hi));
    }
    printf("\nSam01, NS05 < R* < second MRRW bound at 0.02, 0.03, ..., 0.48: %s\n", failures ? "FAILED" : "certified");

    double largest = 0, at = 0;
    printf("\nScan of 0.003, 0.004, ..., 0.497, skipping");
    for (int i = 3; i <= 497; i++) {
        I delta = quot(num(i), num(1000)), r = curve(delta);
        double gap = mrrw2_upper(delta) - r.lo;
        if (r.hi - r.lo > 1e-4) printf(" %.3f", delta.lo);
        else if (gap > largest) largest = gap, at = delta.lo;
    }
    printf("\nLargest gap found below the second MRRW bound: %.5f, at %.3f\n", largest, at);
    return failures != 0;
}
