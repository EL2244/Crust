#!/usr/bin/env python3
"""Numerical check of the inequalities in Sections 4 and 6 to 8, and of the sizes in Section 5.3.

All large quantities are handled through base-2 logarithms.  A floor or a ceiling
of a huge number is replaced by the bound on the unfavourable side.
Run:  python3 params.py      (exit status 0 if every check passes and the control fails)
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import count as count_from
from math import ceil, e, factorial, floor, log2, perm

LE = log2(e)
done, failed = Counter(), Counter()


def check(name, ok, where=None):
    done[name] += 1
    if not ok:
        failed[name] += 1
        if failed[name] == 1:
            print("FAILED:", name, where)


def lsum(*x):
    """log2 of the sum of the numbers 2^x."""
    m = max(x)
    return m + log2(sum(2.0 ** (v - m) for v in x))


def inv(lx):
    """Upper bound on 2^-lx that does not underflow."""
    return 2.0 ** -min(lx, 900)


def h0_of(eps):
    h0 = 0
    while Fr(6, 5) ** h0 * eps < Fr(7, 10):
        h0 += 1
    return h0


def admissible(eps, n):
    return eps * n >= 350 + 14 * log2(n) and h0_of(eps) <= eps * n / 20


def constants():
    check("4e^2/3.5^2 < 2.42", 4 * e**2 / 3.5**2 < 2.42)
    check("512*81*2.42^3.5 < 2^20", 512 * 81 * 2.42**3.5 < 2**20)
    check("512*81*2e^8 < 2^28", 512 * 81 * 2 * e**8 < 2**28)
    check("0.99/8 >= 0.12", Fr(99, 800) >= Fr(12, 100))
    check("4e^2 < 30", 4 * e**2 < 30)
    check("(5/6)^6 >= 1/3", Fr(5, 6) ** 6 >= Fr(1, 3))
    check("0.49/320 <= 1/650", Fr(49, 32000) <= Fr(1, 650))
    check("97/560", Fr(9, 8) - Fr(7, 16) - Fr(2, 7) - Fr(16, 70) == Fr(97, 560))
    check("n >= 689", admissible(Fr(7, 10), 689)
          and not any(admissible(Fr(7, 10), n) for n in range(2, 689)))
    for j in range(1, 2000):
        check("j(2e)^j <= 8^j", log2(j) + j * (1 + LE) <= 3 * j, j)
        check("r >= 3.5j", 1 <= ceil(j / 8) <= j and 8 * (j - ceil(j / 8) + 1) >= 7 * j, j)
        check("error delta", Fr(3, 2) + Fr(2 ** j, 8) <= 2 ** (j + 1), j)
    for r in range(1, 400):
        check("(2r)! >= (2r/e)^2r", log2(factorial(2 * r)) >= 2 * r * log2(2 * r / e), r)
    for R in (1, 2, 3, 10, 1000, 10**6):
        for x in (0.5, 0.3, 0.01):
            check("(1+x/R)^R - 1 <= 2x", (1 + x / R) ** R - 1 <= 2 * x, (R, x))
    # the planting lemma, exactly, for small tables
    for M in range(6, 61):
        for D in range(1, M // 6 + 1):
            for m in range(D + 1):
                for i in range(m + 1):
                    p = Fr(M - m, M) ** (M - i) / (M**i * perm(M + D - m, M - i))
                    check("planting", p * perm(M + D, M) * 3**m >= 1, (M, D, m, i))
    # parameters of Section 4, exactly
    for n in range(40, 400):
        for h in range(n // 20 + 1):
            N, V = 2**n, n * 4**h
            D = N // (V * (h + 1))
            check("Delta >= 1, N_t", D >= 1 and V * (h + 1) * D <= N, (n, h))
            check("vertices < 2V", n * (4 ** (h + 1) - 1) // 3 + 1 < 2 * V, (n, h))


def moment_ok(rho, n, lT, lR, lLam, lth, lj, gam, b_j, S_j):
    """Is the second moment in the inductive step at most 2^(-3 gamma j)?

    Computed from the bound for given rows with r >= rho j and j' = ceil(j/8), not from
    the simplified conditions.  Exponents are divided by j; b_j = b/j and S_j = S'/j.
    lLam and lth are upper bounds on log Lambda and log theta, lj a lower bound on log j.
    """
    k = 4                                # children of a vertex
    base = log2(4 * e**2 / rho**2) + lth
    if base > 0:
        return False
    terms = (rho * base,
             2 * k * LE - 0.99 * n * n / 8,
             2 * k * LE + 1 - b_j + (2 + lR) * inv(lj))
    total = 9 + 2 * lLam + k * log2(3) + max(terms) + S_j + (2 * lT + log2(3)) * inv(lj)
    return total <= -3 * gam


def step(tag, at, n, lT, lR, lLam, lth, lj, gam, b_j, S_j):
    """Hypotheses and estimates of the inductive step.  gam, lLam and b_j may be exact."""
    check(tag + "1 <= gamma <= n", 1 <= gam <= n, at)
    check(tag + "R <= N", 0 <= lR <= n, at)
    check(tag + "degree condition", -Fr(7, 2) * Fr(lth) >= 4 * gam + 20 + 2 * lLam, at)
    check(tag + "error condition", b_j >= 4 * gam + 28 + 2 * lLam, at)
    check(tag + "memory condition", gam >= S_j + n * n / 100 * inv(lj), at)
    check(tag + "log Lambda <= 1.5n", lLam <= 1.5 * n, at)
    check(tag + "2.42 theta <= 1", log2(2.42) + lth <= 0, at)
    check(tag + "6RT^2", log2(6) + lR + 2 * lT <= n * n / 100, at)
    a = [float(v) for v in (lT, lR, lLam, lth, lj, gam, b_j, S_j)]
    check(tag + "second moment, direct", moment_ok(3.5, n, *a), at)
    done["control"] += 1
    if not moment_ok(1.75, n, *a):       # the same schedule with half the exponent r
        failed["control"] += 1


def setting(eps, n, h):
    at = (float(eps), n, h)
    ln = Fr(log2(n))
    g, h0 = eps * n, h0_of(eps)
    h1, w, lV = h - h0, n * n, ln + 2 * h
    lT = g * h1 / 16
    # Section 6
    check("standing", n >= 689 and h <= Fr(n, 20) and lT <= g * g / 320 <= Fr(w, 650), at)
    check("shuffle", log2(n + 1) + 1.5 * (n + 1) + 4 * w * log2(5 / 6) <= -w, at)
    check("round keys < N", 1 + lV + log2(n + 1) + 3 + 2 * ln < n, at)
    check("round keys error", 2 * n + 1 - 2 * w <= -w, at)
    check("2V+1 <= N/2", lV + 2 <= n - 1, at)
    # Section 7
    check("4e^3 T^2 <= 2^(0.01w)", 2 + 3 * LE + 2 * w / 650 <= 0.01 * w, at)
    # Section 8
    check("7n+28 <= 0.12n^2", 7 * n + 28 <= 0.12 * w, at)
    check("R 2^-b <= 1/2", n + 1 <= w / 25, at)
    check("log V", lV <= g / 10 + ln, at)
    lD = lV + Fr(log2(h + 1))            # an integer j <= N 2^-lD is at most Delta
    check("log V(h+1)", lD <= g / 10 + 2 * ln <= 3 * g / 4, at)
    check("n^2 <= N^0.16", 2 * ln <= Fr(16, 100) * n, at)
    check("97g/560", Fr(97, 560) * g >= 59 + Fr(16, 7) * ln, at)
    gam = 1 + (g + lV) / 14
    check("gamma >= 2", gam >= 2, at)
    ts = range(h1) if h1 <= 60 else sorted({0, 1, 2, h1 // 3, h1 // 2, h1 - 2, h1 - 1})
    for t in ts:
        y = g - 5 * (h1 - t - 1)         # log(N/j) lies in [y - 1, y]
        check("long: range of y", 3 * g / 4 <= g - 5 * h <= y - 1 and y <= g, at)
        check("long: j <= Delta", y - 1 >= lD, at)
        for yy in (y - 1, y):
            check("long: displayed inequality",
                  Fr(3, 2) * yy >= Fr(7, 16) * g + Fr(2, 7) * g + Fr(16, 7) * lV + 59, at)
            step("long: ", at + (t,), n, lT, g / 16, yy + lV, g / 8 + 10 - yy,
                 n - y, gam, 32 * gam, 1)
    check("long: covers T", h1 * (g / 16 - 1) + (5 * h1 + n - g - 1) >= lT, at)
    for i in range(h0):
        gi = Fr(6, 5) ** i * g
        gn = Fr(6, 5) * gi
        check("short: j <= Delta", gn - 1 >= max(lD, 3 * g / 4), at)
        check("short: j >= N^0.16", n - gn >= Fr(16, 100) * n, at)
        check("short: 0.4 g_i", Fr(2, 5) * gi >= 24 + 2 * lV, at)
        check("short: 2^(0.2 g_i)", gi / 5 >= log2(2 * (32 + 3 * n)), at)
        step("short: ", at + (i,), n, lT, 0, gn + lV, -Fr(4, 5) * gi, n - gn, 1,
             2.0 ** min(float(gi / 5 - 1), 900), 0)
    gl = Fr(6, 5) ** h0 * g
    check("0.7n <= g_h0 < 0.84n", Fr(7, 10) * n <= gl < Fr(84, 100) * n, at)
    # the root; both sides are divided by N^(-0.4 n)
    b = 2.0 ** min(0.16 * n, 900)
    root = 2 + n * log2(3) + lsum(n * log2(30 / w), 2 * n * LE - 0.59 * w,
                                  2 * n * LE + 3 - b + 0.4 * w)
    check("root", root <= 0, at)
    check("advantage", lsum(log2(6) + w / 650 - w / 5, 2 + w / 650 - w / 2, n - w) <= -w / 6, at)


def least_n(eps):
    lo, hi = 1, 689
    while not admissible(eps, hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if admissible(eps, mid) else (mid, hi)
    return hi


def grid():
    tiny = Fr(1, 10**9)
    es = {Fr(a, 100) for a in (70, 69, 65, 60, 50, 40, 30, 20, 10, 5, 1)} | {Fr(1, 10**3), Fr(1, 10**5)}
    for i in range(0, 40, 3):            # both sides of each jump of h_0
        x = Fr(7, 10) / Fr(6, 5) ** i
        es |= {x, x - tiny}
    pairs = {(x, m) for x in es for n in [least_n(x)] for m in (n, n + 1, 2 * n, 30 * n)}
    for n in list(range(689, 760)) + [1000, 2000, 5000, 10**4, 10**5, 10**6]:
        x = Fr(ceil((350 + 14 * log2(n)) * 10**6), 10**6 * n)   # least eps for this n
        if x <= Fr(7, 10) and admissible(x, n):
            pairs.add((x, n))
    for x, n in sorted(pairs):
        lo, hi = h0_of(x), floor(x * n / 20)
        for h in sorted({lo, min(lo + 1, hi), min(lo + 2, hi), (lo + hi) // 2, max(hi - 1, lo), hi}):
            yield x, n, h


def corollary():
    for c in (1, 2, 3, 10):
        for eps in (Fr(7, 10), Fr(1, 2), Fr(1, 4), Fr(1, 10)):
            h0 = h0_of(eps)
            check("corollary (a)", eps * ceil(16 * c / eps) / 16 >= c)
            for extra in (0, Fr(1, 3), 5, 100):
                ln = 16 * c / eps + h0 + extra
                h = ceil(ln)
                check("corollary (b)", ln >= 22 and h - h0 >= 16 * c / eps and eps >= 16 / ln
                      and log2(eps) + ln / 2 >= 0 and 2 * h <= 2 + 2 * ln
                      and ln / 2 >= log2(max(20 * h, 350 + 14 * ln)), (c, eps, ln))
            for n in (10**4, 12345, 10**6):
                h = floor(eps * n / 20)
                check("corollary (c)",
                      eps * (h - h0) / 16 >= eps**2 * n / 320 - eps * (h0 + 1) / 16)


def sizes():
    """Where the bound N^(eps (h - h0)/16) first passes a square, at eps = 0.7 and h0 = 0.

    Returns the least admissible (n, h) at which it passes (4^h N)^2, and the least
    h = ceil(log n) at which it passes N^2, which needs n > 2^(h - 1).
    """
    eps = Fr(7, 10)
    n, h = next((n, h) for n in count_from(least_n(eps)) for h in range(floor(eps * n / 20) + 1)
                if eps * n * h / 16 > 2 * (2 * h + n))
    slow = next(h for h in count_from() if eps * h / 16 > 2)
    check("passes (4^h N)^2 first at n = 1400, h = 49", h0_of(eps) == 0 and (n, h) == (1400, 49))
    check("passes N^2 at h = ceil(log n) only for n > 2^45", slow - 1 == 45)
    return n, h, slow


constants()
corollary()
n_sq, h_sq, h_slow = sizes()
count = 0
for s in grid():
    setting(*s)
    count += 1
ctl, ctl_failed = done.pop("control"), failed.pop("control", 0)
print(f"{count} settings, {len(done)} inequalities, {sum(done.values())} checks, "
      f"{sum(failed.values())} failures")
print(f"control (half the exponent r, must fail): fails in {ctl_failed} of {ctl} steps")
print(f"eps = 0.7: the bound first passes (4^h N)^2 at N = 2^{n_sq}, h = {h_sq}")
print(f"eps = 0.7, h = ceil(log n): the bound passes N^2 only for n > 2^{h_slow - 1}")
sys.exit(0 if not failed and ctl_failed == ctl > 0 else 1)
