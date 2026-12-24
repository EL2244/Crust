#!/usr/bin/env python3
"""Proves that the paper's two explicit reductions are correct, in exact arithmetic.

Each is a function f(x) = sum N phi(lam x), where

    phi(x) = 1 - h((1+x)/2) = sum_{k>=1} x^(2k) / (2k (2k-1) ln 2).

We prove that f lies between two straight lines on [0, 1]. Averaging over
theta then bounds H(X) - H(Y) = n0 + copies * E f(theta) in terms of the
distance E|theta|. To prove an inequality we truncate the series, bound the
remainder, and subdivide [0, 1] until the polynomial has nonnegative
coefficients in the Bernstein basis of each piece.

Requires Python 3.9 or later and only the standard library.
"""
import sys
from fractions import Fraction as Q
from math import floor

TERMS = 300  # number of terms of the series that are kept
BITS = 200   # coefficients are rounded down to multiples of 2^-BITS

# ln 2 = sum_{k>=1} 1/(k 2^k), and the terms with k > 60 sum to less than 2^-60.
LN2_LOW = sum(Q(1, k * 2**k) for k in range(1, 61))
LN2_HIGH = LN2_LOW + Q(1, 2**60)

# "terms" lists the pairs (N, lam). A line (a, b) is a + b x.
REDUCTIONS = [
    dict(alpha="0.6", beta="0.4", copies=30, n0=-34,
         below=(Q("-0.94"), Q("3.54")), above=(0, Q("2.75")),
         terms=[(35, Q(1, 2)), (-4, Q(1))]),
    dict(alpha="0.51", beta="0.49", copies=1, n0=-2784,
         below=(Q("-225.5"), 5903), above=(0, 5679),
         terms=[(4497057811270436, Q(1, 8)),
                (-3465872973099517, Q(1, 4)),
                (2477826919175777, Q(3, 8)),
                (-2624513553622345, Q(1, 2)),
                (2457460500464523, Q(9, 16)),
                (-1131705866644567, Q(5, 8)),
                (300892988138467, Q(11, 16)),
                (-46400400075577, Q(3, 4)),
                (3849840713298, Q(13, 16)),
                (-144341618111, Q(7, 8)),
                (1801693979, Q(15, 16)),
                (-44332565, Q(31, 32))]),
]


def shift(p):
    """The coefficients of p(x + 1), lowest degree first."""
    p = list(p)
    for i in range(len(p) - 1):
        for j in range(len(p) - 2, i - 1, -1):
            p[j] += p[j + 1]
    return p


def nonnegative(p, depth=16):
    """Returns True only if the integer polynomial p is >= 0 on [0, 1]."""
    if p[0] < 0 or sum(p) < 0:
        return False
    # The coefficients of (1+y)^n p(1/(1+y)) are positive multiples of the
    # coefficients of p in the Bernstein basis of degree n.
    if min(shift(p[::-1])) >= 0:
        return True
    if depth == 0:
        return False
    n = len(p) - 1
    left = [c << (n - i) for i, c in enumerate(p)]  # 2^n p(x/2)
    return nonnegative(left, depth - 1) and nonnegative(shift(left), depth - 1)


def proves(a, b, terms):
    """Returns True only if a + b x + sum w phi(lam x) >= 0 on [0, 1].

    The sum is over the pairs (w, lam) in terms, where 0 <= lam <= 1.
    The polynomial p is a lower bound on ln 2 times the left-hand side.
    """
    p = [Q(0)] * (2 * TERMS + 3)
    p[0] = min(a * LN2_LOW, a * LN2_HIGH)
    p[1] = min(b * LN2_LOW, b * LN2_HIGH)
    for k in range(1, TERMS + 1):
        p[2 * k] = sum(w * lam ** (2 * k) for w, lam in terms) / (2 * k * (2 * k - 1))
    # The remainder: sum_{k>TERMS} 1/(2k (2k-1)) <= 1/(4 TERMS).
    p[-1] = sum(min(w, 0) * lam ** (2 * TERMS + 2) for w, lam in terms) / (4 * TERMS)
    return nonnegative([floor(c * 2**BITS) for c in p])


def negate(terms):
    return [(-w, lam) for w, lam in terms]


def correct(alpha, beta, copies, n0, below, above, terms):
    """Returns True only if H(X) - H(Y) is at least 1 whenever the distance
    is at least alpha, and at most -1 whenever it is at most beta."""
    (a, b), (c, d) = below, above
    yes = proves(-a, -b, terms) and b >= 0 and n0 + copies * (a + b * Q(alpha)) >= 1
    no = proves(c, d, negate(terms)) and d >= 0 and n0 + copies * (c + d * Q(beta)) <= -1
    return yes and no


if __name__ == "__main__":
    results = [correct(**r) for r in REDUCTIONS]
    for r, ok in zip(REDUCTIONS, results):
        samples = r["copies"] * sum(abs(n) for n, _ in r["terms"])
        print(f"{r['alpha']} and {r['beta']}, with {samples} samples in each circuit:",
              "proved" if ok else "NOT PROVED")
    sys.exit(0 if all(results) else 1)
