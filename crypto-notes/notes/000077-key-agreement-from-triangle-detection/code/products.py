#!/usr/bin/env python3
"""Checks the bounds on rectangular matrix products in the paper's appendix, in interval arithmetic.

Requires mpmath.
"""
import sys
from mpmath import iv, mp

iv.dps = mp.dps = 40
Q = 5

# One shape a line: the three sides, the bound, and for each direction j = 1, 2, 3
# the numbers p[j][0..4] and r[j], in thousandths.
DATA = """
1 1 1  2.37598  422 890 662 -1316 -4498 -3151  422 890 662 -1316 -4498 -3152  426 888 665 -1320 -4498 -3138
1 1 0.5  2.04730  864 1049 689 -1684 -5242 -4276  865 1049 689 -1685 -5242 -4270  -852 195 397 -809 -2956 -2398
1 1 0.81  2.23209  608 996 724 -1380 -4774 -3367  608 996 724 -1381 -4774 -3364  41 686 585 -1121 -4000 -2840
1.19 0.81 0.79  2.23223  1026 1179 781 -1648 -5458 -4041  28 660 544 -1200 -4101 -2879  -42 621 526 -1174 -3995 -2826
1 0.81 0.395  1.83192  610 646 315 -2126 -5487 -5868  250 580 331 -1889 -5104 -4396  -1313 -79 271 -757 -2711 -2363
1.65 1.06 1  2.97927  1149 1229 805 -1709 -5601 -4240  10 653 535 -1208 -4059 -2877  -141 575 507 -1130 -3866 -2761
1.41 1.3 0.65  2.76300  968 1064 681 -1808 -5297 -4606  805 1019 667 -1687 -5174 -4291  -916 174 389 -792 -2883 -2392
1 0.35 0.1  1.35050  1802 141 -715 -694 -4724 662  1233 1344 398 -2063 -4966 -3597  -968 583 669 -925 -3007 -2492
1.27 1.06 0.35  2.33132  1383 929 398 -2015 -4992 -5209  1254 1047 561 -2080 -5026 -5157  -1090 154 436 -600 -2555 -2500
1.06 0.69 0.65  1.92638  1060 1170 766 -1731 -5591 -4175  -40 610 509 -1231 -4089 -2869  -192 530 481 -1151 -3888 -2746
"""
ROWS = [line.split() for line in DATA.strip().splitlines()]
TRIPLES = [(a, b, 4 - a - b) for a in range(5) for b in range(5 - a)]
LENGTH = {4: 1, 3: 2 * Q, 2: Q * Q + 2}  # Lambda(e), by the largest level of a triple with a zero


def log2(x):
    return iv.log(x) / iv.log(2)


def entropy(ps):
    return -sum(p * log2(p) for p in ps)


def least(xs):
    xs = list(xs)
    return iv.mpf([min(mp.mpf(x.a) for x in xs), min(mp.mpf(x.b) for x in xs)])


def bound(row):
    """An interval that contains the proposition's bound at the parameters of this row."""
    par = [iv.mpf(int(t)) / 1000 for t in row[4:]]
    assert len(par) == 18
    p = [par[6 * j:6 * j + 5] for j in range(3)]
    beta = [1 / (2 + 2 * iv.exp(-par[6 * j + 5])) for j in range(3)]
    weight = {e: iv.exp(sum(p[j][e[j]] for j in range(3))) for e in TRIPLES}
    total = sum(weight.values())
    mu = {e: weight[e] / total for e in TRIPLES}
    m = [mu[2, 1, 1], mu[1, 2, 1], mu[1, 1, 2]]
    first, second, length = [], [], []
    for j in range(3):
        others = [k for k in range(3) if k != j]
        first.append(entropy(sum(mu[e] for e in TRIPLES if e[j] == v) for v in range(5)))
        second.append(m[j] * entropy([beta[j], beta[j], 1 - 2 * beta[j]]) + sum(m[k] for k in others))
        length.append(sum(mu[e] * log2(LENGTH[max(e)]) for e in TRIPLES if e[j] == 0)
                      + log2(Q) * (2 * beta[j] * m[j] + sum((1 - 2 * beta[k]) * m[k] for k in others)))
    scale = least(length[j] / iv.mpf(row[j]) for j in range(3))
    return (2 * log2(Q + 2) - least(first) - least(second)) / scale


def check():
    failed = 0
    for i, row in enumerate(ROWS, 1):
        top = mp.mpf(bound(row).b)
        ok = top < mp.mpf(iv.mpf(row[3]).a)
        failed += not ok
        print(f"{i:2} ({', '.join(row[:3])}): {mp.nstr(top, 9)} < {row[3]}", "ok" if ok else "FAILS")
    print(f"{len(ROWS) - failed} of {len(ROWS)} bounds hold")
    return failed


if __name__ == "__main__":
    sys.exit(1 if check() else 0)
