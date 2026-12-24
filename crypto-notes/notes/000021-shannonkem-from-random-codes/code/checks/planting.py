"""The constants in the tools for the quantum reductions, and in the reduction to a distinguisher."""

from fractions import Fraction as Fr
from math import comb, factorial, log2
from chain import B
from sets import TRIES, VARPI, agree, fmt, sets, w

FA, FB = 2.03, 2.005


def check(s):
    k, ta, la, lb, m, L, n, ep = s.k, s.ta, s.la, s.lb, s.m, s.L, s.n, 2.0**-s.eps
    s.LA, s.LB = FA * la, FB * lb * (L - 1)
    # The change of the tags, and the limits on the numbers of queries.
    assert (
        1536 <= 1856 - m
        and 576 + 1536 <= 2 * w - 8
        and m + B - 1536 + 602 <= -461
        and 4 * 2**299 + 40 * 2**596 < 2**602
        and 298 - s.lg_kappa - m >= 1
    )
    # Replacing one vector of the key: few positions are full (exact).
    mu = k * comb(la, 5) * Fr(ta, n) ** 5
    assert 2 * mu ** (la + 1) * 2**440 < factorial(la + 1) and max(la, lb) <= 128
    # The losses of the two kinds of hybrid steps, and the small terms.
    assert 2 / VARPI <= FA and 2 * L - 1 <= FB * (L - 1) and TRIES * log2(1 - VARPI) < -426 and m <= 264
    assert (
        s.LA * (2.0**-357 + 2.0**-596) + 2.0**-425 < ep
        and s.LB * (2.0**-358 + 2.0**-596) + 2 * 2.0**-460 < 2.0**-341
        and s.failU <= 300
    )


if __name__ == '__main__':
    S = sets()
    for s in S:
        check(s)
    agree('lg of Lambda_A, Lambda_B', [(fmt(log2(s.LA)), fmt(log2(s.LB))) for s in S])
