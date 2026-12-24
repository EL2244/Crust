"""Arithmetic in integers and fractions with directed rounding, for check.py and strategy.py."""
import sys
from fractions import Fraction as Fr
from functools import cache
from math import ceil, comb, floor, isqrt, log2

TWO, BITS = Fr(2), 160
comb = cache(comb)


def need(ok, what):
    if not ok:
        sys.exit(f"FAIL: {what}")


def up(x):
    """x rounded up to about 80 significant bits."""
    x = Fr(x)
    scale = TWO ** (80 + x.denominator.bit_length() - x.numerator.bit_length())
    return ceil(x * scale) / scale


def fixed(x):
    """x in units of 2^-BITS, rounded up."""
    return ceil(x * 2**BITS)


def root(x):
    """An upper bound on the square root."""
    return Fr(isqrt(ceil(x * 2**160)) + 1, 2**80)


@cache
def exp(x):
    """A lower bound on e^x for x >= 0."""
    total, term, i, (a, b) = 0, 2**BITS, 0, x.as_integer_ratio()
    while term:
        total, term, i = total + term, term * a // (b * (i + 1)), i + 1
    return Fr(total, 2**BITS)


def two(x):
    """A lower bound on 2^x."""
    return TWO ** floor(x) * exp(x % 1 * Fr("0.693147"))


def power(x, n):
    """An upper bound on x^n for x >= 0."""
    x, y, e = fixed(x), 1, 0
    for bit in bin(n)[2:]:
        y, e = (y * y * x, 2 * e - BITS) if bit == "1" else (y * y, 2 * e)
        cut = max(0, y.bit_length() - 100)
        y, e = -(-y >> cut), e + cut
    return y * TWO**e


def binomial(n, chance):
    """Upper bounds on the terms of a binomial distribution."""
    law = [up((1 - chance) ** n)]
    for j in range(n):
        law.append(up(law[-1] * chance / (1 - chance) * (n - j) / (j + 1)))
    return law


def chernoff(m, c, x):
    """An upper bound on Pr[Bin(m,x) >= c]."""
    x = ceil(x * 2**24)
    need(0 < c < m and m * x < c << 24, "range of a binomial tail")
    return up(Fr((m * x) ** c * (m * (2**24 - x)) ** (m - c), c**c * (m - c) ** (m - c) << 24 * m))


def show(x, digits=3):
    """x rounded up, for printing."""
    return f"{ceil(x * 10**digits) / 10**digits:.{digits}f}"


def lg(x, digits=3):
    return show(log2(x.numerator) - log2(x.denominator), digits)
