"""Rational enclosures (lower bound, upper bound) of pi, exp and the Gaussian distribution."""
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor, isqrt

UNIT = 2 ** 200


def outward(low, high):
    return Fraction(floor(low * UNIT), UNIT), Fraction(ceil(high * UNIT), UNIT)


def series(first, x, divisor):
    """Encloses t_0 + t_1 + ..., where t_0 = first and t_k = t_{k-1} x / divisor(k).

    Here first and x are non-negative, and divisor is positive and increasing.
    """
    term_low = floor(first * UNIT)
    term_high = ceil(first * UNIT)
    low = high = k = 0
    while True:
        low += term_low
        high += term_high
        k += 1
        top = x.numerator
        bottom = x.denominator * divisor(k)
        term_low = term_low * top // bottom
        term_high = -(-term_high * top // bottom)
        if term_high <= 2 and 2 * top <= bottom:
            # The remaining terms are bounded by a geometric series of ratio 1/2.
            return Fraction(low, UNIT), Fraction(high + 2 * term_high, UNIT)


def exp_minus(x):
    """Encloses exp(-x) for x >= 0."""
    low, high = series(1, Fraction(x), lambda k: k)
    return 1 / high, 1 / low


def arctan_of_inverse(n):
    """Encloses arctan(1/n) by two consecutive partial sums of the alternating series."""
    low = sum(Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(40))
    return low, low + Fraction(1, 81 * n ** 81)


# Machin's formula.
PI = outward(16 * arctan_of_inverse(5)[0] - 4 * arctan_of_inverse(239)[1],
             16 * arctan_of_inverse(5)[1] - 4 * arctan_of_inverse(239)[0])


@lru_cache(None)
def peak(variance):
    """Encloses 1 / sqrt(2 pi variance)."""
    root_low = isqrt(floor(2 * PI[0] * variance * UNIT ** 2))
    root_high = isqrt(ceil(2 * PI[1] * variance * UNIT ** 2)) + 1
    return Fraction(UNIT, root_high), Fraction(UNIT, root_low)


def density(x, variance):
    """Encloses the centered Gaussian density of the given variance at x."""
    low, high = exp_minus(Fraction(x) ** 2 / (2 * variance))
    return low * peak(variance)[0], high * peak(variance)[1]


@lru_cache(None)
def Phi(x):
    """Encloses the standard Gaussian distribution function at the rational x."""
    if x < 0:
        low, high = Phi(-x)
        return 1 - high, 1 - low
    if x > 10:
        return Phi(Fraction(10))[0], Fraction(1)
    # Phi(x) = 1/2 + density(x) (x + x^3/3 + x^5/(3 * 5) + ...).
    sum_low, sum_high = series(x, x * x, lambda k: 2 * k + 1)
    low, high = density(x, 1)
    return outward(Fraction(1, 2) + low * sum_low, Fraction(1, 2) + high * sum_high)
