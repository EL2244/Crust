"""The five-party example: leak one bit of each summand of a relation among the squares.

Enumerates every sharing of every secret for n = 5, t = 3 and p = 1019.
"""
from fractions import Fraction

import numpy as np

P = 1019
POINTS = (1, 2, 3, 4, 5)
COEFFS = (5, -10, 10, -5, 1)  # sum of COEFFS[i] * share[i]^2 = secret^2 (mod P)
FIELD = np.arange(P)


def e(y):
    return np.exp(2j * np.pi * y / P)


def leakage_tables():
    """Party i leaks 1 if its summand lies in the left half of the circle."""
    return [e(a * FIELD**2 % P).real < 0 for a in COEFFS]


def sharings_of_zero():
    """For each party, its share under each of the P^2 polynomials uX + vX^2."""
    u, v = np.meshgrid(FIELD, FIELD)
    return [((u * z + v * z * z) % P).ravel() for z in POINTS]


def xor_is_zero():
    """For each secret, the exact probability that the five leaked bits have XOR 0."""
    tables, zero = leakage_tables(), sharings_of_zero()
    result = np.empty(P)
    for s in range(P):
        xor = np.zeros(P * P, dtype=bool)
        for table, share in zip(tables, zero):
            xor ^= np.roll(table, -s)[share]  # the bit leaked from share + s
        result[s] = 1 - xor.mean()
    return result


def prediction(square):
    """What the relation and its negative predict, given the square of the secret."""
    return 0.5 + (2 / np.pi) ** len(POINTS) * e(square).real


def holds_between_integers(s):
    """The fraction of the sharings of s for which the relation needs no reduction mod P."""
    total = sum(a * ((x + s) % P) ** 2 for a, x in zip(COEFFS, sharings_of_zero()))
    assert np.all((total - s * s) % P == 0)
    return np.mean(total == s * s)


def limit_between_integers(ratio):
    """The limit of that fraction as p grows, for secrets with s / p tending to ratio.

    The relation holds between integers if the secret and the shares are the values at 0, ..., 5
    of one quadratic over the rationals. Every other pattern of reductions mod p confines the first
    two shares to a line, where a vanishing fraction of them lies. So the limit is the area of the
    pairs (x, y) = (x1 / p, x2 / p) in the unit square for which the quadratic through ratio, x, y
    stays between 0 and 1 at the points 3, 4 and 5.
    """
    polygon = [(Fraction(x), Fraction(y)) for x, y in ((0, 0), (1, 0), (1, 1), (0, 1))]
    for z in POINTS[2:]:
        a, b, c = -z * (z - 2), z * (z - 1) // 2, (z - 1) * (z - 2) // 2 * ratio  # value ax + by + c at z
        polygon = clip(clip(polygon, a, b, c), -a, -b, 1 - c)
    return sum(x * y1 - x1 * y for (x, y), (x1, y1) in edges(polygon)) / 2


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def clip(polygon, a, b, c):
    """The part of a convex polygon where ax + by + c >= 0."""
    result = []
    for (x, y), (x1, y1) in edges(polygon):
        here, there = a * x + b * y + c, a * x1 + b * y1 + c
        if here >= 0:
            result.append((x, y))
        if here * there < 0:
            part = here / (here - there)
            result.append((x + part * (x1 - x), y + part * (y1 - y)))
    return result


def main():
    linear = max(abs(np.fft.fft(1 - 2.0 * table)).max() / P for table in leakage_tables())
    print(f"largest correlation of a bit (as +-1) with a linear phase: {linear:.4f}")
    exact = xor_is_zero()
    print(f"probability that the XOR is 0: from {exact.min():.4f} to {exact.max():.4f}")
    print(f"largest distance from the prediction: {abs(exact - prediction(FIELD**2)).max():.4f}")
    for s in range(0, P, 250):
        print(f"secret {s}: relation holds between integers for {holds_between_integers(s):.1%} of sharings")
    limits = [float(limit_between_integers(Fraction(k, 1000))) for k in range(1001)]
    print(f"limit of that fraction for large p, over s/p = 0, 0.001, ..., 1: from {min(limits):.1%} to {max(limits):.1%}")


if __name__ == "__main__":
    main()
