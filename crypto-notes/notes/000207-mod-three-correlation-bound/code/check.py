#!/usr/bin/env python3
"""Tests the results in small cases and computes the numbers in the paper. Needs numpy."""
from itertools import combinations
from math import comb, cos, log2, pi, sqrt
from statistics import NormalDist

import numpy as np


def subsets(n, size):
    """The subsets of n bits that have the given size, as bit masks."""
    return [sum(1 << i for i in s) for s in combinations(range(n), size)]


def rank(rows):
    """The rank over F_2 of a matrix whose rows are bit masks."""
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def inclusion_rank(n, small, large):
    columns = subsets(n, large)
    return rank(sum(1 << i for i, t in enumerate(columns) if s & t == s) for s in subsets(n, small))


def is_blue(w, n, D):
    """Whether the weight w lies in a blue stripe."""
    return (w - (n - D) // 2 - 1) % (2 * D) >= D


def blue_inputs(n, D):
    """The number of inputs whose weight lies in a blue stripe."""
    return sum(comb(n, w) for w in range(n + 1) if is_blue(w, n, D))


def bound(n, D, q):
    """The bound on the correlation at frequency 1/q, for degree less than D."""
    return cos(pi * (1 / q - round(D / q) / D)) ** n


def best_polynomial(n, d, q):
    """The largest correlation at frequency 1/q among all polynomials of degree at most d."""
    points = np.arange(2**n)
    weight = np.array([bin(x).count("1") for x in points])
    # One column for each linear part, and one row for each choice of the higher terms.
    linear = (-1.0) ** weight[points[:, None] & points] * np.exp(2j * pi * weight / q)[:, None]
    higher = np.ones((1, 2**n), dtype=np.int8)
    for size in range(2, d + 1):
        for s in subsets(n, size):
            higher = np.vstack([higher, higher * np.where(points & s == s, -1, 1).astype(np.int8)])
    return max(abs(higher[i : i + 4096] @ linear).max() for i in range(0, len(higher), 4096)) / 2**n


def best_digit(n, D, q):
    """The largest correlation at frequency 1/q of the digit worth D/2 of s - j|x|, over all s."""
    j, best = round(D / q), 0
    for s in range(D):
        sums = [0] * q
        for w in range(n + 1):
            sums[w % q] += comb(n, w) * (1 if (s - j * w) % D < D // 2 else -1)
        # The roots of unity add up to zero, so cancel in exact integers before rounding.
        value = sum((a - sums[0]) / 2**n * np.exp(2j * pi * r / q) for r, a in enumerate(sums))
        best = max(best, abs(value))
    return best


def interpolation_degree(n):
    """The least d for which the d + 1 middle weights hold more than half of the inputs."""
    total = 0
    for d, w in enumerate(sorted(range(n + 1), key=lambda w: abs(2 * w - n))):
        total += comb(n, w)
        if 2 * total > 2**n:
            return d


def main():
    for D in (2, 4, 8):
        for n in range(1, 14):
            ranks = [inclusion_rank(n, j, j + D) for j in range(n - D + 1)]
            assert sum(ranks) == blue_inputs(n, D)
    print("The ranks add up to the number of blue inputs for D = 2, 4, 8 and n <= 13.")
    print("n = 6, D = 2: the ranks are", [inclusion_rank(6, j, j + 2) for j in range(5)])
    print(f"n = 100, D = 4: {blue_inputs(100, 4) / 2**100:.2%} of the inputs are blue.")

    print("\nAll polynomials\n modulus     n   degree     best    bound")
    for q in (3, 5):
        for n, d, D in ((6, 1, 2), (6, 2, 4), (5, 3, 4)):
            best = best_polynomial(n, d, q)
            assert best <= bound(n, D, q) + 1e-12
            print(f"{q:8}{n:6}{d:9}{best:9.4f}{bound(n, D, q):9.4f}")

    print("\nOne digit\n modulus     n   degree       best      bound   ratio")
    for q in (3, 5):
        for n, D in ((6, 4), (100, 4), (1000, 8), (1000, 16)):
            best = best_digit(n, D, q)
            ratio = best / bound(n, D, q)
            assert 2 / pi <= ratio <= 1
            print(f"{q:8}{n:6}{D // 2:9}{best:11.3e}{bound(n, D, q):11.3e}{ratio:8.3f}")

    n, D = 10**6, 32
    upper = log2(bound(n, D, 3))
    print(f"\nA million bits, degree 16 to 31: between 2^{upper + log2(2 / pi):.1f} and 2^{upper:.1f}.")
    print(f"For comparison, log2(n) = {log2(n):.1f} and 1/sqrt(n) = 1/{sqrt(n):.0f}.")

    print("\nInterpolating parity on the middle weights\n       n   degree   degree/sqrt(n)")
    for n in (100, 1000, 10000):
        d = interpolation_degree(n)
        print(f"{n:8}{d:9}{d / sqrt(n):17.3f}")
    # The weight has standard deviation sqrt(n)/2, so the middle half has width sqrt(n) times the quartile.
    print(f"The limit is the upper quartile of the normal distribution, {NormalDist().inv_cdf(0.75):.4f}.")
    assert all(interpolation_degree(n) <= 0.68 * sqrt(n) for n in range(20, 1001))
    print("Degree 0.68 sqrt(n) is enough for 20 <= n <= 1000.")


if __name__ == "__main__":
    main()
