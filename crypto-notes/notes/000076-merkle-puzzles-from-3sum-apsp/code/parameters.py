#!/usr/bin/env python3
"""The parameters of Part II for 3XOR at N = 2^100 and tau = 1.9.

Prints the number of triples in a piece and the number of calls to the inverter on it.
"""
from fractions import Fraction
from itertools import count
from math import ceil, log2

LOG_N, TAU = 100, Fraction(19, 10)
k = 3  # for the zero-sum hypergraph


def least_power(bound, above=0):
    """The least exponent e > above with 2^e >= bound."""
    return next(e for e in count(above + 1) if 2**e >= bound)


def parameters(log_r):
    """The choices in the proof of Theorem 11.2, for pieces of length r = 2^log_r."""
    nu = least_power(6 * 2**LOG_N)
    lam = 4 * log_r + 1  # least odd integer above 2 log X, where X = r^2
    kappa = least_power(lam**2 * 4**log_r)
    d = least_power(16 * 2 ** (nu - log_r), above=kappa)
    listing = (d - kappa) * 64 * d * (214 * d) ** k  # Lemma 10.6, with q = 2 and a = d
    return lam, kappa, d, listing, 2 * nu  # Proposition 11.5: 2 log N' iterations


def main():
    # r <= N^sigma with sigma < (tau - 1) / 3, and the inequality on sigma is strict
    largest = ceil(LOG_N * (TAU - 1) / 3) - 1
    lam, kappa, d, listing, iterations = parameters(largest)
    print(f"r = 2^{largest}, lambda = {lam}, kappa = {kappa}, d = {d}, D = {d - kappa}")
    print(f"triples in a piece: 2^{2 * largest}")
    print(f"calls on a piece: {iterations} iterations x 2^{log2(listing):.2f}"
          f" = 2^{log2(iterations * listing):.2f}")
    for log_r in range(1, largest + 1):
        *_, listing, iterations = parameters(log_r)
        assert iterations * listing > 2**64
    print("more than 2^64 calls for every smaller r as well")


if __name__ == "__main__":
    main()
