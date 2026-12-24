#!/usr/bin/env python3
"""Prints the paper's figures for the size of the walk and the cost of the attacks."""
from itertools import count
from math import comb, log2, sqrt


def walk(q, n, lam):
    k = n // 2
    runs, moves = 256 * lam * (k + 1) ** 2, q * n * n + 1
    codes = runs * (k + 1) * (moves + 1)
    size = codes * k * (n - k) * log2(q) / 8
    print(f"The walk at q = {q}, n = {n}, error 2^-{lam * 1.4427:.1f}:")
    print(f"  {2 * k + 3} messages, 2^{log2(codes):.1f} codes, 2^{log2(size):.1f} bytes")


def last_degree(n, k):
    """The last degree before (1 - t^2)^n / (1 - t)^k has a coefficient that is not positive."""
    def coefficient(d):
        return sum((-1) ** i * comb(n, i) * comb(k - 1 + d - 2 * i, k - 1) for i in range(d // 2 + 1))
    return next(d for d in count() if coefficient(d) <= 0) - 1


def one_system(k, d):
    """Wiedemann's algorithm, for about C(k, d) unknowns and k^2 / 2 terms in an equation."""
    return log2(3 * k * k // 2 * comb(k, d) ** 2)


def published(n):
    """At q = 127, ePrint 2026/550 gives 2^248.79 for n = 548 and the exponent 0.4366 n. We extrapolate."""
    return 248.79 + 0.4366 * (n - 548)


walk(127, 600, 28)
x = 1.5 - sqrt(2)
entropy = -x * log2(x) - (1 - x) * log2(1 - x)
print(f"The algebraic attack on long codes of rate 1/2: degree {x:.3f} k, time 2^({entropy:.3f} n) for one linear system")
print("Binary logarithms of costs at q = 127:")
print("     n  degree  one linear system  published attack")
for n in range(200, 1001, 200):
    d = last_degree(n, n // 2)
    print(f"{n:6} {d:7} {one_system(n // 2, d):18.0f} {published(n):17.0f}")
