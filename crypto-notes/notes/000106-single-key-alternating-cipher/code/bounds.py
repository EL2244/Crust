"""Computes Table 1 of the paper: log2 of the largest number q of queries, to the
cipher and to each permutation, at which a bound stays below a given advantage."""
from math import floor, log, sqrt


def two_rounds_one_key(n, q):
    """Chen, Lampe, Lee, Seurin and Steinberger, ePrint 2014/443, Section 5.4."""
    N = 2.0**n
    return 6 / N + 13 * q**3 / N**2 + 9 * q * sqrt(n * q) / N


def three_rounds_one_key(n, q):
    """Theorem 1.2 of the paper, with r = 3."""
    N = 2.0**n
    return 4 * log(6 * N / q) * (2.5 * q**2 / N**1.5 + 2**12 * n * q / N)


def three_rounds_independent_keys(n, q):
    """Hoang and Tessaro, ePrint 2016/578, Theorem 1."""
    return q * (4 * q / 2.0**n) ** 3


def reach(bound, n, advantage):
    low, high = 0, n
    for _ in range(60):
        middle = (low + high) / 2
        if bound(n, 2.0**middle) <= advantage:
            low = middle
        else:
            high = middle
    return floor(10 * low + 1e-9) / 10


print(f"{'':30}{'n = 128':>16}{'n = 256':>16}")
print(f"{'advantage':30}" + f"{'1/2':>8}{'2^-32':>8}" * 2)
for bound in (two_rounds_one_key, three_rounds_one_key, three_rounds_independent_keys):
    cells = [reach(bound, n, advantage) for n in (128, 256) for advantage in (0.5, 2.0**-32)]
    print(f"{bound.__name__.replace('_', ' '):30}" + "".join(f"{c:8.1f}" for c in cells))
