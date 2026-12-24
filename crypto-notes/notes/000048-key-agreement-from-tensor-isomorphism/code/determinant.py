"""Measures how often the Koszul matrix of a random tensor is singular, and checks that masks preserve its rank.

    python3 determinant.py
"""
import math
import random
from itertools import combinations

from ladder import apply_mask, format_of, random_tensor
from linear import random_invertible, rank


def blocks(n1, d):
    """The nonzero blocks of the Koszul matrix, as (block row, block column, sign, index of the slice)."""
    row_of = {I: k for k, I in enumerate(combinations(range(n1), d))}
    for column, J in enumerate(combinations(range(n1), d + 1)):
        for k, i in enumerate(J):
            yield row_of[J[:k] + J[k + 1:]], column, (-1)**k, i


def koszul(T, d):
    n1, n2, n3 = format_of(T)
    side = n2 * math.comb(n1, d)
    assert side == n3 * math.comb(n1, d + 1), "the matrix is not square"
    K = [[0] * side for _ in range(side)]
    for row, column, sign, i in blocks(n1, d):
        for a in range(n2):
            K[row * n2 + a][column * n3:(column + 1) * n3] = [sign * x for x in T[i][a]]
    return K


def measure(shape, d, q, trials):
    singular = 0
    for trial in range(trials):
        T = random_tensor(*shape, q)
        K = koszul(T, d)
        r = rank(K, q)
        singular += r < len(K)
        if trial < 5:
            assert rank(koszul(apply_mask(T, *(random_invertible(s, q) for s in shape), q), d), q) == r
    expected = trials * (1 - math.prod(1 - q**-i for i in range(1, len(K) + 1)))
    print(f"{str(shape):<12}{d:>2}{len(K):>6}{q:>4}{trials:>8}{singular:>10}{expected:>21.0f}", flush=True)


if __name__ == "__main__":
    random.seed(1)
    print("sides        d  rows   q  trials  singular  for random matrices")
    print("Formats of the ladder for n = 5, 6 and 8, with the shortest side first")
    for q in 2, 3, 13:
        measure((5, 10, 5), 1, q, 300)
    for q in 2, 3:
        measure((6, 12, 9), 2, q, 60)
    measure((8, 16, 8), 2, 2, 30)
    print("A format that the ladder avoids, for n = 4 and 5")
    for q in 2, 3:
        measure((4, 12, 8), 1, q, 300)
        measure((5, 20, 10), 1, q, 600)
