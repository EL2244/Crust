#!/usr/bin/env python3
"""Evaluates the paper's parameters, and finds where the lower bound of
2^(w-3) lines overtakes the number of clauses."""
from math import log, log2


def word_length(w, k):
    """K = k + 2 + ceil(lg(w + 3))."""
    return k + 2 + (w + 2).bit_length()


def clause_count(w, n, L, k):
    K = word_length(w, k)
    weights = L + n * L**2 + w * n**2 * L**2 + n * L
    sums = weights - n * L
    choices = (L + w * n * L) * (n * L - 1) + L - 1  # minima and maxima
    addition = 14 * K + 2
    half = (weights * (K - k - 2) + sums * addition
            + choices * (2 * addition + 2 * K) + addition + K)
    return 2 * half + weights * (k + 2)


def parameters(w):
    """Returns n, L and k, after checking what the lower bound needs of them."""
    lam = (w - 1).bit_length()
    k = 8 * w * lam
    n = k + 1
    N = 1 + (w + 1) * n
    L = 320 * n * w**2 * lam
    assert n >= 6 * w and L % (8 * n * w) == 0
    assert L >= 22 * n * w**2 * log(4 * N * L + 4)
    # R is at least 2^(k/2).
    assert w * (4 * N + 2) ** w <= 2 ** (k // 2)
    # A line with coefficients below 2^(k/3) takes at most 2^(k/2) values.
    variables_at_most = 4 * clause_count(w, n, L, k)
    assert 1 + variables_at_most * 2 ** (k // 3 + 1) <= 2 ** (k // 2)
    return n, L, k


if __name__ == "__main__":
    clauses = {w: clause_count(w, *parameters(w)) for w in range(19, 400)}
    w = 1 + max(w for w in clauses if 2 ** (w - 3) <= clauses[w])
    print(f"2^(w-3) exceeds the number of clauses from w = {w}, "
          f"where there are 2^{log2(clauses[w]):.1f} clauses")
