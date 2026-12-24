"""How many true pairs it takes to change the ring modulo squares, in degree 3 (Section 5.2).

The experiment uses the secret permutation to choose sets of zeros with a prescribed overlap.
"""
from itertools import combinations
from math import comb
import numpy as np
from estimates import true_needed
from toy import echelon, mask, p, pairs, self_orthogonal, vanishing

N, k, ell, zeros = 122, 54, 24, 27
m, t = N - ell, 2 * (k - zeros) - ell


def rank(M):
    """Elimination in batches of rows, so that most of the work is in floating-point matrix products."""
    M, total = M.astype(float), 0
    while M.size:
        E, M = echelon(M[:100].astype(np.int64)), M[100:]
        pivots = (E != 0).argmax(axis=1)
        M = np.delete(M - M[:, pivots] % p @ E.astype(float), pivots, axis=1)
        total += len(E)
    return total


def dimension(W):
    """The dimension in degree 3 of the polynomials on the rows of W, modulo the squares of its columns.
    The pivot columns serve as variables, which leaves only the monomials without a square."""
    W = echelon(W)
    W = np.delete(W, (W != 0).argmax(axis=1), axis=1)
    W = W[:, W.any(axis=0)]
    relations = np.zeros((len(W), W.shape[1], comb(len(W), 3)), dtype=np.int8)
    for column, (a, b, c) in enumerate(combinations(range(len(W)), 3)):
        for x, y, z in (a, b, c), (b, c, a), (c, a, b):
            relations[x, :, column] = W[y] * W[z] % p
    return relations.shape[2] - rank(relations.reshape(-1, relations.shape[2]))


def experiment(C, D, A, B):
    X, Y = pairs(vanishing(C, A), vanishing(D, B), list(range(m, N)))
    assert len(X) == t
    return dimension(np.hstack([X, Y[:, :m]]))


if __name__ == '__main__':
    entries = 2 * (m - zeros) + ell  # their squares satisfy two relations, as both codes are self-orthogonal
    print('%d dimensions of pairs with %d entries; predicted dimension %d' % (t, entries, comb(t + 2, 3) - (entries - 2) * t))
    print('by the count, it changes from %d true dimensions on' % true_needed(N, k, ell, t, 3))
    print('     true   dimension')
    for true in 'unrelated', 0, 1, 1, 1, 2, 5, 10, 15, 20, 21, 22:
        C = self_orthogonal(N, k)
        D, origin = mask(self_orthogonal(N, k) if true == 'unrelated' else C, m)
        start = zeros if true == 'unrelated' else k - true - zeros
        print('%9s   %9d' % (true, experiment(C, D, origin[start:start + zeros], list(range(zeros)))), flush=True)
