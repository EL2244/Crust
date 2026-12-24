"""One trial of the overlap attack on short codes of rate 0.4, as the fixed fraction grows (Sections 2 and 5.1)."""
import numpy as np
from estimates import luck
from toy import p, pairs, mask, self_orthogonal, subset, vanishing


def label(column):
    """A column up to sign."""
    return min(tuple(column), tuple(-column % p))


def match(X, Y, positions):
    """Given true pairs as the rows of X and Y, the triples (i, j, sign) for which column j of Y is
    sign times column i of X, and no other column of X fits."""
    labels = [label(X[:, i]) for i in range(positions)]
    found = [(labels.index(y), j) for j in range(positions) if labels.count(y := label(Y[:, j])) == 1 and any(y)]
    return [(i, j, 1 if np.array_equal(X[:, i], Y[:, j]) else -1) for i, j in found]


def finish(C, D, positions, X, Y):
    """The permutation, from enough true pairs. The positions that they identify join the fixed
    coordinates, and once these determine a codeword, every pair that agrees on them is true."""
    i, j, sign = map(list, zip(*match(X, Y, positions)))
    C, D = np.hstack([C, C[:, i] * sign]), np.hstack([D, D[:, j]])
    X, Y = pairs(C, D, list(range(positions, C.shape[1])))
    return [i for i, _, _ in match(X, Y, positions)]


def attack(C, D, ell):
    k, N = C.shape
    m, zeros = N - ell, 2 * k - ell
    solve = lambda A, B: pairs(vanishing(C, A), vanishing(D, B), list(range(m, N)))
    for c, d in zip(*solve(subset(m, zeros // 2), subset(m, zeros - zeros // 2))):
        c, d = np.minimum(c, p - c)[:m], np.minimum(d, p - d)[:m]
        if sorted(c) == sorted(d):
            # A true pair. The positions of its largest entries form two sets that correspond exactly.
            bound = sorted(c)[-(k - ell + 3)]
            return finish(C, D, m, *solve(np.flatnonzero(c >= bound), np.flatnonzero(d >= bound)))


if __name__ == '__main__':
    N, k, instances = 400, 160, 20
    print('length %d, dimension %d, %d instances in each row, one trial each' % (N, k, instances))
    print('fixed   predicted   solved')
    for percent in 21, 27, 29, 31, 33, 35:
        ell, solved = N * percent // 100, 0
        for _ in range(instances):
            C = self_orthogonal(N, k)
            D, origin = mask(C, N - ell)
            solved += attack(C, D, ell) == list(origin)
        print('%4d%%   %9.1f   %6d' % (percent, instances * 2 ** -luck(N, k, ell), solved), flush=True)
