"""Follows Bob's route down the ladder of tensors, over a prime field.

    python3 ladder.py [n [q]]

A tensor is a list of slices, a slice is a list of rows, and the witness w is a list of coefficients.
"""
import itertools
import math
import random
import sys
from collections import Counter

from linear import (echelon, identity, inverse, kernel, multiply, random_invertible, random_matrix, rank,
                    transpose)


def format_of(T):
    return len(T), len(T[0]), len(T[0][0])


def random_tensor(n1, n2, n3, q):
    return [random_matrix(n2, n3, q) for _ in range(n1)]


def combination(w, T, q):
    """The matrix sum of w[i] * T[i]."""
    return [multiply([w], rows, q)[0] for rows in zip(*T)]


def mix(R, T, q):
    return [combination(r, T, q) for r in R]


def apply_mask(T, R, P, Q, q):
    return mix(R, [multiply(multiply(P, M, q), Q, q) for M in T], q)


def slices_are_dependent(T, q):
    return rank([sum(M, []) for M in T], q) < len(T)


# The moves. Alice computes them, so none of them sees the witness.

def drop(T, u, q):
    """Projects away the span of the u-th columns, and deletes those columns."""
    n1, n2, _ = format_of(T)
    K, _ = echelon([transpose(M)[u] for M in T], q)
    for e in identity(n2):
        if len(K) < n1 and rank(K + [e], q) > len(K):
            K.append(e)
    projection, _ = echelon(kernel(K, q), q)
    return [[r[:u] + r[u + 1:] for r in multiply(projection, M, q)] for M in T]


def row(T, V, R, q):
    """Puts a zero row under each slice and a unit row under each matrix of V, and mixes them all by R."""
    n3 = len(V)
    return mix(R, [M + [[0] * n3] for M in T] + [M + [e] for M, e in zip(V, identity(n3))], q)


def ratios(q):
    return [(0, 1)] + [(1, c) for c in range(q)]


def cut(T, p, q):
    """Replaces the last two slices by their combination in the ratio p."""
    return T[:-2] + [combination(p, T[-2:], q)]


class Route:
    """Bob's tensor T and witness w. Each move takes the correct child."""

    def __init__(self, n, q):
        self.q, self.T, self.w = q, random_tensor(n, n, n, q), identity(n)[0]
        self.levels = []  # the format of each level, and the length of the list that led to it
        self.children = 1

    def E(self):
        return combination(self.w, self.T, self.q)

    def unmix(self, w, R):
        self.w = multiply([w], inverse(R, self.q), self.q)[0]

    def drop(self):
        E = self.E()
        u = next((u for u, column in enumerate(transpose(E)) if any(column)), 0)
        self.T = drop(self.T, u, self.q)
        self.children *= len(E[0])
        assert rank(self.E(), self.q) <= max(rank(E, self.q) - 1, 0)

    def row(self):
        E, (n1, n2, n3) = self.E(), format_of(self.T)
        V, R = random_tensor(n3, n2, n3, self.q), random_invertible(n1 + n3, self.q)
        self.T = row(self.T, V, R, self.q)
        self.unmix(self.w + [0] * n3, R)
        assert self.E() == E + [[0] * n3]

    def col(self):
        self.T = [transpose(M) for M in self.T]
        self.row()
        self.T = [transpose(M) for M in self.T]

    def cut(self):
        """A Cut ends a level, so a fresh mask follows it."""
        E, q = self.E(), self.q
        p, c = next((p, c) for p in ratios(q) for c in range(q) if [c * x % q for x in p] == self.w[-2:])
        self.T, self.w = cut(self.T, p, q), self.w[:-2] + [c]
        assert any(self.w) and self.E() == E
        R, P, Q = (random_invertible(side, q) for side in format_of(self.T))
        self.T = apply_mask(self.T, R, P, Q, q)
        self.unmix(self.w, R)
        self.levels.append((format_of(self.T), self.children * (q + 1)))
        self.children = 1


def counts(n, q):
    """The number L of levels and the number D of children in all."""
    L = n**3 + n**2 - n + 1
    return L, (q + 1) * (L - n + n**2)


def descend(n, q):
    route = Route(n, q)

    def show(after):
        print(f"{after:<14}{len(route.levels):>6}  {str(format_of(route.T)):<14}{rank(route.E(), q):>4}"
              f"  {'yes' if slices_are_dependent(route.T, q) else 'no'}")

    print(f"The route for n = {n} and q = {q}\n{'after':<14} level  {'format':<14}rank  slices dependent")
    show("the start")
    for t in range(n, 0, -1):
        for _ in range(n):
            route.row()
            for _ in range(n):
                route.cut()
        show("Rows and Cuts")
        route.drop()
        show("Drop")
        route.col()
        for _ in range(n if t > 1 else 1):
            route.cut()
        show("Col and Cuts")
    formats, children = zip(*route.levels)
    assert (len(formats), sum(children)) == counts(n, q)
    assert set(formats) == {(a, b, n) for a in range(n, 2 * n) for b in range(n, 2 * n + 1)}
    assert slices_are_dependent(route.T, q)
    print(f"{len(formats)} levels, {sum(children)} children and {len(set(formats))} formats, as in the paper")


def all_tensors(n1, n2, n3, q):
    rows = [list(r) for r in itertools.product(range(q), repeat=n3)]
    slices = [list(M) for M in itertools.product(rows, repeat=n2)]
    return [list(T) for T in itertools.product(slices, repeat=n1)]


def check_uniformity():
    """Applies each move to every tensor of a tiny format."""
    def uniform(children, support):
        seen = Counter(map(repr, children))
        return set(seen) == set(map(repr, support)) and len(set(seen.values())) == 1

    for p in ratios(3):
        assert uniform((cut(T, p, 3) for T in all_tensors(3, 1, 2, 3)), all_tensors(2, 1, 2, 3))
    for u in range(2):
        assert uniform((drop(T, u, 2) for T in all_tensors(2, 3, 2, 2)), all_tensors(2, 1, 1, 2))
    mixers = [R for R, in all_tensors(1, 3, 3, 2) if rank(R, 2) == 3]
    assert uniform((row(T, V, R, 2) for T in all_tensors(1, 1, 2, 2) for V in all_tensors(2, 1, 2, 2) for R in mixers),
                   (T for T in all_tensors(3, 2, 2, 2) if rank([M[-1] for M in T], 2) == 2))
    print("At tiny formats, each child under Cut or Drop is exactly uniform,")
    print("and the child under Row is uniform among tensors whose last rows have full rank")


def session_size(n, q, lam):
    """Counts the tensors of a session. The public coins add less than one per cent."""
    L, D = counts(n, q)
    rows = [((a, b), q + 1) for b in range(n + 1, 2 * n + 1) for a in range(n, 2 * n)]
    columns = [((a, n), q + 1) for a in range(n, 2 * n - 1)]
    levels = [(n, x) for x in rows + [((2 * n - 1, n), n * (q + 1))]] + [(n - 1, x) for x in columns]
    assert (sum(k for k, _ in levels), sum(k * children for k, (_, children) in levels)) == (L, D)
    entries = sum(k * (children + 1) * a * b * n for k, ((a, b), children) in levels)
    entries += n**3 - (2 * n - 1) * n * n  # Bob sends a request at level 0 and none at level L
    runs = 8 * lam * (4 * L - 3)**2
    print(f"n = {n}, q = {q}, error 2^-{lam / math.log(2):.0f}: {2 * L + 1:,} messages, 2^{math.log2(runs):.1f} runs,"
          f" 2^{math.log2(runs * entries * math.log2(q) / 8):.1f} bytes")


if __name__ == "__main__":
    random.seed(1)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    q = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    descend(n, q)
    print()
    check_uniformity()
    print()
    session_size(256, 2, 28)
