"""Runs the switching on small groups, and recomputes the numbers in the paper."""
import random
from fractions import Fraction as F
from itertools import permutations, product
from math import exp, log2, pi, sqrt


def pattern(X):
    """Which queries share a value."""
    return [X.index(x) for x in X]


# The switching for XOR (Section 2).

def switch_xor(X, clusters, start, delta):
    """Move one ball by delta, with every ball that has to follow it."""
    moved, todo = set(), [start]
    while todo:
        i = todo.pop()
        if i not in moved:
            moved.add(i)
            todo += next(K for K in clusters if i in K)
            todo += [j for j, x in enumerate(X) if x ^ X[i] in (0, delta)]
    return [x ^ delta if i in moved else x for i, x in enumerate(X)]


def check_figure():
    A, B, C, D, E, G = range(6)
    clusters = [[A], [B], [C, D], [E], [G]]
    before, after = [1, 6, 1, 3, 11, 6], [9, 6, 9, 11, 3, 6]
    assert switch_xor(before, clusters, A, 8) == after
    assert switch_xor(after, clusters, A, 8) == before
    assert pattern(before) == pattern(after) and after[A] ^ after[B] == 15


# The switching for any group (Section 6.2).

def check_switching(elements, operation, rng):
    """Try every position of three clusters with random shapes.

    Cluster k lies at shapes[k] * g[k], and the new equation is g[0] = g[1].
    """
    G = range(len(elements))
    mul = [[elements.index(operation(x, y)) for y in elements] for x in elements]
    shapes = [rng.sample(G, size) for size in (1, 1, 2)]

    def place(g):
        return [[mul[x][h] for x in shape] for shape, h in zip(shapes, g)]

    def switch(g):
        clusters = place(g)
        edges = [{x for x in G if mul[x][h] in K} for K in clusters for h in g[:2]]
        B = {shapes[0][0]}
        while any(e & B and not e <= B for e in edges):
            B = B.union(*(e for e in edges if e & B))
        B0, B1 = ([mul[x][h] for x in B] for h in g[:2])
        if set(B0) & set(B1) or set(clusters[1]) & set(B0 + B1):
            return None
        swap = dict(zip(B0 + B1, B1 + B0))
        return tuple(swap.get(x, x) for x in sum(clusters, []))

    positions = list(product(G, repeat=3))
    solutions = {tuple(sum(place(g), [])) for g in positions if g[0] == g[1]}
    seen = set()
    for g in positions:
        result, delta = switch(g), mul[g[0]].index(g[1])
        if result is not None:
            assert result in solutions
            assert pattern(result) == pattern(sum(place(g), []))
            assert (result, delta) not in seen
            seen.add((result, delta))
    return len(seen)


def check_groups():
    rng = random.Random(1)
    for elements, operation in [
        (list(range(16)), lambda x, y: x ^ y),
        (list(range(17)), lambda x, y: (x + y) % 17),
        (list(permutations(range(4))), lambda x, y: tuple(x[i] for i in y)),
    ]:
        assert sum(check_switching(elements, operation, rng) for _ in range(5)) > 0


# The decimal constants of Sections 6 and 7, in exact arithmetic.

def check_constants():
    rho, z, z3 = F(1, 24), F(1, 12), F(1, 6)

    # The terms (a) to (f) of Section 6.4, and their sum.
    assert 1 / ((1 - z) * (1 - 3 * z)) == 1 + F(60, 11) * z == F(16, 11)
    assert F(24, 23) < F("1.05")
    assert 3 / (1 - 3 * z) ** 2 - 1 / (1 - z) ** 2 < F("4.15")
    assert 9 * rho * z3 / (1 - 3 * z) ** 3 < F("0.15")
    assert F(60, 11) < F("5.46") and F(60, 11) * z < F("0.46")
    assert F(16, 11) < F("1.46")
    assert 1 / (1 - 3 * z) ** 3 < F("2.38") and rho / (1 - 3 * z) ** 3 < F("0.1")
    assert F("5.46") + F("1.46") + F("2.38") <= F("9.3")
    assert F("1.05") / 3 + (F("5.46") + F("1.46")) / 24 + F("0.1") < F("0.74")
    assert F("4.15") + F("0.15") + F("0.46") <= F("4.76")

    # The means of S, W, C and C', in units of q^2/N.
    S, W, C, C5 = F("3.05"), F("1.67"), F("3.17"), F("3.22")
    assert 3 + rho < S
    assert 1 + 15 * rho + 25 * rho**2 + 10 * rho**3 + rho**4 < W
    assert (3 + rho) * (1 + rho) < C and 3 + 5 * rho + rho**2 < C5

    # Six, seven, 6k and five rounds.
    assert F("20.5") + 2 * (8 * S + 5 * W + F("1.5") * C) < 96
    assert F("96.5") + F(8, 288) < 97
    assert 96 + 4 * rho**2 < 97
    assert F("96.5") ** 2 + 8 < 97**2 and F("96.5") + 4 * rho**2 + F(1, 3) < 97
    assert 21 + 16 * S + 10 * W + F("1.5") * (C + C5) < 97


# The examples for a 128-bit block.

def check_examples():
    N, q = 2**64, 2**48
    assert 12 * 64**2 * q <= N and 128 * 64 * 2**51 == N
    assert F(8 * q, N) == F(1, 2**13) and F(100 * q * q, N * N) < F(1, 2**25)
    assert round(log2(q / (2 * sqrt(pi) * N**1.5))) == -50

    def exponent(q):  # of the bound on possible patterns in Appendix A
        m = F(q * q, 4 * N)
        return -m * (2 * m - 1) / N + m * m / (N - 2 * m) ** 2

    assert exp(exponent(q)) < 0.89 and exponent(2**51) < -511


if __name__ == "__main__":
    for check in (check_figure, check_groups, check_constants, check_examples):
        check()
        print(check.__name__, "passed")
