#!/usr/bin/env python3
"""Tests the determinant lemma on every subset of the 4-cube, and the worked example of Part I.

Points of the cube and sets of directions are bit masks, and so is a subset A of the cube.
"""
from itertools import combinations, permutations
from math import prod


def requirements(m, a, s, Q):
    """Conditions (i) and (ii) as triples (cost, point, whether it must be in A), cheapest first."""
    full = (1 << m) - 1
    cost = lambda S: sum(a[j] for j in range(m) if S >> j & 1)
    inside = [(cost(S), s ^ S, 1) for S in range(1 << m) if not S & ~Q]
    outside = [(cost(S), s ^ full ^ S, 0) for S in range(1 << m) if not S & Q]
    return sorted(inside + outside)


def kappa(A, required):
    """The largest kappa allowed. Some requirement fails, since (i) and (ii) share a point."""
    for cost, point, member in required:
        if A >> point & 1 != member:
            return cost


def check_lemma(a):
    """Gives each point its best Q. Returns the number of nonempty sets with equality."""
    m = len(a)
    cube = range(1 << m)
    table = [[requirements(m, a, s, Q) for Q in cube] for s in cube]
    tight = 0
    for A in range(1, 1 << len(cube)):
        points = [s for s in cube if A >> s & 1]
        left = sum(max(kappa(A, required) for required in table[s]) for s in points)
        right = sum(a[j] for s in points for j in range(m) if not A >> (s ^ 1 << j) & 1)
        assert left <= right, (a, points)
        tight += left == right
    return tight


def det(M):
    sign = lambda p: (-1) ** sum(i > j for i, j in combinations(p, 2))
    return sum(sign(p) * prod(row[j] for row, j in zip(M, p)) for p in permutations(range(len(M))))


def check_example():
    points = [0b010, 0b011, 0b111, 0b101]
    A = sum(1 << s for s in points)
    assert kappa(A, requirements(3, (1, 1, 1), 0b011, 0b001)) == 2
    assert kappa(A, requirements(3, (1, 1, 1), 0b111, 0b010)) == 2
    for t in range(-7, 8):  # more values than the degree of the determinant
        K = [[t ** (3 - bin(u ^ s).count("1")) for s in points] for u in points]
        assert det(K) == t**6 * (t**2 - 1) ** 3
        assert [row[1] - t * row[0] for row in K] == [t**2 - t**4, 0, 0, 0]
        assert [row[2] - t * row[3] for row in K] == [0, 0, 0, t**2 - t**4]


if __name__ == "__main__":
    check_example()
    print("The example is correct.")
    for a in (1, 1, 1, 1), (1, 2, 3, 5):
        print(f"Costs {a}: the lemma holds for all 65535 nonempty sets, with equality for {check_lemma(a)}.")
