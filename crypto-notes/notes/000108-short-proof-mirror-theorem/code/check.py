"""Checks small cases, constants and the explicit counterexample of the paper."""
import random
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, exp, log, perm


def translates(shape, op, N):
    return [frozenset(op(g, a) for a in shape) for g in range(N)]


def xor(a, b):
    return a ^ b


def rods():
    """A repeat gains 2/N and a triangle loses 8/N^2 (Section 2.2)."""
    N = 16

    def disjoint(*differences):
        throws = product(*(translates((0, d), xor, N) for d in differences))
        good = sum(len(frozenset().union(*t)) == 2 * len(t) for t in throws)
        return Fr(good, N ** len(differences))

    assert disjoint(1, 1) - disjoint(1, 2) == Fr(2, N)
    assert disjoint(1, 2, 4) - disjoint(1, 2, 3) == Fr(8, N * N)


def larger_sets():
    """The two gains and the bound on triangles (Section 2.3)."""
    N, xi, p = 16, 4, 12
    rng = random.Random(1)
    for op in (xor, lambda a, b: (a + b) % N):
        for trial in range(6):
            shapes = [rng.sample(range(N), xi) if trial else range(xi) for _ in range(3)]
            sets = [translates(shape, op, N) for shape in shapes]
            overlaps = [len(b & c) for s, t in combinations(sets, 2) for b in s for c in t]
            m = Fr((xi - 1) * p, N)
            gamma = Fr(sum(max(y - 1, 0) for y in overlaps), N**2)
            meetings = Fr(sum(y > 0 for y in overlaps), N**2)
            assert meetings == Fr(comb(p, 2), N) - m / 2 - gamma

            # NK is N times the matrix K.
            NK = [[sum(x != y and {x, y} <= b for s in sets for b in s) for y in range(N)]
                  for x in range(N)]
            assert all(Fr(sum(row), N) == m for row in NK)
            squares = Fr(sum(v * v for row in NK for v in row), N**2)
            trace = Fr(sum(NK[x][y] * NK[y][z] * NK[z][x]
                           for x, y, z in product(range(N), repeat=3)), N**3)
            triangles = Fr(sum(len(set(corners)) == 3 for a, b, c in product(*sets)
                               for corners in product(a & b, b & c, c & a)), N**3)
            assert 6 * triangles <= trace <= m * squares
            assert squares <= xi * (m + 2 * gamma)


def constants():
    """The decimal constants, in the order in which the proofs use them."""
    theta = Fr(16, 15)
    # Section 4: row sums, concentration, the gain, the loss, and their sum.
    assert (theta + theta**2) / 16 < Fr("0.1378")
    assert Fr("0.1378") / (1 - Fr("0.1378")) < Fr("0.16")
    assert theta**2 * Fr("1.16") ** 2 / 4 < Fr("0.39")
    assert 1 - 2 * theta / 16 == Fr(13, 15)
    assert theta + theta**2 / 2 < Fr("1.636")
    assert Fr("1.636") * Fr("1.16") ** 2 / 2 < Fr("1.11")
    assert theta + theta**2 / 4 < Fr("1.352")
    assert Fr("1.16") * Fr("1.08") * Fr("1.352") < Fr("1.7")
    assert Fr("3.4") * theta**2 < Fr("3.87")
    assert Fr("2.81") * theta**2 + Fr("0.39") < Fr("3.6")
    assert Fr(13, 15) - Fr("3.87") / 8 > Fr(1, 3)
    # Section 5: lines in random directions.
    assert Fr(31, 32) ** 2 / 2 > Fr("0.469") and 1 + Fr(1, 128) < Fr("1.01")
    assert Fr("0.469") * Fr(31 * 63, 3 * 32 * 64) > Fr("0.149")
    assert Fr("1.25") / 20 + Fr("1.01") / 16 - Fr("0.149") < -Fr(1, 50)
    assert exp(-1 / 50) < 0.99
    # Section 6: Encrypted Davies-Meyer, and non-equations.
    rho = Fr(1, 128)
    assert 64 + (16 + 8 * rho) * (6 + rho) < 161
    assert log(3) < 1.1 and Fr("2.32") * theta**2 < 3 and Fr(3 * 17, 16) < Fr("3.2")


def lines():
    """240 lines of 256 points, in distinct directions (Section 5.1)."""
    N, xi, k = 2**30, 256, 240
    h, p = N // xi**2, k * xi
    assert 68 * xi * p < N
    numerator, denominator = perm(h, k) * N**p, h**k * perm(N, p)
    assert 1000 * numerator < 999 * denominator
    print("lines: solutions / mirror bound = 0.%05d..." % (numerator * 10**5 // denominator))


if __name__ == "__main__":
    for check in (rods, larger_sets, constants, lines):
        check()
    print("all checks passed")
