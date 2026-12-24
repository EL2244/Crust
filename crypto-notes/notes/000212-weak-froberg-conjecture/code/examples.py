"""Recomputes the examples of the note in exact arithmetic."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def count(n, m, d, e):
    """The terms of the coefficient of z^e in (1 - z^d)^m / (1 - z)^n."""
    return [(-1) ** j * comb(m, j) * comb(n - 1 + e - d * j, n - 1) for j in range(e // d + 1)]


def series(n, m, d, top):
    return [sum(count(n, m, d, e)) for e in range(top + 1)]


def rank(rows):
    """The rank over the rationals."""
    rows = [[Fraction(x) for x in row] for row in rows]
    result = 0
    while rows:
        row = rows.pop()
        j = next((j for j, x in enumerate(row) if x), None)
        if j is not None:
            result += 1
            rows = [[y - other[j] / row[j] * x for x, y in zip(row, other)] for other in rows]
    return result


def binary_rank(rows):
    """The rank over F_2 of rows given as bit masks."""
    pivots = {}
    for row in rows:
        while row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def twenty_quadrics():
    n, m, D = 14, 20, 5
    K, nineteen = series(n, m, 2, D + 1), series(n, m - 1, 2, D)
    assert count(n, m, 2, D) == [8568, -11200, 2660]
    assert K == [1, 14, 85, 280, 470, 28, -1658]
    assert nineteen == [1, 14, 86, 294, 556, 322]

    # Section 2: the weights of the average.
    weights = [2 * (m - n) * k for k in K[:D - 1]] + [(D - 1) * K[D - 1], D * K[D]]
    assert weights == [12, 168, 1020, 3360, 1880, 140] and sum(weights) == n * K[D - 1] == 6580

    # Section 3: the lengths that balance the two maps, and the growth factor.
    length, block = 425, 21
    assert n * sum(K[:D]) == length * K[D] == 11900
    assert (block + 2) * nineteen[D - 2] == block * nineteen[D]
    assert D + m * block == length
    sigma = 1 + Fraction(nineteen[D - 1], nineteen[D - 2])
    assert 1 + Fraction(n, length) * sigma == Fraction(nineteen[D], nineteen[D - 2]) == Fraction(23, 21)


def two_hundred_quadrics():
    K = series(100, 200, 2, 14)
    assert min(K[:14]) > 0 >= K[14]


def five_cubes():
    """Five cubes of linear forms in three variables never span the 15 quartics.

    Five general linear forms are x, y, z, x + y + z and ax + by + z, up to scaling and a change
    of variables. The determinant of the 15 products has degree at most 9 in each of a and b,
    so it is identically zero if it vanishes on a 10 by 10 grid.
    """
    assert series(3, 5, 3, 4) == [1, 3, 6, 5, 0]
    quartics = list(combinations_with_replacement(range(3), 4))
    for a, b in product(range(10), repeat=2):
        rows = []
        for form in (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (a, b, 1):
            for variable in range(3):
                row = dict.fromkeys(quartics, 0)
                for term in product(range(3), repeat=3):
                    row[tuple(sorted(term + (variable,)))] += prod(form[j] for j in term)
                rows.append(row.values())
        assert rank(rows) < 15


def one_boolean_quadric():
    """The quotient by x1 x2 + ... + x11 x12 and the squares, in characteristic 2."""
    n = 12
    terms = [0b11 << j for j in range(0, n, 2)]

    def monomials(e):
        return [sum(1 << j for j in T) for T in combinations(range(n), e)] if e >= 0 else []

    actual, predicted = [], []
    for e in range(n):
        rows = [sum(1 << (u | t) for t in terms if not u & t) for u in monomials(e - 2)]
        actual.append(comb(n, e) - binary_rank(rows))
        predicted.append(comb(n, e) - (predicted[e - 2] if e >= 2 else 0))
    assert actual == [1, 12, 65, 208, 430, 584, 494, 208, 65, 12, 1, 0]
    assert predicted == [1, 12, 65, 208, 430, 584, 494, 208, 1, 12, 65, 0]


if __name__ == "__main__":
    for example in twenty_quadrics, two_hundred_quadrics, five_cubes, one_boolean_quadric:
        example()
        print(example.__name__, "ok")
