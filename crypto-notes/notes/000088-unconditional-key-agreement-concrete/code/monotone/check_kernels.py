"""Checks the conditions (a) to (d) on the coefficients in Lemma 17.3, in exact arithmetic.

Entry d of the list "k" in kernels.json is the vector 2^(64 + floor(d/2)) k_d.
A polynomial is the list of its coefficients, starting with the constant term.
"""
import json
import sys
from fractions import Fraction
from itertools import zip_longest
from math import comb, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sphere(d):
    """The number of vertices at distance d from a vertex of the cubic tree."""
    return 1 if d == 0 else 3 * 2 ** (d - 1)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def covariance(k, d):
    """The sum over w of <k_dist(v,w), k_dist(v',w)>, for v and v' at distance d."""
    if d == 0:
        return sum(sphere(i) * dot(x, x) for i, x in enumerate(k))
    total = 0
    for j in range(d + 1):
        # The vertices w at distance i from the path whose nearest vertex on it is number j.
        for i in range(len(k) - max(j, d - j)):
            count = 2 ** i if i == 0 or j in (0, d) else 2 ** (i - 1)
            total += count * dot(k[j + i], k[d - j + i])
    return total


def combine(terms):
    """The linear combination of polynomials given by pairs (coefficient, polynomial)."""
    return [sum(c) for c in zip_longest(*([a * x for x in p] for a, p in terms), fillvalue=0)]


def multiply(p, q):
    return combine((a, [0] * i + q) for i, a in enumerate(p))


def sum_of_squares(terms):
    return combine((a, multiply(p, p)) for a, p in terms)


def walk_polynomials(length):
    """The polynomials S_0, S_1, ... that count non-backtracking walks."""
    S = [[1], [0, 1], [-3, 0, 1]]
    while len(S) < length:
        S.append(combine([(1, [0] + S[-1]), (-2, S[-2])]))
    return S


def positive(p, end):
    """Returns True only if p is positive between 0 and end."""
    n = len(p) - 1
    b = [Fraction(a) * end ** i / comb(n, i) for i, a in enumerate(p)]
    denominator = lcm(*(x.denominator for x in b))
    b = [int(x * denominator) for x in b]
    return bernstein_positive([sum(comb(j, i) * b[i] for i in range(j + 1))
                               for j in range(n + 1)], 30)


def bernstein_positive(b, depth):
    """Halves the interval (de Casteljau) until all Bernstein coefficients are positive."""
    if min(b) > 0:
        return True
    if depth == 0 or b[0] <= 0 or b[-1] <= 0:
        return False
    left, right = [], []
    while b:
        left.append(b[0] << len(b))
        right.append(b[-1] << len(b))
        b = [x + y for x, y in zip(b, b[1:])]
    return bernstein_positive(left, depth - 1) and bernstein_positive(right[::-1], depth - 1)


def edge_inequality(p, t, alpha, beta):
    """Condition (c). By symmetry and homogeneity it suffices to take s = 1 and 0 <= s' <= 1."""
    ends = sorted({0, 1} | {min(a / b, b / a) for a, b in zip(p, p[1:])})
    for low, high in zip(ends, ends[1:]):
        # For s' = low + x in this interval, both sides are polynomials in x.
        terms = [(alpha, [1 + low, 1]), (beta, [1 - low, -1])]
        for tail, head in (([1, 0], [low, 1]), ([low, 1], [1, 0])):
            terms.append((-1 / (3 * p[0] ** 2 * t[0]), tail))
            for d in range(1, len(p)):
                step = combine([(1 / p[d], head), (-1 / p[d - 1], tail)])
                if 2 * step[0] + (high - low) * step[1] > 0:
                    terms.append((-2 ** (d - 1) / t[d], step))
        if not positive(sum_of_squares(terms), high - low):
            return False
    return True


def check(data, Lambda):
    """Returns the truth values of the conditions (a) to (d)."""
    R = data["R"]
    b1, b2, sigma, alpha, beta = (Fraction(data[name]) for name in ("b1", "b2", "sigma", "alpha", "beta"))
    p, t = ([Fraction(x) for x in data[name]] for name in "pt")
    k = [[Fraction(x, 2 ** (64 + d // 2)) for x in vector] for d, vector in enumerate(data["k"])]
    assert len(k) <= 60 and all(len(x) == 3 for x in k)
    assert len(p) == len(t) == R + 2 and min(p + t + [sigma, alpha, beta]) > 0
    assert 0 < 2 * b2 < 1 and 0 < b1 < 1 + b2 and 3 * 2 ** (R + 1) <= 2 * 10 ** 8 * sigma ** 2

    rho = [Fraction(1), b1 / (1 + b2)]
    while len(rho) <= 2 * R + 2:
        rho.append(b1 * rho[-1] - b2 * rho[-2])
    cov = [covariance(k, d) for d in range(2 * R + 3)]
    close = all(abs(cov[d] - rho[d] - (d == 0) * sigma ** 2) <= Fraction(1, 10 ** 14)
                for d in range(2 * R + 3))
    below = all(p[i] * p[j] * sum(t[:l + 1]) <= cov[i + j - 2 * l]
                for i in range(R + 2) for j in range(R + 2) for l in range(min(i, j) + 1))

    S = walk_polynomials(len(k))
    T = [combine((abs(k[d][a]), S[d]) for d in range(len(k))) for a in range(3)]
    product = multiply([3 * (alpha + beta), alpha - beta], sum_of_squares((1, x) for x in T))
    slack = combine([(Lambda, [1]), (-1, product)])
    return close, below, edge_inequality(p, t, alpha, beta), positive(slack, 3) and positive(slack, -3)


if __name__ == "__main__":
    kernels = {data["row"]: data for data in json.loads((HERE / "kernels.json").read_text())}
    all_ok = True
    for row in json.loads((HERE / "constants.json").read_text()):
        assert kernels[row["row"]]["R"] == row["R"]
        results = check(kernels[row["row"]], row["Lambda"])
        print(f"row {row['row']}, R = {row['R']}, Lambda = {row['Lambda']}:",
              ", ".join(f"({name}) {'PASS' if ok else 'FAIL'}" for name, ok in zip("abcd", results)))
        all_ok &= all(results)
    sys.exit(0 if all_ok else 1)
