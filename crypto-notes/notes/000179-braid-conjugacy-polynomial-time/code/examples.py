#!/usr/bin/env python3
"""Recomputes the examples in Part I of the paper, and stops if a check fails.

A braid is a list of non-zero integers, in which -2 stands for the inverse of
sigma_2. Its last letter acts first. A curve is the list of its 3n - 3 normal
coordinates: the upward rays from pegs 1..n, the segments between neighbouring
pegs, and the downward rays from pegs 2..n-1.
"""
from collections import defaultdict
from decimal import Decimal, getcontext
from math import log2


def split(v):
    """The rays up, the segments and the rays down. An end peg has only one ray."""
    n = len(v) // 3 + 1
    return v[:n], v[n:2*n - 1], [v[0]] + v[2*n - 1:] + [v[n - 1]]


def flip(e, a, b, c, d):
    """The other diagonal of a quadrilateral with diagonal e and sides a, b, c, d."""
    return max(a + c, b + d) - e


def swap(i, u, s, d):
    """Swaps pegs i and i + 1 (counted from 0) counterclockwise."""
    U, S, D = u[:], s[:], d[:]
    U[i] = D[i] = u[i + 1]
    U[i + 1] = D[i + 1] = d[i]
    if i > 0:
        S[i - 1] = flip(u[i], s[i - 1], s[i], u[i + 1], u[i - 1])
        D[i] = flip(s[i - 1], S[i - 1], s[i], d[i], d[i - 1])
    if i + 2 < len(u):
        S[i + 1] = flip(d[i + 1], s[i], s[i + 1], d[i + 2], d[i])
        U[i + 1] = flip(s[i + 1], S[i + 1], s[i], u[i + 1], u[i + 2])
    return U, S, D


def act(braid, v):
    u, s, d = split(v)
    for letter in reversed(braid):
        if letter > 0:
            u, s, d = swap(letter - 1, u, s, d)
        else:  # the mirror image
            d, s, u = swap(-letter - 1, d, s, u)
    return u + s + d[1:-1]


def inverse(braid):
    return [-letter for letter in reversed(braid)]


def edge_curves(n):
    """For each edge, the curve that surrounds it. The puncture at infinity is 0."""
    edges = ([{0, i} for i in range(1, n + 1)] + [{i, i + 1} for i in range(1, n)]
             + [{0, i} for i in range(2, n)])
    return [[0 if x is e else len(x & e) for x in edges] for e in edges]


def around(i, n):
    """The round curve around pegs i and i + 1."""
    return edge_curves(n)[n + i - 1]


def drawing(v):
    """Numbers the crossings of v with the line of pegs from left to right.

    Returns the gap in which each lies (gap g has g pegs on its left), and the
    pairings of the crossings by the arcs above and below the line.
    """
    u, s, d = split(v)
    counts = [u[0]] + s + [u[-1]]
    gap = [g for g, count in enumerate(counts) for _ in range(count)]
    pairings = []
    for rays in ([0] + u + [0], [0] + d + [0]):
        pairing, unpaired = {}, []
        for p, g in enumerate(gap):
            if 2 * (p - sum(counts[:g])) < rays[g] + counts[g] - rays[g + 1]:
                q = unpaired.pop()
                pairing[p], pairing[q] = q, p
            else:
                unpaired.append(p)
        pairings.append(pairing)
    return gap, pairings


def towers(v, transversal):
    """Cuts v at a set of crossings, and groups the parts into parallel families.

    The key of a family is (side of departure, gaps visited, side of arrival).
    """
    gap, pairings = drawing(v)
    families = defaultdict(list)
    for start in transversal:
        for first in (0, 1):
            path, side = [start, pairings[first][start]], first
            while path[-1] not in transversal:
                side = 1 - side
                path.append(pairings[side][path[-1]])
            gaps = tuple(gap[p] for p in path)
            if (first, gaps, side) < (side, gaps[::-1], first):  # one direction only
                families[first, gaps, side].append(path)
    return families


def loop(key, n):
    """The coordinates of the loop of a tower that comes back on the other side."""
    side, gaps, _ = key
    rays = [[0] * n, [0] * n]
    for a, b in zip(gaps, gaps[1:]):
        for peg in range(min(a, b), max(a, b)):
            rays[side][peg] += 1
        side = 1 - side
    return rays[0] + [gaps[1:].count(g) for g in range(1, n)] + rays[1][1:-1]


def combine(weights, vectors):
    return [sum(w * x for w, x in zip(weights, xs)) for xs in zip(*vectors)]


def check_relations(n=6):
    for c in edge_curves(n):
        v = act([1, -4, 2, 2, -3, 5, -2, 4, 3, -1], c)
        for i in range(1, n):
            assert act([i, -i], v) == v
            for j in range(i + 1, n):
                left, right = ([i, j, i], [j, i, j]) if j == i + 1 else ([i, j], [j, i])
                assert act(left, v) == act(right, v)


def three_pegs():
    """Figure 1."""
    curves = [act([1, -2] * j, around(2, 3)) for j in range(4)]
    assert curves[3] == [8, 13, 5, 5, 8, 3]
    return curves


def matching_towers():
    """Figure 3: iterated curves of f and of f' = sigma_2 f sigma_2^-1."""
    f, phi = [1, -2], [2]
    v = act(f * 3, around(1, 3))
    w = act((phi + f + inverse(phi)) * 3, act(phi, around(1, 3)))
    panels, loops = [], []
    for curve in (v, w):  # the transversal is the edge between pegs 2 and 3
        transversal = [p for p, g in enumerate(drawing(curve)[0]) if g == 2]
        families = towers(curve, transversal)
        assert sorted(map(len, families.values())) == [3, 5, 5]
        loops += [loop(key, 3) for key in families if key[0] != key[2]]
        panels.append((curve, transversal, families))
    assert len(loops) == 2 and act(phi, loops[0]) == loops[1]
    return panels, loops


def bottleneck(f):
    """Example 3.1. Yields t and the ratio of the two sides after t iterations."""
    # Row i of P is meant to express f(g[i]) in terms of the g[j].
    g = [act(f, around(i, 8)) for i in range(1, 8)]
    P = []
    for i in range(1, 8):
        weights = [int(j == i) for j in range(9)]
        for j in map(abs, reversed(f)):
            weights[j] += weights[j - 1] + weights[j + 1]
        P.append(weights[1:8])
    images = [act(f, v) for v in g]
    assert images == [combine(row, g) for row in P]

    # Each coordinate of f is a maximum of linear forms (see the example's footnote).
    # So if f is additive on the sum of the g[i], it is linear on the cone that they span.
    assert act(f, combine([1] * 7, g)) == combine([1] * 7, images)

    # So f maps that cone into itself by P.
    weights = combine(combine(P[0], P), P)
    v = act(f * 4, around(1, 8))
    assert v == combine(weights, g)
    yield "4", v[7] / v[0]

    # The later iterates, by repeated squaring. Nothing is subtracted, so a squaring
    # costs about one bit of precision.
    getcontext().prec = 200
    P = [[Decimal(x) for x in row] for row in P]
    weights = [1, 0, 0, 0, 0, 0, 0]
    for j in range(1, 146):
        weights = combine(weights, P)  # the iterate number 2^j, up to scale
        P = [combine(row, P) for row in P]
        scale = max(map(max, P))
        P = [[x / scale for x in row] for row in P]
        if j in (100, 130, 140, 145):
            v = combine(weights, g)
            yield f"2^{j}", float(v[7] / v[0])


if __name__ == "__main__":
    check_relations()
    print("Figure 1:", *three_pegs())
    print("Figure 3: towers of widths 5, 5, 3; sigma_2 takes {} to {}"
          .format(*matching_towers()[1]))
    f = [1, -2] * 100 + [7, -6] * 100 + [3, 5, -4]
    print(f"Example 3.1: {len(f)} letters")
    for t, ratio in bottleneck(f):
        print(f"  {t:>5} iterations: right/left = {ratio:.3g} = 2^{log2(ratio):.1f}")
