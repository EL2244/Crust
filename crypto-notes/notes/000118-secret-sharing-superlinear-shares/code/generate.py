#!/usr/bin/env python3
"""Writes a certificate for check.py to standard output.

Usage: python3 generate.py grid D [reversed] | latin m

With "reversed" the lines through each point are ordered by increasing slope,
so the sweeps no longer fit together; check.py rejects the output for D >= 2.
"""
import sys


def nested(P, L, order, K):
    """The inequalities along the sweep of each point and of each line."""
    for p in P:
        F = 0
        for l in order[p]:
            yield 1 << l, 1 << p, F, 0
            yield 1 << p, K(p, l), F | 1 << l, 1
            F = K(p, l)
        yield 1 << p, 1 << p, F, 1
    for l in L:
        F = 0
        for p in order[l]:
            yield 1 << l, K(p, l), F, 1
            F = K(p, l) | 1 << p
        yield 1 << l, 1 << l, F, 1


def grid(D, reverse=False):
    pts = [(x, y) for x in range(1, D + 1) for y in range(1, 2 * D * D + 1)]
    V = pts + [(a, b) for a in range(1, D + 1) for b in range(1, D * D + 1)]
    P, L = range(len(pts)), range(len(pts), len(V))
    height = lambda p, l: V[p][1] - V[l][0] * V[p][0] - V[l][1]
    order = {p: sorted((l for l in L if height(p, l) == 0), key=lambda l: V[l][0],
                       reverse=not reverse) for p in P}
    order.update({l: sorted((p for p in P if height(p, l) == 0), key=lambda p: -V[p][0])
                  for l in L})
    K = lambda p, l: sum(1 << q for q in P if V[q][0] > V[p][0] and height(q, l) >= 0)
    return nested(P, L, order, K)


def latin(m):
    Q, Y = (2 ** m - 1) << m, (2 ** m - 1) << 2 * m
    for a in range(m):
        p, q = 1 << a, 1 << (m + a)
        for b in range(m):
            r = (a + b) % m
            F = Q ^ 1 << (m + b) | (2 ** r - 1) << 2 * m
            yield 1 << (2 * m + r), p, F, 0
            yield 1 << (2 * m + r), 1 << (m + b), F | p, 1
        yield p, q, 0, 1
        yield p | q, Q ^ q, 0, 1
        yield p | q, p | q, Y | Q ^ q, 1


if __name__ == "__main__":
    if sys.argv[1:2] + sys.argv[3:] not in (["grid"], ["grid", "reversed"], ["latin"]) or len(sys.argv) < 3:
        sys.exit(__doc__)
    name, size = sys.argv[1], int(sys.argv[2])
    rows = grid(size, sys.argv[3:] == ["reversed"]) if name == "grid" else latin(size)
    print(name, size)
    for row in rows:
        print(*(format(w, "x") for w in row))
