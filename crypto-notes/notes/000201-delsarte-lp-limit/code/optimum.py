#!/usr/bin/env python3
"""An optimal solution of Delsarte's program at length N and even distance d.

Usage: python3 optimum.py N d J

The simplex method runs in high-precision floating point on the inequalities
B_1, ..., B_J >= 0 alone. Its final basis is then solved again in rational
arithmetic, and the program checks that the solution satisfies all N
inequalities and that a dual solution has the same value. If J was too small,
that check fails.

Only even weights are used. For even d this loses nothing: deleting a coordinate
and adding a parity bit works for feasible sequences just as it does for codes.
"""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb, log2


def krawtchouk(N, w):
    """The coefficients of (1+t)^(N-w) (1-t)^w."""
    K = [1, N - 2 * w]
    for j in range(1, N):
        K.append(((N - 2 * w) * K[j] - (N - j + 1) * K[j - 1]) // (j + 1))
    return K


def final_basis(K, weights, J):
    """The weights w at which A_w may be positive, and the j at which B_j = 0."""
    getcontext().prec = 3 * J
    rows = [("B", j) for j in range(1, J + 1)]
    columns = [("A", w) for w in weights]
    T = [[Decimal(-K[w][j]) / K[0][j] for w in weights] + [Decimal(1)] for _, j in rows]
    T.append([Decimal(-1)] * len(weights) + [Decimal(0)])
    while gains := [c for c in range(len(weights)) if T[J][c] < 0]:
        # Of the pivots available, take the one that increases the size most.
        steps = [(*min((T[r][-1] / T[r][c], r) for r in range(J) if T[r][c] > 0), c) for c in gains]
        _, r, c = min(steps, key=lambda s: s[0] * T[J][s[2]])
        scale, T[r][c] = 1 / T[r][c], Decimal(1)
        T[r] = [x * scale for x in T[r]]
        for i in range(J + 1):
            if i != r:
                factor, T[i][c] = T[i][c], Decimal(0)
                T[i] = [x - factor * y for x, y in zip(T[i], T[r])]
        rows[r], columns[c] = columns[c], rows[r]
    return sorted(w for k, w in rows if k == "A"), sorted(j for k, j in columns if k == "B")


def solve(M):
    """Solves a square system, given with its right-hand side as the last column."""
    M = [[Fraction(x) for x in row] for row in M]
    for c in range(len(M)):
        r = next(r for r in range(c, len(M)) if M[r][c])
        M[c], M[r] = M[r], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        M = [row if i == c else [x - row[c] * y for x, y in zip(row, M[c])] for i, row in enumerate(M)]
    return [row[-1] for row in M]


N, d, J = map(int, sys.argv[1:])
assert d > 0 and d % 2 == 0
weights = range(d, N + 1, 2)
K = {w: krawtchouk(N, w) for w in (0, *weights)}
support, tight = final_basis(K, weights, J)

A = dict(zip(support, solve([[K[w][j] for w in support] + [-K[0][j]] for j in tight])))
dual = dict(zip(tight, solve([[K[w][j] for j in tight] + [-1] for w in support])))
A[0] = dual[0] = 1
size = sum(A.values())
assert min(A.values()) >= 0 and all(sum(A[w] * K[w][j] for w in A) >= 0 for j in range(N + 1))
assert min(dual.values()) >= 0 and all(sum(dual[j] * K[w][j] for j in dual) <= 0 for w in weights)
assert size == sum(dual[j] * K[0][j] for j in dual)

bits = log2(size.numerator) - log2(size.denominator)
print(f"# N = {N}, d = {d}: the optimum is 2^{bits:.4f}, of rate {bits / N:.4f}")
print("# each weight w > 0 with A_w > 0, and A_w divided by its binomial value |A| binom(N,w) / 2^N")
for w in support:
    if A[w]:
        print(w, f"{float(A[w] / size * 2**N / comb(N, w)):.6g}")
