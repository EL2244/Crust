#!/usr/bin/env python3
"""The sign-gyration numbers of a step RS -> SR, and of a word acting on a polynomial matrix.

All entries are integers of either sign. The method is described in README.md.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, prod

def mul(A, B): return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]
def identity(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def binomial(x, i): return prod(range(x - i + 1, x + 1)) // factorial(i)

# Section 11: a step. An entry is (0, i, j) for R[i][j] or (1, i, j) for S[i][j].

def circuits(R, S, k):
    """The circuits of length k, as lists of 2k entries."""
    out = [[[j for j, x in enumerate(row) if x] for row in M] for M in (R, S)]
    walks = [[i] for i in range(len(R))]
    for p in range(2 * k):
        walks = [v + [j] for v in walks for j in out[p % 2][v[-1]] if p < 2 * k - 1 or j == v[0]]
    return [[(p % 2, v[p], v[p + 1]) for p in range(2 * k)] for v in walks]

@lru_cache(maxsize=None)
def orders(n, x):
    """The relative orders of n choices among x parallel edges, each with the number of ways to get it."""
    return [(p, binomial(x, max(p) + 1)) for p in product(range(n), repeat=n)
            if len(set(p)) == max(p) + 1 and binomial(x, max(p) + 1)]

def paths(R, S, entries):
    """One list of edges along the given entries for each relative order, with its multiplicity."""
    uses = Counter(entries)
    for choice in product(*(orders(n, (R, S)[side][i][j]) for (side, i, j), n in uses.items())):
        labels = {entry: iter(p) for entry, (p, _) in zip(uses, choice)}
        yield [(*entry[1:], next(labels[entry])) for entry in entries], prod(ways for _, ways in choice)

def orbit(path, start):
    """A periodic point and its shifts, in RS if start is 0 and in SR if it is 1."""
    path = path[start:] + path[:start]
    word = [(i, k, j, x, y) for (i, j, x), (_, k, y) in zip(path[::2], path[1::2])]
    return [word[r:] + word[:r] for r in range(len(word))]

def is_base_point(path):
    first, *others = orbit(path, 0)
    return all(first < other for other in others)

def sgc(R, S, m):
    """The sign-gyration number modulo m of the step from RS to SR."""
    total = 0
    for circuit in circuits(R, S, m):
        for p, ways in paths(R, S, circuit):
            if is_base_point(p):
                image = orbit(p, 1)
                total -= ways * image.index(min(image))
    k = m
    while k % 2 == 0:
        k //= 2
        for first, second in product(circuits(R, S, k), repeat=2):
            for both, ways in paths(R, S, first + second):
                p, q = both[:2 * k], both[2 * k:]
                if is_base_point(p) and is_base_point(q) and orbit(p, 0) < orbit(q, 0):
                    total += ways * (m // 2) * (min(orbit(p, 1)) > min(orbit(q, 1)))
    return total % m

def half_turn(k, m):
    """The coordinate of the relation s_k in Z/m."""
    return m // 2 if m in [k << i for i in range(1, m)] else 0

def vanishes(R, S, o):
    """Whether the step has class 0. The orbit counts o[1], o[2], ... must include every missing period."""
    missing = [m for m in range(2, len(o)) if not o[m]]
    reachable = {tuple(sgc(R, S, m) for m in missing)}
    for k in range(1, len(o)):
        if o[k] >= 2:
            reachable |= {tuple((x + half_turn(k, m)) % m for x, m in zip(c, missing)) for c in reachable}
    return any(not any(c) for c in reachable)

# Section 12: a word. A matrix over Z[t] is the list of its coefficients, cut off after degree m.

def recoding(G, k, y, w, m):
    """The number of multiplying I - G on the left by I + t^k y w, summed over the 2k steps."""
    n, d = len(y), m + k
    def coefficient(l, i, j): return G[l][i][j] - (l == k) * y[i] * w[j] if 1 <= l <= m else 0    # of G_0
    def row(f): return [f(j, s) for j in range(n) for s in range(d)]
    old = [row(lambda j, r: (j, r) == (i, s - 1) if s else coefficient(r + 1, i, j))
           for i in range(n) for s in range(d)]
    enter = row(lambda i, s: 0 if s else y[i])
    total = 0
    for p in range(1, k + 1):
        S = [a + [x] + [0] * (p - 1) for a, x in zip(old, enter)] + [[0] * (n * d) + z for z in identity(p)[1:]]
        before = row(lambda j, s: w[j] * (s == k - p))
        after = row(lambda j, s: sum(w[i] * coefficient(s - k + p, i, j) for i in range(n)))
        total += sgc(identity(len(S)) + [after], S, m) - sgc(identity(len(S)) + [before], S, m)
    return total % m

def sgc_of_word(word, N, m):
    """sgc_m(P, I; N), where N(0) = I and P is a list of letters (i, j, coefficients of the entry)."""
    N, inverse, total = [[list(row) for row in M] for M in N], identity(len(N[0])), 0    # inverse of N(0)
    for i, j, entry in reversed(word):
        for k, c in enumerate(entry[:m + 1]):
            if k == 0:
                for row in inverse: row[j] -= c * row[i]
            elif c:
                G = [[[-x for x in row] for row in mul(inverse, M)] for M in N]
                total += recoding(G, k, [c * row[i] for row in inverse], N[0][j], m)
            for l in range(k, m + 1):
                N[l][i] = [x + c * z for x, z in zip(N[l][i], N[l - k][j])]
    return total % m
