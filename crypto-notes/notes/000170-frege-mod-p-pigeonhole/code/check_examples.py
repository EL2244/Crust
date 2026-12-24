#!/usr/bin/env python3
"""Checks the small examples of the paper, over F_2: the table of ranks, the padded
fake solutions, the inductive step of the design, and the first n at which the explicit
lower bound exceeds the size of the formula.  Standard library only."""
from itertools import combinations, count, permutations, product
from math import comb, isqrt, log2

def matchings(m, n, k):
    for R in combinations(range(1, m + 1), k):
        for C in permutations(range(1, n + 1), k):
            yield frozenset(zip(R, C))

def times_u(s, m, n):
    """The nonzero products x_s * u_v, each as a list of monomials."""
    R = [i for i in range(1, m + 1) if all(i != a for a, _ in s)]
    C = [j for j in range(1, n + 1) if all(j != b for _, b in s)]
    for i in R: yield [s] + [s | {(i, j)} for j in C]
    for j in C: yield [s] + [s | {(i, j)} for i in R]

def ranks(m, n):
    """rho[k, k'] = dim B_k - dim(B_k meet I_k').  The monomials are a basis of B."""
    level = [list(matchings(m, n, k)) for k in range(n + 1)]
    index, dimB = {}, []
    for L in level:
        for s in L: index[s] = len(index)
        dimB.append(len(index))
    pivots, rho = {}, {}
    for kk in range(n + 4):
        for s in (level[kk - 1] if 1 <= kk <= n + 1 else []):
            for row in times_u(s, m, n):
                v = sum(1 << index[t] for t in row)
                while v and v.bit_length() in pivots: v ^= pivots[v.bit_length()]
                if v: pivots[v.bit_length()] = v
        for k in range(kk + 1):
            d = dimB[min(k, n)]
            rho[k, kk] = d - sum(b <= d for b in pivots)
    return rho

def gap(s, m, n):
    """The gap of a good matching, and None for any other matching."""
    h = {}
    for i, j in sorted(s):
        h[i, j] = 1 + max([v for (a, b), v in h.items() if b < j], default=0)
    for (i, j), v in h.items():
        if i - 1 - sum(a < i for a, _ in s) < v or j - 1 - sum(b < j for _, b in s) < v: return None
    return n - len(s) - max(h.values(), default=0)

for m, n in [(5, 5), (6, 5), (7, 5)]:
    rho = ranks(m, n)
    G = [[g for s in matchings(m, n, k) if (g := gap(s, m, n)) is not None] for k in range(n + 1)]
    print(f"{m} x {n}")
    for D in range(3): print(f"  rho(k,k+{D})", [rho[k, k + D] for k in range(n + 2)])
    print("  good of size k", [len(g) for g in G], " with gap >= 1", [sum(x >= 1 for x in g) for g in G])
    assert all(rho[k, k] <= sum(map(len, G[:k + 1])) for k in range(n + 1))
    if m == n + 2: assert all(rho[k, k + 1] >= sum(x >= 1 for x in G[k]) for k in range(n + 1))

def vanishes(points, vertices, D):
    """Does the sum of the evaluations at these matchings vanish on I_D?  Cells are pairs of vertices."""
    for s in {frozenset(c) for P in points for k in range(D) for c in combinations(P, k)}:
        for v in vertices:
            if sum(s <= P and all(v not in e for e in P) for P in points) % 2: return False
    return True

def functional(blocks, rows0, col0):
    parts = [[list(zip(R, p)) for p in permutations(C)] for R, C in blocks] + [[[(i, col0)] for i in rows0]]
    return [frozenset((i, -j) for part in ch for i, j in part) for ch in product(*parts)]

pts, V = functional([((4, 5), (2, 3))], (1, 2, 3), 1), list(range(1, 6)) + list(range(-3, 0))
assert len(pts) == 6 and vanishes(pts, V, 2) and not vanishes(pts, V, 3)
assert sum((4, -2) in P for P in pts) == 3
print("5 x 3: the six seatings vanish on I_2 and are 1 on a monomial of degree 1")

V = list(range(1, 9)) + list(range(-6, 0))
for blocks, mu in [([((1, 2, 3), (1, 2, 3)), ((4, 5), (4, 5))], [(2, 3), (3, 2), (5, 5)]),
                   ([((1, 2, 3), (1, 2, 4)), ((4, 5), (3, 5))], [(2, 4), (3, 2), (5, 5)])]:
    pts = functional(blocks, (6, 7, 8), 6)
    assert len(pts) == 36 and vanishes(pts, V, 4) and not vanishes(pts, V, 5)
    assert sum({(i, -j) for i, j in mu} <= P for P in pts) % 2 == 1 and gap(mu, 8, 6) == 1
print("8 x 6: both functionals vanish on I_4 and are 1 on their monomial of degree 3")

def step(points, vertices):
    """One inductive step of the design for p = 2.  Unused colors contribute a power of 3, which is 1."""
    out = set()
    for P in points:
        opts = [[[frozenset({(v, 0), (v, c)})] for c in (1, 2, 3)] for v in vertices if all(v not in e for e in P)]
        for v, w in P:
            opts.append([[frozenset({(v, 0), (v, c)}), frozenset({(w, 0), (w, c)})]
                         + [frozenset({(v, i), (w, i)}) for i in (1, 2, 3) if i != c] for c in (1, 2, 3)])
        for ch in product(*opts): out ^= {frozenset(e for part in ch for e in part)}
    return list(out), [(v, i) for v in vertices for i in range(4)]

pts, vs = [frozenset()], ["v"]
for s in (1, 2):
    pts, vs = step(pts, vs)
    assert len(pts) % 2 == 1 and vanishes(pts, vs, 2 ** s - 1) and not vanishes(pts, vs, 2 ** s)
    print(f"design of degree {2 ** s - 1}: {len(vs)} vertices, {len(pts)} matchings")

def size(n, functional):
    """The number of symbols in PHP or FPHP with n + 1 pigeons.  A binary clause has 5 symbols."""
    return (n + 1) * (2 * n - 1) + 5 * n * comb(n + 1, 2) + functional * 5 * (n + 1) * comb(n, 2)

def threshold(C, functional):
    """The least n at which sqrt(2^t / 4n) exceeds the size of the formula, for p = 2, d = 3, a = c = 1.
    For each s the best choice is the least n allowed and the largest t with C t^4 < 2^s.
    Larger values of C, a or c only raise the result."""
    for s in count(1):
        n, t = (7 * 4 ** s) ** 6, isqrt(isqrt((2 ** s - 1) // C))
        if 2 ** t > 4 * n * size(n, functional) ** 2: return s, n

# C = R + 8 in the proof of the rank theorem, and R is at least 23, the size of the MOD_p axiom.
for C in (1, 31):
    for name, functional in (("PHP", 0), ("FPHP", 1)):
        s, n = threshold(C, functional)
        assert n > 2 ** 600
        print(f"explicit bound, C = {C}: first exceeds the size of {name} at s = {s}, n = 2^{log2(n):.1f}")
