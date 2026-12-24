#!/usr/bin/env python3
"""The reduction of the paper's Section 3, on a small graph with exactly one triangle.

The reduction multiplies only masks by blocks, and Eve sees only masked matrices. Together they find the triangle.
"""
import random
from functools import reduce
from itertools import product as tuples
from operator import xor

k, s, m = 6, 8, 3  # blocks in a class, vertices in a block, length of Alice's list
n = k * s
BITS, MODULUS = 18, 1 << 18 | 1 << 9 | 1  # the field with 2^18 elements


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
        if a >> BITS:
            a ^= MODULUS
    return r


def dot(row, column):
    return reduce(xor, map(mul, row, column))


def add(A, B):
    return [list(map(xor, a, b)) for a, b in zip(A, B)]


def product(A, B):
    return [[dot(row, column) for column in zip(*B)] for row in A]


def diagonal(A, B):
    """The diagonal of AB, which takes only s^2 operations."""
    return list(map(dot, A, zip(*B)))


def block(A, I, J):
    return [row[J * s:(J + 1) * s] for row in A[I * s:(I + 1) * s]]


def graph():
    """Three adjacency matrices with exactly one triangle, and its vertex in the first class."""
    x, y = ([[int(random.random() < 0.15) for _ in range(n)] for _ in range(n)] for _ in range(2))
    paths = [[sum(x[i][j] * y[j][l] for j in range(n)) for l in range(n)] for i in range(n)]
    z = [[int(paths[i][l] == 0) for i in range(n)] for l in range(n)]
    i, l = random.choice([(i, l) for i in range(n) for l in range(n) if paths[i][l] == 1])
    z[l][i] = 1
    return x, y, z, i


def eve(X, Y, Z, u, values, place):
    """The obvious attack: compute every value."""
    F = list(map(xor, u, diagonal(product(X, Y), Z)))
    return F.index(values[place]) if values[place] in F else 0


def reduction(x, y, z):
    U, V, W = ([[random.getrandbits(BITS) for _ in range(s)] for _ in range(s)] for _ in range(3))
    theta, *lam = (random.getrandbits(BITS) for _ in range(s + 1))
    values = [theta ^ lam[i] for i in random.sample(range(s), m - 1)]
    place, shift = random.randrange(m), random.randrange(s)
    values.insert(place, theta)

    def rename(v):
        return [v[i ^ shift] for i in range(s)]

    # All the matrix products. None depends on more than two blocks.
    pairs = list(tuples(range(k), repeat=2))
    Uy = {p: product(U, block(y, *p)) for p in pairs}
    Vz = {p: product(V, block(z, *p)) for p in pairs}
    YW = {p: product(add(block(y, *p), V), W) for p in pairs}
    print(f"{len(Uy) + len(Vz) + len(YW)} matrix products for {k ** 3} triples of blocks")

    for I, J, L in tuples(range(k), repeat=3):
        bx, by, bz = block(x, I, J), block(y, J, L), block(z, L, I)
        X = add([[lam[i] * bit for bit in bx[i]] for i in range(s)], U)
        Y, Z = add(by, V), add(bz, W)
        # XYZ = Dxyz + (Uy)z + X(Vz) + X(YW)
        cross = zip(diagonal(Uy[J, L], bz), diagonal(X, Vz[L, I]), diagonal(X, YW[J, L]))
        u = [theta ^ lam[i] ^ a ^ b ^ c for i, (a, b, c) in enumerate(cross)]
        i = shift ^ eve(rename(X), Y, [rename(row) for row in Z], rename(u), values, place)
        if any(bx[i][j] and by[j][l] and bz[l][i] for j in range(s) for l in range(s)):
            return I * s + i


if __name__ == "__main__":
    *matrices, vertex = graph()
    found = reduction(*matrices)
    print(f"The triangle is at vertex {vertex}, and the reduction finds vertex {found}.")
    assert found == vertex
