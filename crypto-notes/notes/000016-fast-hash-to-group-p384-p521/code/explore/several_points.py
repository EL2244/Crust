"""Several points from nested roots, and the twelfth-root map (writeup/design-space.md)."""
import random
from collections import Counter
from itertools import combinations, product
from math import prod, sqrt

from counted import Field
from curves import P384, distance, law, small_curves
from programs import fourth_root_shared, halves, icart, twelfth_root

rng = random.Random(12)

# (p * beta^2, c) at leading order: beta bounds the nontrivial Fourier coefficients, c their sum of squares.
TOTAL, SECOND, ICART = (4, 1), (100, 2), (144, 1)


def lemma(points):
    """Leading constant of the bound on distance*sqrt(p) for independent points X_0, ..., X_k."""
    total = 0
    for size in range(2, len(points) + 1):
        for W in combinations(range(len(points)), size):
            total += min(points[j][0] * prod(points[i][1] for i in W if i != j) for j in W)
    return sqrt(total) / 2


print(f"constant, fourth root, 2 points to 1: {lemma([TOTAL, SECOND]):.2f}")
print(f"constant, twelfth root, 3 points to 2: {lemma([TOTAL, SECOND, ICART]):.2f}")
print(f"constant, two fourth roots, 4 points to 3: {lemma([TOTAL, SECOND] * 2):.2f}")
print(f"constant, two sixth roots, 4 points to 3: {lemma([TOTAL, ICART] * 2):.2f}")


def define(E, t, u, v):
    P1, P2 = halves(E, u, v)
    return E.add(P1, P2), E.add(icart(E, t), P2)


def printed(E, t, u, v):
    """The listing as printed, with q of line 3."""
    p, t, v = E.p, t or 1, v or 1
    T = t * t
    A = 2 * t * (1 - 4 * E.b * T + 18 * T**2 - 27 * T**4) % p
    s = E.g(E.X0 + E.ETA * u * u) * v * v % p
    q = E.q(s)
    R = s * q * q % p
    D = A**7 * R * R % p
    G = pow(D * A * R, (p - 23) // 24, p) * D % p
    i = G**3 * A * R * R % p
    z = s * q * i * i % p
    sq = (z * z - s) % p == 0
    r, z, d = (-z * i if E.odd(u) else z * i), (z if sq else -z), (G * i * R if sq else -G * i * R)
    P2 = E.second(sq, z, r)
    P3 = E.affine(1 + 6 * T * t * d, 3 * t + (9 * T * T - 1) * d, 2 * t * d)
    return E.add(E.first(sq, u, z * E.inv(v)), P2), E.add(P3, P2)


def run(F, t, u, v):
    out = tuple(F.point(P) for P in twelfth_root(F, t, u, v))
    assert out == printed(F.E, t, u, v)
    return out


F, p = Field(P384), P384.p
edge = [0, 1, 2, p - 1, (p + 1) // 2]
inputs = list(product(edge, repeat=3)) + [tuple(rng.randrange(p) for _ in range(3)) for _ in range(300)]
for t, u, v in inputs:
    assert run(F, t, u, v) == define(P384, t, u, v)
print(f"P-384: twelfth-root program equals its definition on {len(inputs)} inputs")
print(f"P-384: {F.cost(twelfth_root, 5, 7, 9)} for two points, {F.cost(fourth_root_shared, 5, 7)} for one")
for E in small_curves([23, 47], rng):
    F = Field(E)
    for t, u, v in product(range(E.p), repeat=3):
        assert run(F, t, u, v) == define(E, t, u, v)
    print(f"{E.name}: twelfth-root program equals its definition on all inputs")


def pairs(E, logs):
    return Counter((logs[P], logs[Q]) for P, Q in law(lambda u, v: halves(E, u, v), range(E.p), range(E.p)).elements())


print("twelfth root: p, N, all pairs reached, distance*sqrt(p)")
for E in small_curves([71, 167, 191], rng):
    logs, N = E.logs(), E.N
    I = Counter(logs[icart(E, t)] for t in range(E.p))
    H = Counter()
    for (a, b), i in pairs(E, logs).items():
        for c, j in I.items():
            H[(a + b) % N, (c + b) % N] += i * j
    print(E.p, N, len(H) == N * N, f"{distance(H, N * N) * sqrt(E.p):.2f}")

print("two fourth roots: p, N, all triples reached, distance*sqrt(p)")
for E in small_curves([31, 47, 59], rng):
    logs, N = E.logs(), E.N
    J, H = pairs(E, logs), Counter()
    for (a, b), i in J.items():
        for (c, d), j in J.items():
            H[(a + b) % N, (c + b) % N, (d + b) % N] += i * j
    print(E.p, N, len(H) == N**3, f"{distance(H, N**3) * sqrt(E.p):.2f}")
