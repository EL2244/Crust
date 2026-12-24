"""The sixth-root map (writeup/design-space.md): program, chains, distance, inverse."""
import random
from collections import Counter
from math import log2, sqrt

import sympy as sp

from counted import Field, chain
from curves import P384, P521, character_sums, distance, law, small_curves
from programs import icart, invert_total, sixth_root

rng = random.Random(6)
define = lambda E, t, u: E.add(icart(E, t), E.total(u))


def bound(p, N, sharp=False):
    """Proposition 2.12 of proofs.md with 4p + 5 or 2p + 62 sqrt(p) + 21 collisions of Icart's map."""
    c = 2 + 62 / sqrt(p) + 21 / p if sharp else 4 + 5 / p
    return (2 * sqrt(p) + sqrt(2)) * sqrt(N / p * c - 1) / (2 * p)


# The fibres of Icart's map are the roots of a quartic; its resolvent cubic is 6(Z + x)(Z^2 - 1) - g(x).
t1, t2, t3, x, y, b, Z = sp.symbols("t1 t2 t3 x y b Z")
t4 = -t1 - t2 - t3
_, _, P, Q, R = sp.Poly(sp.prod(Z - t for t in (t1, t2, t3, t4)), Z).all_coeffs()
resolvent = lambda z, P, Q2, R: z**3 - P * z**2 - 4 * R * z + 4 * P * R - Q2
assert sp.expand(resolvent(t1 * t2 + t3 * t4, P, Q**2, R)) == 0
g = x**3 - 3 * x + b
cubic = resolvent(2 * Z / 3, -2 * x / 3, 4 * g / 81, sp.Rational(1, 9))
assert sp.expand(81 * cubic / 4 - (6 * (Z + x) * (Z**2 - 1) - g)) == 0
print("resolvent cubic of 9t^4 - 6xt^2 + 2yt + 1: 6(Z + x)(Z^2 - 1) - g(x)")


def attempt(E, P, t, j):
    u = invert_total(E, E.add(P, E.neg(icart(E, t))), j)
    return None if u is None else (t, u)


def runs(lengths, step):
    """Chain steps for (2^(step*k) - 1)/(2^step - 1), k in lengths, each from the one before."""
    return [(b, a, step * (b - a), b - a) for a, b in zip(lengths, lengths[1:])]


p = P384.p
R = runs([1, 2, 3, 6, 12, 15, 16, 32, 48, 96, 112, 127], 2) + [("a", 127, 34, 16), ("a", "a", 63, 48)]
ones = runs([1, 2, 3, 6, 12, 15, 30, 60, 120, 240, 255], 1)
ones29 = runs([1, 2, 4, 8, 16, 24, 28, 29, 57, 85, 170, 255], 1)
for name, exponent, steps in (
    ("P-384 (p+1)/12", (p + 1) // 12, R + [("a", "a", 1, 1), ("a", "a", 30, None)]),
    ("P-384 (p-23)/24", (p - 23) // 24, R + [("a", "a", 25, 12), ("a", "a", 4, 2), ("a", "a", 1, 15)]),
    ("P-384 (p+1)/8", (p + 1) // 8,
     ones + [("a", 255, 31, 30), ("a", "a", 2, 2), ("a", "a", 64, 1), ("a", "a", 29, None)]),
    ("P-384 (p-7)/8", (p - 7) // 8,
     ones29 + [("a", 255, 29, 28), ("a", "a", 4, 4), ("a", "a", 93, 29)]),
    ("P-521 (p-7)/8", (P521.p - 7) // 8, runs([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 516, 518], 1)),
):
    e, S, M = chain(steps)
    assert e == exponent
    print(f"chain {name}: {S}S + {M}M")

F = Field(P384)
edge = [0, 1, 2, 3, p - 1, p - 2, (p - 1) // 2, (p + 1) // 2]
inputs = [(t, u) for t in edge for u in edge] + [(rng.randrange(p), rng.randrange(p)) for _ in range(500)]
for t, u in inputs:
    assert F.point(sixth_root(F, t, u)) == define(P384, t, u)
print(f"P-384: program equals Icart + total branch on {len(inputs)} inputs; {F.cost(sixth_root, 5, 7)}")
for sharp in (False, True):
    d = bound(p, P384.N, sharp)
    print(f"P-384: distance bound 2^{log2(d):.2f}, times sqrt(p) {d * sqrt(p):.3f}")
tries = 0
for t, u in inputs[:300]:
    P, found = define(P384, t, u), None
    while not found:
        found, tries = attempt(P384, P, rng.randrange(p), rng.getrandbits(1)), tries + 1
    assert define(P384, *found) == P
print(f"P-384: inverse, {tries / 300:.2f} tries on average over 300 points")

for E in small_curves([71, 83, 107, 167], rng):
    F, p = Field(E), E.p
    preimages = {}
    for t in range(p):
        for u in range(p):
            P = F.point(sixth_root(F, t, u))
            assert P == define(E, t, u)
            preimages.setdefault(P, set()).add((t, u))
    for P in rng.sample(E.points(), 12) + [None]:
        found = [r for t in range(p) for j in (0, 1) if (r := attempt(E, P, t, j))]
        assert len(found) == len(set(found)) and set(found) == preimages[P]
    print(f"{E.name}: program equals definition on all inputs; tries match preimages one to one")

print("p, p mod 24, N, distance*sqrt(p), bound*sqrt(p), sup|S_total|/sqrt(p), collisions(Icart)/p")
for E in small_curves([167, 191, 227, 263, 311, 359, 419, 503, 647, 719], rng):
    p, N, logs = E.p, E.N, E.logs()
    I, T = law(lambda t: icart(E, t), range(p)), law(E.total, range(p))
    H = Counter()
    for P, i in I.items():
        for Q, j in T.items():
            H[(logs[P] + logs[Q]) % N] += i * j
    sup, coll = max(abs(s) for s in character_sums(E, T)[1:]), sum(c * c for c in I.values())
    assert len(H) == N and sup <= 2 * sqrt(p) + sqrt(2) and coll <= 4 * p + 5 and max(T.values()) <= 2
    for t in range(1, p):
        X, Y = icart(E, t)
        assert (9 * t**4 - 6 * X * t * t + 2 * Y * t + 1) % p == 0
    assert distance(H, N) <= bound(p, N)
    print(p, p % 24, N, f"{distance(H, N) * sqrt(p):.2f} {bound(p, N) * sqrt(p):.2f} {sup / sqrt(p):.2f} {coll / p:.2f}")
