"""Choices inside the fourth-root map (writeup/design-space.md): signs, first maps, forms, residues of p."""
import random
from math import sqrt

from counted import Field
from curves import P256, P384, P521, distance, law, small_curves
from programs import (fourth_root_affine, fourth_root_forward, fourth_root_printed, fourth_root_shared,
                      odd_first, swu_first)

rng = random.Random(4)
FORMS = fourth_root_printed, fourth_root_shared, fourth_root_forward


def affine_differs(F, u, v):
    """The affine form returns the point, or (0, 0)."""
    P, Q = tuple(int(c) for c in fourth_root_affine(F, u, v)), F.E.fourth_root(u, v)
    assert P in (Q, (0, 0))
    return Q is not None and P != Q


def other_first_maps(F, u, v):
    """The two variants against their definitions; both give the identity where the radicand is 0."""
    E, p = F.E, F.p
    d = (u**4 - u * u) % p
    for program, h in ((odd_first, u * E.q(u * u)), (swu_first, d * ((4 * E.B * (d + 1)) ** 3 - E.b * d * d))):
        want = None
        if h * v % p:
            square, z, r = E.root(h * v * v % p)
            y = z * E.inv(v)
            if program is odd_first:
                first = E.affine(*plus_point(E, u if square else -u, y))
            else:
                x, y, r = 4 * E.B * (d + 1) * E.inv(d), y * E.inv(d * d), -r if E.odd(u) else r
                first = E.affine(x, y, 1) if square else E.affine(-u * u * x, u**3 * y, 1)
            want = E.add(first, E.second(square, z, r))
        assert F.point(program(F, u, v)) == want


def plus_point(E, z, w):
    """F+(z, w) in homogeneous coordinates."""
    return E.B * (z**4 + 14 * z * z + 1) * z * (1 + z), E.B * w, z * z * (1 + z) ** 3


for E in (P256, P384, P521):
    F, p = Field(E), E.p
    edge = [0, 1, 2, p - 1, p - 2]
    inputs = [(u, v) for u in edge for v in edge] + [(rng.randrange(p), rng.randrange(p)) for _ in range(100)]
    for s in (1, -1):                                  # the poles of the second map
        us = [u for u in range(40) if E.chi(s * E.g(E.X0 + E.ETA * u * u)) == 1][:5]
        inputs += [(u, E.sqrt(s * E.inv(E.g(E.X0 + E.ETA * u * u)))[1]) for u in us]
    for u, v in inputs:
        assert {F.point(form(F, u, v)) for form in FORMS} == {E.fourth_root(u, v)}
        other_first_maps(F, u, v)
        affine_differs(F, u, v)
    assert not any(affine_differs(F, u, v) for u, v in inputs[25:125])
    print(f"{E.name}: three forms agree on {len(inputs)} inputs")
for program in FORMS + (fourth_root_affine, odd_first, swu_first):
    print(f"{program.__name__}: {F.cost(program, 5, 7)}")
for E in small_curves([47, 71, 79], rng):
    F, lost = Field(E), 0
    for u in range(E.p):
        for v in range(E.p):
            assert {F.point(form(F, u, v)) for form in FORMS} == {E.fourth_root(u, v)}
            lost += affine_differs(F, u, v)
    print(f"{E.name}: three forms agree on all inputs; the affine form loses {lost / E.p:.1f}p of them")


def variant(E, sign, symbol=False):
    """The map with r negated when sign(u, v, w) holds; with symbol, s is made a square first."""
    table = {s: E.root(s) for s in range(1, E.p)}
    second = {s: E.second(*table[s]) for s in table}

    def f(u, v):
        v = v or 1
        h = E.g(E.X0 + E.ETA * u * u)
        s = h * v * v * (E.chi(h) if symbol else 1) % E.p
        _, z, r = table[s]
        P2 = E.neg(second[s]) if sign(u, v, r * E.q(s)) else second[s]
        return E.add(E.first(E.chi(h) == 1, u, z * E.inv(v)), P2)
    return f


print("distance*sqrt(p): p, p mod 16, parity of u, parity(w) = parity(u), no sign, parity of v,"
      " with a symbol, odd first map, SWU first map")
for E in small_curves([127, 151, 167, 191, 223, 239], rng):
    F, p = Field(E), E.p
    maps = [variant(E, lambda u, v, w: E.odd(u)), variant(E, lambda u, v, w: E.odd(u) != E.odd(w)),
            variant(E, lambda u, v, w: False), variant(E, lambda u, v, w: E.odd(v)),
            variant(E, lambda u, v, w: E.odd(u), symbol=True),
            lambda u, v: F.point(odd_first(F, u, v)), lambda u, v: F.point(swu_first(F, u, v))]
    laws = [law(f, range(p), range(p)) for f in maps]
    assert laws[0] == law(E.fourth_root, range(p), range(p)) and all(len(c) == E.N for c in laws)
    print(p, p % 16, " ".join(f"{distance(c, E.N) * sqrt(p):.2f}" for c in laws))
print(f"bounds: {sqrt(2):.2f} {sqrt(2):.2f} {sqrt(5):.2f} none {sqrt(2):.2f} {5 * sqrt(5):.1f} {5 * sqrt(2):.2f}")

print("any a, odd order, all residues: curve, p mod 16, N, all points reached, distance*sqrt(p)")
for E in small_curves([103, 107, 127, 131, 139, 151, 163, 191], rng, a=None, prime_order=False):
    c = law(E.fourth_root, range(E.p), range(E.p))
    assert len(c) == E.N
    print(E.name, E.p % 16, E.N, True, f"{distance(c, E.N) * sqrt(E.p):.2f}")
