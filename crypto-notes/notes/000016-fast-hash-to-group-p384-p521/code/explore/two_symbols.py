"""The two-symbol map on the conic y0^2 + 3t^2 = 12, and SwiftEC's conditions (writeup/design-space.md)."""
import random
from math import sqrt

import sympy as sp

from counted import Field
from curves import P256, P384, P521, Curve, distance, small_curves
from programs import two_symbols, two_symbols_x

rng = random.Random(2)

# g(x1) g(x2) g(x3) is a square on the surface X^2 + (3t^2 + 4a) Y^2 = -g(t).
a, b, t, X, Y = sp.symbols("a b t X Y")
g = lambda x: x**3 + a * x + b
b_on_surface = -(X**2 + (3 * t**2 + 4 * a) * Y**2) - t**3 - a * t
product = (g(X / (2 * Y) - t / 2) * g(-X / (2 * Y) - t / 2) * g(t + 4 * Y**2)).subs(b, b_on_surface)
root = g(t).subs(b, b_on_surface) * (X**2 - (8 * Y**3 + 3 * t * Y) ** 2)
assert sp.expand(64 * Y**6 * product - root**2) == 0
print("g(x1) g(x2) g(x3) = (g(t) (X^2 - (8Y^3 + 3tY)^2) / (8Y^3))^2")


def attempt(E, F, P, m, j):
    """One try of the inverse: m a field element, j in 0..3 (x1, x2, and two for x3)."""
    p, x = E.p, P[0]
    d = (1 + 3 * m * m) % p
    if d * m % p == 0:
        return None
    t, y0 = (2 - 6 * m * m) * E.inv(d) % p, -12 * m * E.inv(d) % p
    if j < 2:
        w = (2 * x + t) * (1 if j == 0 else -1)          # X = w*Y
        if (w * w - y0 * y0) % p == 0:
            return None
        square, Y = E.sqrt(-E.g(t) * E.inv(w * w - y0 * y0))
        X = w * Y
    else:
        square, Y = E.sqrt((x - t) * E.inv(4))
        square2, X = E.sqrt(y0 * y0 * Y * Y - E.g(t))
        if not square2 or (j == 3 and X * Y % p == 0):
            return None
        X = X if j == 2 else -X
    if not square:
        return None
    s = d * d * (X - y0 * Y) % p
    if j < 2 and (E.chi(E.g(t + 4 * Y * Y)) == 1 or (j == 0 and E.chi(E.g(-t - x)) == 1)):
        return None
    return next(((m, c) for c in (s, p - s) if F.point(two_symbols(F, m, c)) == P), None)


for E in (P256, P384, P521):
    F, p = Field(E), E.p
    edge = [0, 1, 2, p - 1, p - 2, (p + 1) // 2]
    inputs = [(m, s) for m in edge for s in edge] + [(rng.randrange(p), rng.randrange(p)) for _ in range(150)]
    tries = 0
    for m, s in inputs:
        P, (N, D) = F.point(two_symbols(F, m, s)), two_symbols(F, m, s, True)
        assert (P and P[0]) == two_symbols_x(E, m, s) and (P is None or (P[0] * int(D) - int(N)) % p == 0)
    for m, s in inputs[-100:]:
        P, found = F.point(two_symbols(F, m, s)), None
        while not found:
            found, tries = attempt(E, F, P, rng.randrange(p), rng.randrange(4)), tries + 1
    print(f"{E.name}: {len(inputs)} inputs; {F.cost(two_symbols, 5, 7)}; x only {F.cost(two_symbols, 5, 7, True)};"
          f" inverse {tries / 100:.1f} tries")

print("p, p mod 24, N, distance*sqrt(p), max |n(P) - p^2/N|/sqrt(p) over P != O, n(O)/p")
for E in small_curves([103, 131, 167, 199, 227, 271], rng):
    F, p = Field(E), E.p
    preimages = {}
    for m in range(p):
        for s in range(p):
            preimages.setdefault(F.point(two_symbols(F, m, s)), set()).add((m, s))
    for P in rng.sample(E.points()[1:], 8):
        found = [r for m in range(p) for j in range(4) if (r := attempt(E, F, P, m, j))]
        assert len(found) == len(set(found)) and set(found) == preimages[P]
    counts = {P: len(s) for P, s in preimages.items()}
    worst = max(abs(c - p * p / E.N) for P, c in counts.items() if P) / sqrt(p)
    assert len(counts) == E.N and worst <= 22 and counts[None] <= 4 * p + 2 * p
    print(p, p % 24, E.N, f"{distance(counts, E.N) * sqrt(p):.2f} {worst:.1f} {counts[None] / p:.2f}")


# SwiftEC needs p = 1 mod 3, a square discriminant, and one of nu+, nu- a square.
def conditions(E):
    disc = -16 * (4 * E.a**3 + 27 * E.b**2)
    if E.p % 3 != 1:
        return "p = 2 mod 3"
    r = E.sqrt(-3 * disc)[1] * E.inv(36)
    assert E.chi(disc) == 1
    return f"chi(nu+), chi(nu-) = {sorted(E.chi((-E.b + e * r) * E.inv(2)) for e in (1, -1))}"


def five_isogenous(E):
    """The codomain of a rational 5-isogeny, by Velu's formulas on a quadratic factor of psi_5."""
    x = sp.symbols("x")
    poly = lambda f: sp.Poly(f, x, modulus=E.p)
    a, b = E.a, E.b
    psi3 = poly(3 * x**4 + 6 * a * x**2 + 12 * b * x - a * a)
    psi4 = poly(x**6 + 5 * a * x**4 + 20 * b * x**3 - 5 * a * a * x**2 - 4 * a * b * x - 8 * b * b - a**3)
    psi5 = 32 * poly(x**3 + a * x + b) ** 2 * psi4 - psi3**3
    frob = lambda h: sp.Poly(sp.polys.galoistools.gf_pow_mod(
        [int(c) % E.p for c in h.all_coeffs()], E.p, [int(c) % E.p for c in psi5.all_coeffs()], E.p, sp.ZZ),
        x, modulus=E.p)
    kernel = sp.gcd(frob(frob(poly(x))) - poly(x), psi5).monic()
    assert kernel.degree() == 2
    _, c1, c0 = (int(c) for c in kernel.all_coeffs())
    s1, s2, s3 = -c1, c1 * c1 - 2 * c0, -c1**3 + 3 * c1 * c0
    F = Curve(E.p, a - 5 * (6 * s2 + 4 * a), b - 7 * (10 * s3 + 6 * a * s1 + 8 * b), E.N)
    assert F.mul(E.N, F.total(5)) is None
    return F


for E in (P256, P384, P521):
    print(f"SwiftEC on {E.name}: {conditions(E)}")
print(f"SwiftEC on the curve 5-isogenous to P-521: {conditions(five_isogenous(P521))}")
