"""The law of the fourth-root map: writeup/proofs.md, sections 2.2 to 2.5.

Exhaustive on small curves (any a, all classes of p mod 16 with p = 3 mod 4): the second point
against its definition over F_p(i), the factorisation under an arbitrary sign rule, the character
sums and the distance.
"""
import random
from collections import Counter
from math import sqrt

from curves import character_sums, distance, law, small_curves


class Gauss:
    """F_p(i)."""

    def __init__(self, p, re, im=0):
        self.p, self.re, self.im = p, re % p, im % p

    def __add__(self, o):
        return Gauss(self.p, self.re + o.re, self.im + o.im)

    def __mul__(self, o):
        return Gauss(self.p, self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def inv(self):
        n = pow(self.re**2 + self.im**2, -1, self.p)
        return Gauss(self.p, self.re * n, -self.im * n)


def trace(E, z, w):
    """Q + conj(Q) for Q = F+(iz, zeta w), or None where the chord is vertical or a tangent."""
    p, c = E.p, E.inv(E.SQRT2)
    zeta = Gauss(p, c, c) if p % 8 == 7 else Gauss(p, -c, c)
    G = lambda re, im=0: Gauss(p, re, im)
    e = G(1, z)
    x = G(E.B * (z**4 - 14 * z * z + 1)) * (G(0, z) * e * e).inv()
    y = G(E.B * w) * zeta * (G(-z * z) * e * e * e).inv()
    if x.im == 0:
        return None
    slope = y.im * E.inv(x.im)
    x3 = slope * slope - 2 * x.re
    return x3 % p, (slope * (x.re - x3) - y.re) % p


def halves(E):
    """a[e](Q), half the fibres of phi_e over u != 0, and b[e](Q), the fibres of F_e over z != 0."""
    p, a, b = E.p, {True: Counter(), False: Counter()}, {True: Counter(), False: Counter()}
    for u in range(1, p):
        square, y = E.sqrt(E.g(E.X0 + E.ETA * u * u))
        for sign in (1, -1):
            a[square][E.first(square, u, sign * y)] += 1
    for e in a:
        assert set(a[e].values()) == {2}
        a[e] = Counter(a[e].keys())
    for s in range(1, p):
        square, z, r = E.root(s)
        assert square == (E.chi(s) == 1) and E.chi(z * E.q(s)) == 1
        for sign in (1, -1):
            P = E.second(square, z, sign * r)
            b[square][P] += 1
            if not square and (T := trace(E, z, sign * r * E.q(s))):
                assert T == P
    return a, b


def small(E, rng):
    p, N = E.p, E.N
    a, b = halves(E)
    assert [2 * sum(a[e].values()) for e in a] == [p - 3, p + 1]
    assert [sum(b[e].values()) for e in b] == [p - 1, p - 1]
    assert max(b[True].values()) <= 4 and max(b[False].values()) <= 8
    product = Counter()
    for e in a:
        for P in a[e]:
            for Q, k in b[e].items():
                product[E.add(P, Q)] += k
    assert product == law(E.fourth_root, range(1, p), range(1, p))

    rule = {s: rng.choice((1, -1)) for s in range(1, p)}

    def other_rule(u, v):
        s = E.g(E.X0 + E.ETA * u * u) * v * v % p
        square, z, r = E.root(s)
        r *= rule[s] * (-1) ** u
        return E.add(E.first(square, u, z * E.inv(v)), E.second(square, z, r))

    assert product == law(other_rule, range(1, p), range(1, p))

    top = {e: max(map(abs, character_sums(E, a[e])[1:])) for e in a}
    assert top[True] <= sqrt(p) + 2 and top[False] <= sqrt(p) + 1e-9
    c = {e: sum(k * k for k in b[e].values()) for e in b}
    bound = ((sqrt(p) + 2) * sqrt(N * c[True] - (p - 1) ** 2)
             + sqrt(p) * sqrt(N * c[False] - (p - 1) ** 2)) / (2 * p * p) + (2 * p - 1) / p**2
    whole = law(E.fourth_root, range(p), range(p))
    delta = distance(whole, N)
    assert len(whole) == N and delta <= bound
    print(f"{E.name:22} p mod 16 = {p % 16:2}  max |sum|/sqrt p {top[True] / sqrt(p):.2f} {top[False] / sqrt(p):.2f}"
          f"  c/p {c[True] / p:.2f} {c[False] / p:.2f}  Delta*sqrt p {delta * sqrt(p):.2f}")


rng = random.Random(16)
for E in small_curves([103, 107, 127, 131, 151, 163, 191, 199, 211, 223, 239, 251], rng, a=None):
    small(E, rng)
for E in small_curves([103, 127, 151, 191, 223, 271, 311], rng):
    small(E, rng)
