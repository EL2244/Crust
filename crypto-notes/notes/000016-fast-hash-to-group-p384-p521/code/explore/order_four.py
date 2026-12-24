"""The order-4 map (writeup/design-space.md): identities, and the uniqueness at degree 4 by search."""
import itertools

import sympy as sp

from curves import Curve

z, s, a, b, A, s1, s2, e, C = sp.symbols("z s a b A s1 s2 e C")
B = -b / (4 * a)


def g(x):
    return x**3 + a * x + b


def zero(expr):
    return sp.cancel(sp.together(expr)) == 0


# X = A n/D with n = z^4 + 14 z^2 + 1 and D = z (1 + z)^2: D^3 g(X) is even only for A = B.
n, D = z**4 + 14 * z**2 + 1, z * (1 + z) ** 2
G = sp.expand(A**3 * n**3 + a * A * n * D**2 + b * D**3)
assert zero((G - G.subs(z, -z)) / 2 - z**3 * (z**2 + 1) * n * (4 * a * A + b))
q = B * ((s**2 + 14 * s + 1) ** 3 + a / B**2 * s * (1 - s) ** 4)
assert zero(G.subs(A, B) - B**2 * q.subs(s, z**2))
print("D^3 g(X) = B^2 q(z^2)")

# X is the first abscissa of simplified SWU with Z = -1, and X(-z) the second.
X, T = B * n / D, -((1 + z) / (1 - z)) ** 2
assert zero(X - 4 * B * (T**2 + T + 1) / (T**2 + T)) and zero(X.subs(z, -z) - T * X)
assert zero(g(T * X) - T**3 * g(X))
print("X(z), X(-z) are the two abscissas of simplified SWU at u = (1 + z)/(1 - z)")

# The Moebius map t -> 2 - m/(t + 2) has order 3 only for m = 16.
m, t = sp.symbols("m t")
step = lambda x: 2 - m / (x + 2)
cycle = sp.numer(sp.cancel(step(step(step(t))) - t))
assert sp.factor_list(sp.gcd_list(sp.Poly(cycle, t).coeffs()))[1] == [(m - 16, 1)]
print("order 3 forces m = 16")

# The sum of F and F o sigma has degree 8: abscissa of the chord through the two points.
Y2 = g(X)
ratio = sp.I * ((1 + z) / (1 - z)) ** 3                        # y(sigma Q)/y(Q)
assert zero(ratio**2 * Y2 - g(T * X))
chord = sp.cancel(sp.together(sp.expand((1 - ratio) ** 2) * Y2 / (X - T * X) ** 2 - X - T * X), extension=sp.I)
degree = max(sp.degree(c, z) for c in sp.fraction(chord))
assert degree == 8
print("degrees of F and F + F o sigma: 4,", degree)

# The pencil of conics in (s1, s2) = (x + x', x x') through the points (-e, e^2 + a), g(e) = 0.
conic = s2 * (s1 + 4 * B) - 4 * B * s1**2 + (C - 4 * B) * (s2 - s1**2 - a)
assert sp.rem(sp.expand(a * conic.subs({s1: -e, s2: e**2 + a})), g(e), e) == 0
disc = sp.factor(sp.discriminant(sp.expand(4 * conic.subs(s2, s1**2 / 4)), s1))
assert zero(disc + 432 * (a * C + b) * g(C))
assert zero(conic.subs({C: 4 * B, s1: X + T * X, s2: T * X**2}))
print("discriminant of the pencil on x = x':", disc)


# Search: all X = n/D over F_p of degree 2, 3 or 4 with poles of odd order at 0 and infinity
# such that g(X(z)) g(X(-z)) is a constant times a square.
def mul(f, h, p):
    out = [0] * (len(f) + len(h) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(h):
                out[i + j] += x * y
    return [c % p for c in out]


def is_square(f, p):
    """Is f, listed from the leading coefficient down, a constant times a square?"""
    i = pow(f[0], -1, p)
    f = [c * i % p for c in f]
    half, root = pow(2, -1, p), [1]
    for k in range(1, len(f) // 2 + 1):
        root.append((f[k] - sum(root[j] * root[k - j] for j in range(1, k))) * half % p)
    return len(f) % 2 == 1 and mul(root, root, p) == f


def value(f, x, p):
    r = 0
    for c in f:
        r = (r * x + c) % p
    return r


def coprime(f, h, p):
    while any(h):
        while h[0] == 0:
            h = h[1:]
        while len(f) >= len(h):
            c = f[0] * pow(h[0], -1, p)
            f = [(x - c * y) % p for x, y in zip(f, h + [0] * len(f))][1:]
        f, h = h, f
    return len(f) == 1


def denominators(d, p):
    """Monic D of degree d - 1 or d - 3 with a zero of odd order at 0, as lists of length d + 1.

    Cubics z^3 + c z^2 + c' z are taken up to scaling of z: c = 2, or c = 0 and c' = +-1.
    """
    for degree in (d - 1, d - 3):
        for order in range(1, degree + 1, 2):
            for middle in itertools.product(range(p), repeat=degree - order):
                if len(middle) == 2 and middle[0] != 2 and middle not in ((0, 1), (0, p - 1)):
                    continue
                if not middle or middle[-1]:
                    yield [0] * (d - degree) + [1, *middle] + [0] * order


def search(E, d):
    p, found = E.p, []
    pairs = range(1, (p + 1) // 2)
    for D in denominators(d, p):
        inv = {x: E.inv(value(D, x, p)) for x in range(1, p) if value(D, x, p)}
        usable = [x for x in pairs if x in inv and p - x in inv]
        D2 = mul(D, D, p)
        D3 = mul(D2, D, p)
        for n in itertools.product(range(p), repeat=d + 1):
            if not (n[0] and n[-1]):
                continue
            # The constant is -1, as the order at z = 0 is odd.
            if any(E.chi(E.g(value(n, x, p) * inv[x])) == E.chi(E.g(value(n, -x, p) * inv[p - x]))
                   for x in usable):
                continue
            n = list(n)
            G = [(x + E.a * y + E.b * w) % p
                 for x, y, w in zip(mul(mul(n, n, p), n, p), mul(n, D2, p), D3)]
            H = mul(G, D, p)
            while H[0] == 0:
                H = H[1:]
            minus = [c if k % 2 == 0 else -c % p for k, c in enumerate(H)]
            if is_square(mul(H, minus, p), p) and coprime(n, D, p):
                found.append((n, D))
    return found


def curves(p):
    """One curve of odd order with ab != 0 in each isomorphism class."""
    seen = set()
    for a0, b0 in itertools.product(range(1, p), repeat=2):
        isomorphic = frozenset((a0 * c**4 % p, b0 * c**6 % p) for c in range(1, p))
        if isomorphic not in seen and all((x**3 + a0 * x + b0) % p for x in range(p)):
            seen.add(isomorphic)
            yield Curve(p, a0, b0)


for E in [*curves(7), *itertools.islice(curves(11), 2)]:
    assert search(E, 2) == [] and search(E, 3) == []
    assert search(E, 4) == [([E.B, 0, 14 * E.B % E.p, 0, E.B], [0, 1, 2, 1, 0])]
    print(E.name, "N =", E.N, "degrees 2, 3: none; degree 4: X(z) only, up to scaling")
