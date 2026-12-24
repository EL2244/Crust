"""Inputs on which a formula is exceptional, as labelled pairs of field elements."""
import functools
import itertools

import baselines
import derive
import fourth_root
from isogeny import roots, swiftec_constants


def listed(f):
    """f as a list, computed once."""
    return functools.cache(lambda E: list(f(E)))


def first(f, start=2):
    """The first value other than None of f(start), f(start + 1), ..."""
    return next(r for k in itertools.count(start) if (r := f(k)) is not None)


def derive_lines(E):
    """Halves on the two degenerate lines."""
    good = lambda s: E.is_square(E.g(E.X0 - E.ETA * s * s))
    for odd in (0, 1):
        yield f"s = 0, t = 2^200 + {odd}", derive.unmix(E, 0, 2**200 + odd)
    for want, odd in itertools.product((True, False), (0, 1)):
        k = first(lambda k: k if k & 1 == odd and good(2**200 + k) == want else None)
        yield f"s = 2^200 + {k}, t = 0", derive.unmix(E, 2**200 + k, 0)


def with_s(E, s):
    """The first u > 1 for which g(x) v^2 = s has a solution, and that v."""
    def solve(u):
        sq, v = E.sqrt(E.div(s, E.g(E.X0 + E.ETA * u * u)))
        return (u, v) if sq else None
    return first(solve)


def fourth_root_unused_zero(E):
    """Pairs with s a square and 1 - s = +-4z, where the term l + 4z of the other branch can vanish."""
    return [with_s(E, s) for s in roots([1, -18, 1], E.p)]


def fourth_root_poles(E):
    for label, values in (("s = 1", [1]), ("s = -1", [-1]), ("s^2 + 14 s + 1 = 0", roots([1, 14, 1], E.p))):
        for s in values:
            u, v = with_s(E, s)
            yield from ((label, pair) for pair in ((u, v), (E.p - u, v), (u, E.p - v)))
    for square, bit in itertools.product((True, False), (0, 1)):
        kind = "s a square" if square else "s not a square"
        yield f"u = 0, v = {2 + bit}", (0, 2 + bit)
        yield f"P1 = -P2, {kind}", first(
            lambda s: fourth_root.attempt(E, None, s, bit) if E.is_square(s) == square else None)

        def double(s):
            P2 = fourth_root.second(E, s)[2]
            P = E.add(P2, P2)
            return fourth_root.attempt(E, E.neg(P) if bit else P, s, bit) if E.is_square(s) == square else None
        yield f"P1 = P2, {kind}", first(double)
        yield f"v = 0, {kind}", (first(lambda u: u if u & 1 == bit and E.is_square(E.g(E.X0 + E.ETA * u * u)) == square else None), 0)


def sswu_exceptions(E):
    """The elements u with Z^2 u^4 + Z u^2 = 0."""
    return roots([0, 1, 0, baselines.sswu_z(E)], E.p)


@listed
def sswu_coincidences(E):
    """Pairs (u0, u1) with a candidate abscissa in common. With w = Z u^2 the candidates are b/3 times
    (w^2 + w + 1) / (w^2 + w) and (w^2 + w + 1) / (w + 1)."""
    Z = baselines.sswu_z(E)
    for u0 in [*range(2, 8), *sswu_exceptions(E)]:
        x1, x2 = baselines.sswu_candidates(E, u0)
        for x in (x1, x2):                            # all u1 with the first or the second candidate x
            c = E.div(3 * x, E.b)
            for f in ([1, 0, Z * (1 - c), 0, Z * Z * (1 - c)], [1 - c, 0, Z * (1 - c), 0, Z * Z]):
                yield from (pair for u1 in roots(f, E.p) for pair in ((u0, u1), (u1, u0)))


def sixth_root_collisions(E):
    """Pairs (t, u) whose two points are equal or opposite, in either case of the total branch."""
    for case in (0, 1):
        def solve(t):
            x = baselines.icart(E, t)[0]
            sq, u = E.sqrt(E.div(E.ETA, E.X1 - x) if case else E.div(x - E.X0, E.ETA))
            return (t, u) if sq else None
        t, u = first(solve)
        yield from ((t, u), (t, E.p - u), (E.p - t, u))


def two_symbols_poles(E):
    """Pairs (m, s) with m = 0, s = 0, 1 + 3 m^2 = 0, 1 - 3 m^2 = 0, or s^2 = +-(1 + 3 m^2)^4 g(t)."""
    p = E.p
    yield from itertools.product([0, *roots([1, 0, 3], p), *roots([1, 0, -3], p)], (0, 1, 2))
    for m in range(1, 9):
        d = 1 + 3 * m * m
        s = E.sqrt(d**4 * E.g(E.div(2 - 6 * m * m, d)))[1]
        yield from ((m, 0), (m, s), (m, p - s))


@listed
def swiftec_poles(E):
    """Pairs (u, t) with Z = 0, Y = 0, X = 0, or a coefficient of the parametrisation 0."""
    c, p = swiftec_constants(E), E.p
    for u in range(8):
        h, X0, Y0 = 3 * u * u + 4 * c.a, c.X[0] + c.X[1] * u + c.X[2] * u * u, c.Y[0] + c.Y[1] * u
        for f in ([h, 0, 1], [-Y0 * h, -2 * X0, Y0], [-X0 * h, 2 * h * Y0, X0], [-h, 0, 1]):
            yield from ((u, t) for t in roots(f, p))
    for f in ([4 * c.a, 0, 3], c.X, c.Y):
        yield from itertools.product(roots(f, p), (0, 1, 2))
