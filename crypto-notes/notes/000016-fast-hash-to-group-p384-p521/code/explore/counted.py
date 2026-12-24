"""Straight-line programs over F_p with operation counts, for curves with a = -3.

M is a product, S a squaring, C a product by a constant of the curve; A counts
additions, subtractions and negations, and m products by small integers.
"""
from collections import Counter


class Element:
    __slots__ = ("v", "F")

    def __init__(self, v, F):
        self.v, self.F = v % F.p, F

    def _op(self, kind, v):
        self.F.counts[kind] += 1
        return Element(v, self.F)

    def __add__(self, o):
        return self._op("A", self.v + int(o))

    def __sub__(self, o):
        return self._op("A", self.v - int(o))

    def __rsub__(self, o):
        return self._op("A", int(o) - self.v)

    def __neg__(self):
        return self._op("A", -self.v)

    def __mul__(self, o):
        if isinstance(o, int):
            assert abs(o) <= 256
            return self._op("m", self.v * o)
        constant = isinstance(o, Constant) or isinstance(self, Constant)
        return self._op("C" if constant else "M", self.v * o.v)

    __radd__, __rmul__ = __add__, __mul__

    def __int__(self):
        return self.v

    def sq(self):
        return self._op("S", self.v * self.v)

    def power(self, e):
        return self._op("power", pow(self.v, e, self.F.p))

    def equals(self, o):
        return self.v == int(o) % self.F.p

    def odd(self):
        return bool(self.v & 1)

    def is_square(self):
        self.F.counts["symbol"] += 1
        return self.F.E.chi(self.v) != -1


class Constant(Element):
    __slots__ = ()


class Field:
    """The base field of a curve, with the constants of the specification."""

    def __init__(self, E):
        assert (E.a + 3) % E.p == 0
        self.E, self.p, self.counts = E, E.p, Counter()
        for name in ("b", "ETA", "X0", "X1", "B", "K", "SQRT2"):
            setattr(self, name, Constant(getattr(E, name), self))
        self.BINV = Constant(E.inv(E.B), self)
        # ROOT on q/B in place of q returns r/KAPPA and SIGN*z.
        self.SIGN = E.chi(E.B)
        kappa = pow(E.B * E.B, E.k4, E.p) * E.inv(E.B)
        self.KAPPA, self.KAPPA2 = Constant(kappa, self), Constant(kappa * E.SQRT2, self)

    def __call__(self, v):
        return Element(v, self)

    def cmov(self, u, v, c):
        """v if c, else u."""
        kind = Constant if isinstance(u, Constant) and isinstance(v, Constant) else Element
        return kind(int(v if c else u), self)

    def cneg(self, u, c):
        return self.cmov(u, -u, c)

    def g(self, x):
        return (x.sq() - 3) * x + self.b

    def add(self, P, Q):
        """The complete addition of Renes, Costello and Batina for a = -3: 12M + 2C."""
        (X1, Y1, Z1), (X2, Y2, Z2) = P, Q
        xx, yy, zz = X1 * X2, Y1 * Y2, Z1 * Z2
        xy = (X1 + Y1) * (X2 + Y2) - (xx + yy)
        xz = (X1 + Z1) * (X2 + Z2) - (xx + zz)
        yz = (Y1 + Z1) * (Y2 + Z2) - (yy + zz)
        t = (xz - zz * self.b) * 3
        zz3 = zz * 3
        w = (xz * self.b - zz3 - xx) * 3
        m = xx * 3 - zz3
        plus, minus = yy + t, yy - t
        return xy * plus - yz * w, plus * minus + m * w, yz * minus + xy * m

    def point(self, P):
        return self.E.affine(*(int(c) for c in P))

    def cost(self, program, *inputs):
        """The products of one run, as text."""
        self.counts.clear()
        program(self, *inputs)
        return "{M}M + {S}S + {C}C".format_map(self.counts)


def chain(steps):
    """Evaluates an addition chain on exponents.

    Each step (name, a, k, b) sets x[name] = x[a]^(2^k) * x[b], or x[a]^(2^k) if b is None;
    x[1] is the base. Returns the last exponent, the squarings and the products.
    """
    x, S, M = {1: 1}, 0, 0
    for name, a, k, b in steps:
        x[name] = (x[a] << k) + (0 if b is None else x[b])
        S, M = S + k, M + (b is not None)
    return x[name], S, M
