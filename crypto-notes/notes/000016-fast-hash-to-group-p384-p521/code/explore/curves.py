"""Curves y^2 = x^3 + ax + b over F_p, p = 3 mod 4, of odd order, and the maps of this note.

Plain integers, written for exhaustive runs over small fields. A point is a pair
(x, y); the identity is None. Names follow writeup/spec.md, with the constants
given for any a with ab != 0 (writeup/proofs.md, section 1).
"""
import cmath
from collections import Counter


def is_prime(n):
    """Deterministic below 3.3e24; a strong probable-prime test to 13 bases above."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    if n in bases:
        return True
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


class Curve:
    def __init__(self, p, a, b, order=None, name=None):
        assert p % 4 == 3 and p > 3 and a * b % p and (4 * a**3 + 27 * b * b) % p
        self.p, self.a, self.b = p, a % p, b % p
        self.name = name or f"p={p} a={a} b={b}"
        self._chi = None
        if p < 1 << 20:
            self._chi = [-1] * p
            self._chi[0] = 0
            for x in range(1, (p + 1) // 2):
                self._chi[x * x % p] = 1
        self.N = order or p + 1 + sum(self.chi(self.g(x)) for x in range(p))
        assert self.N % 2 == 1
        self.tau = p + 1 - self.N
        # The order-3 map: x = X0 + ETA*W, W -> 1 - 1/W.
        square, self.ETA = self.sqrt((-4 * a**3 - 27 * b * b) * self.inv(9 * a * a))
        assert square
        if self.chi(self.ETA) != 1:
            self.ETA = p - self.ETA
        self.X0 = (-3 * b * self.inv(2 * a) - self.ETA * self.inv(2)) % p
        self.X1 = (self.X0 + self.ETA) % p
        # The second half of the fourth-root map.
        self.B = -b * self.inv(4 * a) % p
        self.K = a * self.inv(self.B * self.B) % p
        self.SQRT2 = self.sqrt(2)[1]              # a root of 2 (p = 7 mod 8) or of -2
        self.k4 = (p + 1) // 8 if p % 8 == 7 else (3 * p - 1) // 8

    # Field.
    def inv(self, x):
        return pow(x, -1, self.p)

    def chi(self, x):
        """The Legendre symbol, with chi(0) = 0."""
        if self._chi:
            return self._chi[x % self.p]
        r = pow(x, (self.p - 1) // 2, self.p)
        return -1 if r == self.p - 1 else r

    def sqrt(self, x):
        """SQRT of the specification: (is x a square, x^((p+1)/4))."""
        y = pow(x, (self.p + 1) // 4, self.p)
        return (y * y - x) % self.p == 0, y

    def odd(self, x):
        return x % self.p & 1

    # Group.
    def g(self, x):
        return ((x * x + self.a) * x + self.b) % self.p

    def on_curve(self, P):
        return P is None or (P[1] * P[1] - self.g(P[0])) % self.p == 0

    def neg(self, P):
        return P and (P[0], -P[1] % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None or Q is None:
            return P or Q
        if P[0] == Q[0]:
            if (P[1] + Q[1]) % p == 0:
                return None
            slope = (3 * P[0] * P[0] + self.a) * self.inv(2 * P[1])
        else:
            slope = (P[1] - Q[1]) * self.inv(P[0] - Q[0])
        x = (slope * slope - P[0] - Q[0]) % p
        return x, (slope * (P[0] - x) - P[1]) % p

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            R = self.add(R, R)
            if bit == "1":
                R = self.add(R, P)
        return R

    def affine(self, X, Y, Z):
        """The point (X : Y : Z); fails on (0 : 0 : 0) and off the curve."""
        X, Y, Z = X % self.p, Y % self.p, Z % self.p
        if Z == 0:
            assert X == 0 and Y != 0
            return None
        i = self.inv(Z)
        P = X * i % self.p, Y * i % self.p
        assert self.on_curve(P)
        return P

    def points(self):
        """All points, the identity first (small fields)."""
        out = [None]
        for x in range(self.p):
            square, y = self.sqrt(self.g(x))
            if square:
                out += [(x, y), (x, self.p - y)]
        return out

    def logs(self):
        """Discrete logarithms of all points to a generator, or None if none is found (small fields)."""
        for x in range(20):
            square, y = self.sqrt(self.g(x))
            if square:
                table, P = {None: 0}, (x, y)
                while P is not None:
                    table[P] = len(table)
                    P = self.add(P, (x, y))
                if len(table) == self.N:
                    return table

    # Maps.
    def total(self, t):
        """The total branch: lines 3 to 5 of DERIVE with W = t^2."""
        x = self.X0 + self.ETA * t * t
        square, y = self.sqrt(self.g(x))
        if square:
            return self.affine(x, -y if self.odd(t) else y, 1)
        return self.affine((self.X1 * t * t - self.ETA) * t, y, t**3)

    def good(self, s):
        return self.chi(self.g(self.X0 - self.ETA * s * s)) == 1

    def derive(self, s, t):
        """Lines 1 to 5 of DERIVE, on the mixed pair (s, t)."""
        if not self.good(s):
            return self.total(t)
        W = -s * s
        y = self.sqrt(self.g(self.X0 + self.ETA * W))[1]
        if self.odd(t):
            y = -y
        if self.odd(s):
            return self.affine((self.X1 * W - self.ETA) * s, y, W * s)
        return self.affine(self.X0 + self.ETA * W, y, 1)

    def q(self, s):
        """Line 3 of the fourth-root map."""
        l = 1 - s
        return self.B * ((l * l + 16 * s) ** 3 + self.K * s * l**4) % self.p

    def root(self, s):
        """ROOT(s, q(s)): (is s a square, z, r) with z^2 = +-s and r^2*q = z."""
        p, q = self.p, self.q(s)
        r = pow(s * q * q, self.k4 - 1, p) * s * q % p
        z = r * r * q % p
        return (z * z - s) % p == 0, z, r

    def second(self, square, z, r):
        """Lines 3, 6 and 7 of the fourth-root map: the point P2, for r^2*q(+-z^2) = z."""
        p = self.p
        s = z * z if square else -z * z
        zz = z if p % 8 == 7 else -z
        l = 1 - s
        n, k = l * l + 16 * s, self.K * s * l
        m, k, e = (1, 0, 1 + z) if square else (l + 4 * zz, k, self.SQRT2 * (1 - zz))
        e = e * m % p
        f = r * e % p
        return self.affine((n * m * m + k * l) * f, m**3 - k, self.inv(self.B) * z * e * e * f)

    def first(self, square, u, y):
        """Line 5 of the fourth-root map: the point P1, for y^2 = +-g(X0 + ETA*u^2)."""
        if square:
            return self.affine(self.X0 + self.ETA * u * u, y, 1)
        return self.affine((self.X1 * u * u - self.ETA) * u, y, u**3)

    def fourth_root(self, u, v):
        """The fourth-root map."""
        v = v % self.p or 1
        s = self.g(self.X0 + self.ETA * u * u) * v * v % self.p
        square, z, r = self.root(s)
        if self.odd(u):
            r = -r
        return self.add(self.first(square, u, z * self.inv(v)), self.second(square, z, r))


P256 = Curve(
    2**256 - 2**224 + 2**192 + 2**96 - 1, -3,
    0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
    0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551, "P-256")
P384 = Curve(
    2**384 - 2**128 - 2**96 + 2**32 - 1, -3,
    0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF,
    0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973,
    "P-384")
P521 = Curve(
    2**521 - 1, -3,
    0x51953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00,
    0x1FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409,
    "P-521")


def small_curves(primes, rng, a=-3, per_prime=1, prime_order=True):
    """Random curves of prime (or odd) order over the given primes; a = None draws a too."""
    for p in primes:
        seen = set()
        while len(seen) < per_prime:
            A, b = rng.randrange(1, p) if a is None else a, rng.randrange(1, p)
            if (A, b) in seen or any((x**3 + A * x + b) % p == 0 for x in range(p)):
                continue
            E = Curve(p, A, b)
            if not prime_order or is_prime(E.N):
                seen.add((A, b))
                yield E


def distance(counts, size):
    """Statistical distance (half the L1 norm) from the uniform law on a set of that size."""
    total = sum(counts.values())
    return (sum(abs(c / total - 1 / size) for c in counts.values()) + (size - len(counts)) / size) / 2


def law(f, *domains):
    """Counter of f over a product of one or two ranges."""
    if len(domains) == 1:
        return Counter(f(u) for u in domains[0])
    return Counter(f(u, v) for u in domains[0] for v in domains[1])


def character_sums(E, counts):
    """sum over P of counts[P]*psi(P) for every character psi, the trivial one first (prime order)."""
    logs, N = E.logs(), E.N
    roots = [cmath.exp(2j * cmath.pi * k / N) for k in range(N)]
    terms = [(logs[P], c) for P, c in counts.items()]
    return [sum(c * roots[j * k % N] for k, c in terms) for j in range(N)]
