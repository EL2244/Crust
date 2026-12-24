"""The curves y^2 = g(x) = x^3 - 3x + b on plain integers. Nothing here runs in constant time.

A point is a pair (x, y), or None for the identity."""


class Curve:
    def __init__(E, name, p, b, n):
        E.name, E.p, E.b, E.n = name, p, b, n
        E.L = (p.bit_length() + 7) // 8            # bytes of a field element
        E.ETA = E.sqrt(E.div(4 - b * b, 3))[1]
        E.X0 = E.div(b - E.ETA, 2)
        E.X1 = (E.X0 + E.ETA) % p

    def g(E, x):
        return (x * x * x - 3 * x + E.b) % E.p

    def div(E, u, v):
        return u * pow(v, -1, E.p) % E.p

    def sqrt(E, a):
        """SQRT: (sq, y) with y^2 = a if sq and y^2 = -a otherwise; y is itself a square."""
        y = pow(a, (E.p + 1) // 4, E.p)
        return y * y % E.p == a % E.p, y

    def is_square(E, a):
        return E.sqrt(a)[0]

    def elements(E, data):
        """The field elements that consecutive strings of L bytes stand for."""
        assert len(data) % E.L == 0
        mask = (1 << E.p.bit_length()) - 1
        return [(int.from_bytes(data[i:i + E.L], "big") & mask) % E.p for i in range(0, len(data), E.L)]

    def affine(E, X, Y, Z):
        """The point (X : Y : Z); fails unless it lies on the curve."""
        if Z % E.p == 0:
            assert X % E.p == 0 and Y % E.p != 0
            return None
        x, y = E.div(X, Z), E.div(Y, Z)
        assert y * y % E.p == E.g(x)
        return x, y

    def neg(E, P):
        return P and (P[0], -P[1] % E.p)

    def add(E, P, Q):
        if P is None or Q is None:
            return P or Q
        if Q == E.neg(P):
            return None
        (x1, y1), (x2, y2) = P, Q
        slope = E.div(3 * x1 * x1 - 3, 2 * y1) if P == Q else E.div(y1 - y2, x1 - x2)
        x = (slope * slope - x1 - x2) % E.p
        return x, (slope * (x1 - x) - y1) % E.p

    def bytes(E, a):
        return a.to_bytes(E.L, "big")

    def compress(E, P):
        """SEC 1 compressed encoding."""
        return b"\0" if P is None else bytes([2 + (P[1] & 1)]) + E.bytes(P[0])


P384 = Curve(
    "P-384", 2**384 - 2**128 - 2**96 + 2**32 - 1,
    0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef,
    0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973)
P521 = Curve(
    "P-521", 2**521 - 1,
    0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409)


def small_curves(primes, count):
    """For each prime the first curves, by b, whose order is prime."""
    for p in primes:
        squares, found = {x * x % p for x in range(1, p)}, 0
        for b in range(1, p):
            values = [(x * x * x - 3 * x + b) % p for x in range(p)]
            n = 1 + 2 * sum(v in squares for v in values)
            if found < count and 0 not in values and all(n % d for d in range(2, n)):
                found += 1
                yield Curve(f"p = {p}, b = {b}", p, b, n)
