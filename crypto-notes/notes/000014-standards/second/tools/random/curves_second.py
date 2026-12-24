"""Arithmetic for the vectors of the second texts of SP 800-186 and SEC 1, by other methods than the texts give:
inverses by Euclid's algorithm, roots by search or by Cipolla's method, normal bases inside GF(2)[x]/(x^p - 1)."""

def clmul(a, b):
    c = 0
    while a:
        low = a & -a
        c ^= b * low
        a ^= low
    return c

def pdivmod(a, f):
    q = 0
    while a.bit_length() >= f.bit_length():
        s = a.bit_length() - f.bit_length()
        q ^= 1 << s
        a ^= f << s
    return q, a

class Poly:
    """GF(2^m) modulo f."""
    def __init__(s, f):
        s.f, s.m = f, f.bit_length() - 1
        s.q, s.one, s.args = 1 << s.m, 1, f"{s.m} {f ^ 1 << s.m}"
    def mul(s, *xs):
        y = s.one
        for x in xs:
            y = s.mul2(y, x)
        return y
    def mul2(s, a, b):
        return pdivmod(clmul(a, b), s.f)[1]
    def inv(s, a):
        r0, r1, t0, t1 = s.f, a, 0, 1
        while r1 > 1:
            q, r = pdivmod(r0, r1)
            r0, r1, t0, t1 = r1, r, t1, t0 ^ clmul(q, t1)
        return pdivmod(t1, s.f)[1] if a else 0
    def frob(s, a, k):
        for _ in range(k):
            a = s.mul2(a, a)
        return a
    def sums(s, a):
        powers = [a]
        for _ in range(s.m - 1):
            powers.append(s.mul2(powers[-1], powers[-1]))
        tr = hf = 0
        for x in powers: tr ^= x
        for x in powers[::2]: hf ^= x
        return powers[-1], tr, hf

class Normal(Poly):
    """The Gaussian normal basis of type T. Bit strings are read with a_0 as the most significant bit."""
    def __init__(s, m, T, u):
        s.m, s.T, s.u, s.p, s.q = m, T, u, T * m + 1, 1 << m
        s.one, s.args = s.q - 1, f"{m} {T} {u}"
        s.basis = [sum(1 << pow(2, i, s.p) * pow(u, j, s.p) % s.p for j in range(T)) for i in range(m)]
    def mul2(s, a, b):
        up = lambda x: sum(s.basis[i] for i in range(s.m) if x >> s.m - 1 - i & 1)
        c = clmul(up(a), up(b))
        c = c % (1 << s.p) ^ c >> s.p
        return sum(((c >> pow(2, i, s.p) ^ c) & 1) << s.m - 1 - i for i in range(s.m))
    def inv(s, a):
        return next((b for b in range(s.q) if s.mul2(a, b) == s.one), 0)

class Group:
    def mul(E, k, P):
        R = None
        while k:
            if k & 1:
                R = E.add(R, P)
            P, k = E.add(P, P), k >> 1
        return R

class Binary(Group):
    def __init__(E, F, a, b):
        E.F, E.a, E.b, E.q = F, a, b, F.q
    def on(E, P):
        m, (x, y) = E.F.mul, P
        return m(y, y) ^ m(x, y) == m(x, x, x) ^ m(E.a, x, x) ^ E.b
    def neg(E, P):
        return P and (P[0], P[0] ^ P[1])
    def add(E, P, Q):
        if P is None or Q is None:
            return P or Q
        if Q == E.neg(P):
            return None
        m, (x1, y1), (x2, y2) = E.F.mul, P, Q
        l = x1 ^ m(y1, E.F.inv(x1)) if P == Q else m(y1 ^ y2, E.F.inv(x1 ^ x2))
        x = m(l, l) ^ l ^ E.a ^ x1 ^ x2
        return x, m(l, x ^ x1) ^ x ^ y1
    def ys(E, x):
        """The y with (x, y) on the curve, by the bit of point compression."""
        F = E.F
        if x == 0:
            return {0: F.sums(E.b)[0]}
        _, tr, z = F.sums(x ^ E.a ^ F.mul(E.b, F.inv(F.mul(x, x))))
        return {} if tr else {z & 1: F.mul(x, z), z & 1 ^ 1: F.mul(x, z ^ 1)}

def sqrt(n, p):
    """Both square roots modulo an odd prime."""
    n %= p
    if n == 0 or pow(n, p // 2, p) != 1:
        return {0} if n == 0 else set()
    a = next(a for a in range(p) if pow(a * a - n, p // 2, p) == p - 1)
    w, (x, y), (u, v), k = a * a - n, (1, 0), (a, 1), (p + 1) // 2
    while k:
        if k & 1:
            x, y = (x * u + y * v * w) % p, (x * v + y * u) % p
        u, v, k = (u * u + v * v * w) % p, 2 * u * v % p, k >> 1
    return {x, p - x}

class Prime(Group):
    def __init__(E, p, a, b):
        E.q, E.a, E.b = p, a % p, b % p
    def on(E, P):
        return (P[1] ** 2 - P[0] ** 3 - E.a * P[0] - E.b) % E.q == 0
    def neg(E, P):
        return P and (P[0], -P[1] % E.q)
    def add(E, P, Q):
        if P is None or Q is None:
            return P or Q
        if Q == E.neg(P):
            return None
        p, (x1, y1), (x2, y2) = E.q, P, Q
        l = (3 * x1 * x1 + E.a) * pow(2 * y1, -1, p) if P == Q else (y2 - y1) * pow(x2 - x1, -1, p)
        x = (l * l - x1 - x2) % p
        return x, (l * (x1 - x) - y1) % p
    def ys(E, x):
        return {y & 1: y for y in sqrt(x ** 3 + E.a * x + E.b, E.q)}

def point(E, rng):
    while True:
        x = rng.randrange(E.q)
        if ys := E.ys(x):
            return x, rng.choice(list(ys.values()))

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

show = lambda P: "fail" if P is None else f"{P[0]} {P[1]}"
opt = lambda v: "fail" if v is None else str(v)
bits = lambda x, n: "b" + (format(x, f"0{n}b") if n else "")
bit = lambda c: f"b{int(bool(c))}"
hexs = lambda s: "x" + s.hex()
FIELDS = [0b1011, 0b100101, 0b10000011, 0x211, 0x805, 0x201b, 0x20009, 1 << 31 | 9, 1 << 71 | 0x41]
BASES = [(3, 2, 6), (5, 2, 10), (7, 4, 12), (7, 4, 17), (9, 2, 18), (11, 2, 22)]
PRIMES = [11, 13, 17, 19, 29, 41, 73, 97, 101, 193, 241, 257, 7681, 65537]
