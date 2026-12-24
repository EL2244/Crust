#!/usr/bin/env python3
"""Fips186.py SEED COUNT: signatures, symbols and primality from PyCryptodome and the package cryptography, and
arithmetic from Python's integers. The procedures that no library exposes are written out below from the text, so
that small sizes reach every limit and refusal."""
import hashlib, hmac, itertools, random, sys
from fractions import Fraction
from math import gcd, isqrt, lcm
from Crypto.Hash import SHA224, SHA256, SHA512, SHAKE128, SHAKE256
from Crypto.Math.Numbers import Integer
from Crypto.Math.Primality import lucas_test
from Crypto.PublicKey import ECC, RSA
from Crypto.Signature import eddsa, pss
from Crypto.Util.number import getPrime, isPrime
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])  # the Mersenne Twister
x = lambda s: "x" + s.hex()
b = lambda v, n: "b" + (f"{v:0{n}b}" if n else "")
ceil = lambda a, d: -(-a // d)
row = lambda *l: " ".join(map(str, (len(l), *l)))
def say(op, *args, to):
    print(op, *args, "=>", *(["fail"] if to is None else map(lambda v: int(v) if v is True or v is False else v,
                                                             to if isinstance(to, (tuple, list)) else [to])))
def H(name, m):
    if name.startswith("cut"):
        return hashlib.sha256(m).digest()[:int(name[4:])]
    if name.startswith("SHAKE"):
        return hashlib.new("shake_" + name[5:], m).digest(int(name[5:]) // 4)
    return hashlib.new(name.replace("SHA-", "sha").replace("/", "_").replace("-", "_").lower(), m).digest()
BLOCK = {"SHA-224": 64, "SHA-256": 64, "SHA-384": 128, "SHA-512": 128, "SHA-512/224": 128, "SHA-512/256": 128,
         "SHA3-224": 144, "SHA3-256": 136, "SHA3-384": 104, "SHA3-512": 72, "SHAKE128": 168, "SHAKE256": 136}
prime = lambda bits: getPrime(bits, rng.randbytes)
left = lambda v, n, k: v >> max(0, n - k)
root = lambda L: isqrt(2 ** (2 * L - 1))
close = lambda nlen, p, q: abs(p - q) <= 2 ** max(0, nlen // 2 - 100)

def numbers():
    k = rng.randrange(1, 40)
    for a in (0, 1, 2, 2**k - 1, 2**k, 2**k + 1, rng.getrandbits(70)):
        say("len", a, to=(a.bit_length(), max(a - 1, 0).bit_length(), ceil(a.bit_length(), 8)))
    s = "".join(rng.choices("01", k=rng.randrange(40)))
    say("reverseOctets", "b" + s, to="b" + "".join(s[i:i + 8][::-1] for i in range(0, len(s), 8)))
    say("bitStringToInteger", "b" + s, to=int("0" + s, 2))
    a = rng.getrandbits(rng.randrange(1, 90)) + 1
    for z in (0, 1, a - 1, a, a + 1, rng.randrange(a), rng.randrange(a)):
        say("inverse", z, a, to=pow(z, -1, a) if 0 < z < a and gcd(z, a) == 1 else None)
    say("inverse", 0, 0, to=None); say("inverse", 1, 1, to=None)
    for v in (0, 1, k, k + 1):
        say("interval", k + 1, v, to=0 < v <= k)
    for C in (2**k - 1, 2**k, rng.getrandbits(k)):
        say("integerToBitString", k, C, to=b(C, k) if C < 2**k else None)
    for C in (256**k - 1, 256**k, rng.getrandbits(8 * k)):
        say("integerToOctetString", C, k, to=x(C.to_bytes(k, "big")) if C < 256**k else None)
    N = rng.getrandbits(k) | 1 << k - 1
    for n, v in ((k, N), (k, N - 1), (k + 3, 8 * N + 5), (k, min(N + 1, 2**k - 1)), (n := rng.randrange(k + 9), rng.getrandbits(n))):
        say("bitStringToOctetString", b(v, n), N, to=x(bits2octets(v, n, N)))
    r = rng.getrandbits(rng.randrange(1, 80)) + 1
    for C in (r * r, r * r - 1, r * r + 1, r * r + r, (r + 1)**2 - 1, rng.randrange(1, 300)):
        m = ceil(C.bit_length(), 2)
        for X in (2**m, 2**m - 1, 2**m // 2, 2**m // 2 - 1, rng.randrange(2**m // 2, 2**m)) * (C > 1):
            say("perfectSquare", C, X, to=Integer(C).is_perfect_square() if 2**m > X >= 2**m // 2 else None)
    C, m, X = rng.randrange(1, 999), rng.randrange(5), rng.randrange(1, 99)
    for X in (X, isqrt(2**m + C), isqrt(2**m + C) + 1):
        for C in (C, max(0, X * X - 2**m)):
            Y = Fraction(X)
            while not Y * Y < 2**m + C:
                Y = (Y * Y + C) / (2 * Y)
            say("perfectSquare-until", C, m, X, to=(Y.numerator, Y.denominator))
    for n in (1, 2, 3, 2 * r + 1, 2 * rng.randrange(99) + 1):
        for a in (0, 1, n, -1, 2, rng.randrange(-n, 3 * n), 3 << rng.randrange(5)):
            say("Jacobi", a, n, to=int(Integer.jacobi_symbol(a, n)) if n % 2 else None)
    base, Y, J = rng.sample([2, 3, 5, 7, 11, 13, 29], rng.randrange(4)), rng.randrange(99), rng.randrange(40)
    marks = lambda h, base: "b" + "".join(str(int(any((Y + i * h) % p == 0 for p in base))) for i in range(J + 1))
    say("sieve", row(*base), Y, J, to=marks(1, base))
    h = rng.choice([1, 17, 19 * 23, 6, 35])
    say("sieveProgression", row(*base), Y, h, J, to=marks(h, [p for p in base if h % p]))
    say("sieveProgression", row(3), 3, 2, 0, to="b1")
    L = rng.choice([rng.randrange(10), rng.randrange(200), rng.randrange(2, 14)**2])
    say("primesUpTo", L, to=[p for p in range(L + 1) if isPrime(p)])
    for c in (L, prime(9)**2, prime(20), prime(8) * prime(9), rng.randrange(5)):
        say("trialDivision", c, to=c < 2 or bool(isPrime(c)))

def bits2octets(v, n, N):
    C = left(v, n, N.bit_length())
    return (C % N if C > N else C).to_bytes(ceil(N.bit_length(), 8), "big")

def enhanced(w, b):
    if (g := gcd(b, w)) > 1:
        return [0, g]
    a = ((w - 1) & (1 - w)).bit_length() - 1
    z = [pow(b, (w - 1) >> a << j, w) for j in range(a + 1)]
    if z[0] == 1 or w - 1 in z[:a]:
        return [1]
    g = gcd((z[z.index(1) - 1] if 1 in z else z[a]) - 1, w)
    return [0, g] if g > 1 else [0]

def find(C, i):
    for i in itertools.count(i):
        D = (-1)**i * (5 + 2 * i)
        if (j := Integer.jacobi_symbol(D, C)) == 0 or j == -1 and gcd(C, (1 - D) // 4) == 1:
            return D * -j

def tests():
    for w in (rng.choice([2047, 561, 1105, 1729, 25, 27, 121, 65, 4033, 3277, 257, 65537, 9, 15, 5, 7, 85, 1373653]),
              2 * rng.getrandbits(12) + 5, prime(30), prime(9) * prime(8), prime(7)**rng.randrange(2, 4),
              (2 * rng.getrandbits(5) + 1 << rng.randrange(2, 7)) + 1):
        n, k = rng.randrange(5), w.bit_length()
        bases = [rng.choice([0, 1, w - 1, w - 2, 2, 2**k - 1, rng.getrandbits(k)]) for _ in range(6)] + [2]
        good = [v for v in bases if 1 < v < w - 1] + [2] * n
        status = next((s for v in good[:n] if (s := enhanced(w, v)) != [1]), [1])
        say("MillerRabin", w, n, row(*bases), to=[status[0]] + status)
        j = rng.randrange(6)
        i = next(i for i in range(j, 7) if 1 < bases[i] < w - 1)
        say("base", w, row(*bases), j, to=(bases[i], i + 1))
    say("MillerRabin", 10, 1, row(2), to=None); say("base", 8, row(10, 3), 0, to=(3, 2))
    for w, v in ((1729, 2), (17, 6), (15, 4)):
        say("MillerRabin", w, 1, row(v), to=enhanced(w, v)[:1] + enhanced(w, v))
    for C in (rng.choice([323, 377, 1159, 1829, 3827, 5459, 5777, 9071]), prime(rng.randrange(8, 70)),
              2 * rng.getrandbits(20) + 101, prime(9)**2, prime(9) * prime(12)):
        say("Lucas", C, to=lucas_test(C))
    for C, t in ((1, 0), (3, 1), (5, 0), (7, 1), (9, 0), (11, 0), (13, 1), (15, 0), (8, None)):
        say("Lucas", C, to=t)
    C = 2 * rng.randrange(1, 99) + 1
    for i in (0, rng.randrange(3 * C // 2 - 1), (3 * C - 5) // 2, (3 * C - 3) // 2):
        say("Lucas-find", C, i, to=find(C, i) if 5 + 2 * i <= 3 * C else None)
    say("Lucas-find", 1, 0, to=None); say("Lucas-find", 8, 0, to=None); say("Lucas-find", 21, 3, to=find(21, 3))
    A = rng.randrange(-999, 999)
    say("Lucas-half", A, C, to=[A * pow(2, -1, C) % C] * 2)
    for L, w, e, n, l in ((999, 2047, 0, 1, 0), (1000, 2047, 0, 1, 0), (1000, 997, 1, 1, 1), (1000, 997 * 1009, 0, 0, 0),
                          (1008, 1009 * 1013, 0, 0, 0), (1009, 1009 * 1013, 0, 0, 0), (0, 2047, 1, 1, 1), (0, 2047, 1, 1, 0),
                          (0, 2047, 1, 2, 0), (0, 2047, 0, 2, 0), (0, 323, 0, 0, 1), (0, 323, 0, 1, 1), (0, 20, 0, 0, 0),
                          (0, 21, 0, 0, 0), (100001, 9, 0, 0, 0)) + ((100000, 9, 0, 0, 0),) * (C % 8 == 1):
        used = 1000 <= L <= 100000
        say("test", L, e, n, l, w, to=(used, w % 2 == 1 and not (used and any(w % p == 0 < w - p for p in range(2, L + 1)))
            and all(enhanced(w, v) == [1] for v in range(2, n + 2)) and (not l or lucas_test(w) == 1)))

class Seeded:
    """B.6 and B.10 for a hash function and seeds of n octets."""
    def __init__(self, name, n):
        self.name, self.n, self.hashlen = name, n, 8 * len(H(name, b""))
    def hash(self, s):
        return int.from_bytes(H(self.name, (s % 256**self.n).to_bytes(self.n, "big")), "big")
    def sum(self, s, L):
        k = max(1, ceil(L, self.hashlen))
        return sum(self.hash(s + i) << i * self.hashlen for i in range(k)), (s + k) % 256**self.n
    def short(self, L, s, counter):
        while True:
            c = 2**(L - 1) + (self.hash(s) ^ self.hash(s + 1)) % 2**(L - 1) | 1
            s, counter = (s + 2) % 256**self.n, counter + 1
            if isPrime(c) or counter > 4 * L:
                return (c, s, counter) if isPrime(c) else None
    def long(self, L, c0, old, t, s, counter):
        while True:
            t = ceil(2**(L - 1), 2 * c0) if 2 * t * c0 + 1 > 2**L else t
            c, counter, (a, s) = 2 * t * c0 + 1, counter + 1, self.sum(s, L)
            z = pow(2 + a % (c - 3), 2 * t, c)
            if gcd(z - 1, c) == 1 == pow(z, c0, c):
                return c, s, counter
            if counter >= 4 * L + old:
                return None
            t += 1
    def ST(self, L, s):
        if L < 33:
            return self.short(L, s, 0) if L >= 2 else None
        if r := self.ST(ceil(L, 2) + 1, s):
            v, s = self.sum(r[1], L)
            return self.long(L, r[0], r[2], ceil(2**(L - 1) + v % 2**(L - 1), 2 * r[0]), s, r[2])
    def search(self, L, e, p0, p1, p2, y, t, s, counter):
        while True:
            t = ceil(2 * y * p0 * p1 + root(L), 2 * p0 * p1 * p2) if 2 * (t * p2 - y) * p0 * p1 + 1 > 2**L else t
            p, counter = 2 * (t * p2 - y) * p0 * p1 + 1, counter + 1
            if gcd(p - 1, e) == 1:
                a, s = self.sum(s, L)
                z = pow(2 + a % (p - 3), 2 * (t * p2 - y) * p1, p)
                if gcd(z - 1, p) == 1 == pow(z, p0, p):
                    return p, s
            if counter >= 5 * L:
                return None
            t += 1
    def construct(self, L, N1, N2, s, e):
        found = []
        for N in (N1, N2, ceil(L, 2) + 1):
            if not (r := (1, s) if N == 1 else self.ST(N, s)):
                return None
            found, s = found + [r[0]], r[1]
        p1, p2, p0 = found
        if gcd(p0 * p1, p2) == 1:
            v, s = self.sum(s, L)
            y = pow(p0 * p1, -1, p2) or 1
            t = ceil(2 * y * p0 * p1 + root(L) + v % (2**L - root(L)), 2 * p0 * p1 * p2)
            if r := self.search(L, e, p0, p1, p2, y, t, s, 0):
                return r[0], p1, p2, r[1]

def provable():
    S = Seeded(name := rng.choice(["cut-1", "cut-2", "cut-5", "SHA-224"]), n := rng.randrange(1, 5))
    s = rng.choice([rng.getrandbits(8 * n), 256**n - rng.randrange(1, 9)])
    op = lambda o: f"{o}-{name} {x(s.to_bytes(n, 'big'))}"
    for L in (0, S.hashlen, S.hashlen + 1, rng.randrange(1, 99)):
        say(op("hashSum"), L, to=(b(S.hash(s), S.hashlen), max(0, ceil(L, S.hashlen) - 1), S.sum(s, L)[0]))
    for L in (0, 1, 2, 3, 32, 33, rng.randrange(34, 70), rng.randrange(70, 140)):
        say(op("ST"), L, to=(r := S.ST(L, s)))
        assert not r or isPrime(r[0]) and r[0].bit_length() == L
    L = rng.randrange(5, 20)
    for counter in range(4 * L - 2, 4 * L + 2):
        say(op("ST-short"), L, counter, to=S.short(L, s, counter))
    L, c0, old = rng.randrange(20, 40), prime(rng.randrange(8, 14)), rng.randrange(9)
    for t, counter in ((2**L // (2 * c0) - rng.randrange(3), old), (2**L // (2 * c0) + 1, old),
                       *((2**L // (3 * c0), 4 * L + old - i) for i in range(4))):
        say(op("ST-long"), L, c0, old, t, counter, to=S.long(L, c0, old, t, s, counter))
    say(op("ST-long"), 4, 4, 0, 2, 0, to=S.long(4, 4, 0, 2, s, 0))
    say(op("provable-search"), 8, 3, 4, 1, 1, 1, 33, 0, to=S.search(8, 3, 4, 1, 1, 1, 33, s, 0))
    for _ in range(30):  # small numbers, for which the base a matters
        L, c0, t = rng.randrange(3, 10), rng.choice([3, 5, 7]), rng.randrange(1, 40)
        say(op("ST-long"), L, c0, 0, t, 0, to=S.long(L, c0, 0, t, s, 0))
        L, (p0, p1, p2) = L + 6, rng.choice([(3, 1, 1), (5, 1, 1), (3, 5, 1), (3, 1, 7), (5, 3, 7), (7, 3, 5), (3, 7, 11)])
        y = pow(p0 * p1, -1, p2) or 1
        t = rng.choice([t, 2**L // (2 * p0 * p1 * p2) + rng.randrange(-2, 3)])
        t = max(t, 2)
        say(op("provable-search"), L, 11, p0, p1, p2, y, t, 0, to=S.search(L, 11, p0, p1, p2, y, t, s, 0))
    e = rng.choice([3, 15, 65537])
    for N1, N2 in ((1, 1), (1, 5), (6, 1), (2, 2), (0, 3), (3, 0), (rng.randrange(2, 9), rng.randrange(2, 9))):
        L = rng.randrange(40, 90)
        say(op("provable-construct"), L, N1, N2, e, to=(r := S.construct(L, N1, N2, s, e)))
        assert not r or isPrime(r[0]) and (r[0] - 1) % r[1] == (r[0] + 1) % r[2] == 0 and root(L) < r[0] < 2**L
    say(op("provable-construct"), 30, 1, 1, 2, to=None)
    say(op("provable"), 50, 1, 1, e, to=None)
    L, p0, p1, p2 = rng.randrange(30, 40), prime(16), prime(4), prime(6)
    y, top = pow(p0 * p1, -1, p2), 2**L // (2 * p0 * p1 * p2)
    for t, counter in ((top - 1, 0), (top + 1, 0), (top + 2, 0), *((top - 9, 5 * L - i) for i in range(4))):
        say(op("provable-search"), L, e, p0, p1, p2, y, t, counter, to=S.search(L, e, p0, p1, p2, y, t, s, counter))

def last_candidate():
    """B.10 succeeds with the last candidate that step 20 allows, since e bars the primes before it."""
    S, L = Seeded("SHA-224", 2), 40
    for seed in itertools.count(rng.getrandbits(15)):
        p0, s, _ = S.ST(21, seed)
        t = ceil(2 * p0 + root(L) + S.sum(s, L)[0] % (2**L - root(L)), 2 * p0) - 1
        odd = [(u := t + i) // gcd(u, (2 * (t + 199))**20) for i in range(199) if isPrime(2 * (t + i) * p0 + 1)]
        if isPrime(p := 2 * (t + 199) * p0 + 1) and p < 2**L and 1 not in odd:
            assert (r := S.construct(L, 1, 1, seed, lcm(*odd)))[0] == p
            return say(f"provable-construct-SHA-224 x{seed:04x}", L, 1, 1, lcm(*odd), to=r)

def scan(test, r1, r2, nlen, e, c, Y, i):
    while Y < 2**(nlen // 2):
        if gcd(Y - 1, e) == 1 and test(Y):
            return Y
        if (i := i + 1) >= 20 * (nlen // 2):
            return None
        Y += (8 if c else 2) * r1 * r2
    return 0

def factor(test, r1, r2, nlen, e, c, starts):
    if gcd(2 * r1, r2) == 1 < r2:
        R = pow(r2, -1, 2 * r1) * r2 - pow(2 * r1, -1, r2) * 2 * r1
        for X in starts:
            Y = X + (R - X) % (2 * r1 * r2)
            Y = next((Y + i * r1 * r2 for i in (0, 2, 4, 6) if (Y + i * r1 * r2) % 8 == (c or Y % 8)), None)
            if Y is None or (Y := scan(test, r1, r2, nlen, e, c, Y, 0)) != 0:
                return Y and (Y, X)

def adjust(a, p):
    return p + (a - p) % 8 if a else p | 1

def probable(test, nlen, e, a, p, strings, i):
    for q in itertools.chain(strings, itertools.repeat(strings[-1])):
        if (q := adjust(a, q)) > root(nlen // 2) and not (p and close(nlen, p, q)):
            if gcd(q - 1, e) == 1 and test(q):
                return q
            if (i := i + 1) >= (10 if p else 5) * nlen:
                return None

def keys():
    L, c, e = rng.randrange(24, 40), rng.choice([0, 1, 3, 5, 7]), rng.choice([3, 5, 65537])
    nlen, inside = 2 * L, lambda L: rng.randrange(root(L) + 1, 2**L - 2**(L - 4))
    for v in (root(L), root(L) + 1, 2**L - 1, 2**L):
        say("range", L, v, to=(root(L), 2**(2 * L - 1) <= v * v and v < 2**L))
    for a in range(9):
        say("residue", a, to=a in (1, 3, 5, 7)); say("adjust", c, 40 + a, to=adjust(c, 40 + a))
    say("oddOfLength", 1, 1, to=1)
    for v in (7, 8, 9, 15, 17):
        say("oddOfLength", 4, v, to=v in (9, 15))
    r1, r2, Y = prime(4), prime(6), inside(L) | 1
    for Y, i in ((Y, 0), (2**L - 1, 0), (2**L, 0), *((Y, 20 * L - i) for i in range(4))):
        say("scan", 3, r1, r2, nlen, e, c, Y, i, to=scan(isPrime, r1, r2, nlen, e, c, Y, i))
    say("scan", "fail", row(2**L), r1, r2, nlen, 1, c, 2**L, 0, to=0)
    for r1, r2 in ((r1, r2), (r2, r1), (r1, r1), (r1, 4), (r1, 1), (1, r2), (4, r2), (5, 3)):
        starts = [2**L - rng.randrange(1, 99)] * rng.randrange(1, 3) + [inside(L) for _ in range(3)]
        say("probablePrimeFactor", 3, r1, r2, nlen, e, c, row(*starts), to=factor(isPrime, r1, r2, nlen, e, c, starts))
    Y = factor(bool, 3, 5, 48, 1, c, [X := inside(24)])[0]
    for i in (479, 480):
        say("probablePrimeFactor", "fail", row(v := Y + i * (120 if c else 30)), 3, 5, 48, 1, c, row(X), to=(v, X) if i < 480 else None)
    for f, q in (("probableP", ""), ("probableQ", 5)):
        say(f, "fail", row(root(L) | 1, 2**L - 1), nlen, 1, 0, q, row(root(L), 2**(L + 1) - 1), 0, 0, to=2**L - 1 if root(L) % 2 else root(L) + 1)
    p, d = inside(200), 2**100
    for q in (p + d, p - d, p + d + 1, p - d - 1):
        say("close", 400, p, q, to=abs(p - q) <= d)
    say("firstPrime", 3, Y, to=next(v for v in itertools.count(Y, 2) if isPrime(v)))
    say("firstPrime", "fail", row(Y + 1, Y + 4), Y, to=Y + 4)
    nlen, L = 220, 110
    p, low = adjust(c, inside(L)), adjust(c, root(L) - 16)
    edge = [v for v in range(root(L) - 9, root(L) + 9)]
    u, v, w = (adjust(c, inside(L)) for _ in "uvw")
    for strings in ((low, p + 8, u), (low, u, v), (w, p + 8, u)):
        say("probableQ", "fail", row(p + 8, u, v), nlen, 1, c, p, row(*strings), 0, 0, to=u)
    for strings in ([low, *edge], [inside(L) for _ in range(3)], [p + 1024, p - 1024, p + 1031, inside(L)]):
        passing = {adjust(c, v) for v in strings if rng.random() < .5}
        for f, q, limit in (("probableP", 0, 5), ("probableQ", p, 10)):
            for i in (0, limit * nlen - 1, limit * nlen - 2, limit * nlen - 3):
                j = rng.randrange(2)
                say(f, "fail", row(*passing), nlen, e, c, *[q] * (q > 0), row(*strings), i, j,
                    to=probable(passing.__contains__, nlen, e, c, q, strings[j:], i))

def uses():
    """Each use of a test has its own verdict: a number passes in the use that is written after it, and in no other."""
    only = lambda *l: f"-1 {row(*(row(*u) for u in l))}"
    for i in (0, 1, 5):
        say("scan", only((99 + 2 * 30, i + 2), (99 + 30, i), (99 + 30, 99 + 30), (99, i + 1)), 3, 5, 20, 1, 0, 99, i, to=99 + 2 * 30)
    say("firstPrime", only((15, 2), (13, 0), (13, 2), (11, 1)), 11, to=15)
    say("search", only((11, 1), (13, 1)), 4, 11, to=13)
    say("probablePrimeFactor", only((1001 + 8, 0, 1), (1009, 1, 0), (979, 2, 1)), 3, 5, 20, 1, 0, row(1000, 1010, 940), to=(979, 940))
    low, p, q = 5, 2**110 - 1, 3 * 2**108 + 1
    say("probableP", only((p, 3), (p, 0), (q, 2)), 220, 1, 0, row(low, p, p, p), 0, 0, to=p)
    say("probableP", only((p, 1), (q, 4)), 220, 1, 0, row(low, low, p, p, q), 0, 0, to=q)
    say("probableP", only((p, 1), (q, 2)), 220, 1, 0, row(low, p, q), 0, 0, to=p)
    for skipped in (low, p):
        say("probableQ", only((q, 1), (q - 2, 2)), 220, 1, 0, p, row(skipped, q, q - 2), 0, 0, to=q)
    say("probableQ", only((q, 1), (q - 2, 4)), 220, 1, 0, p, row(low, p, q, q, q - 2), 0, 0, to=q - 2)
    e, S, p, q = 65537, Seeded("SHA-256", 4), 3 * 2**1022 + 1, 15 * 2**1020 + 1
    say("probablePrimes", only((p, 0, 1), (q, 0, 2), (q, 1, 1), (p + 2**1020, 1, 2), (p + 2**1020, 0, 0)), 2048, e, 0, 0,
        row(p, p, q), row(p + 2**1020, q, p + 2**1020), to=(p, q))
    # The first q is refused for its X, and the second round starts from the same odd numbers.
    aux, X, Y = [], 3 * 2**1022, 7 * 2**1021
    for n in (141,) * 6:
        aux.append((s := S.ST(n, s[1] if aux else 7))[0])
    first = lambda i, v, k: factor(bool, *aux[i:i + 2], 2048, 1, 0, [v])[0] + 2 * k * aux[i] * aux[i + 1]
    T = only((p := first(0, X, 1), 0, 0, 1), (first(2, X, 2), 1, 0, 2), (q := first(4, Y, 3), 2, 0, 3),
             (first(4, Y, 0), 0, 0, 0), (first(4, Y, 1), 1, 0, 1), (first(0, X, 0), 1, 0, 0), (first(0, X, 0), 2, 0, 0))
    assert all(gcd(v - 1, e) == 1 for v in (p, q))
    for strength in (15, 16, 17):
        say("probableWithProvable-SHA-256 x00000007", T, 2048, e, strength, 0, 0, *(141,) * 4, row(X), 2, row(X), row(Y),
            to=(p, q) if strength < 17 else None)
    # Only the primes are close, or only the starts.
    for Z in (X - 2**924 - 1, X + 2**924):
        T = only((p, 0, 0, 1), (first(2, Z, 9), 1, 0, 9), (q, 2, 0, 3))
        assert close(2048, p, first(2, Z, 9)) != close(2048, X, Z)
        say("probableWithProvable-SHA-256 x00000007", T, 2048, e, 16, 0, 0, *(141,) * 4, row(X), 2, row(Z), row(Y), to=(p, q))
        say("probableWithProbable fail", row(*aux), T, 2048, e, 0, 0, *(141,) * 4, *aux[:2], row(X), row(*aux[2::2]), row(*aux[3::2]),
            2, row(Z), row(Y), to=(p, q))
    S = Seeded("SHA-224", 2)  # p₂ = 3 divides p₀ + p₁
    s = next(s for s in range(999) if (r := S.construct(40, 1, 2, s, 5)) and S.ST(21, S.ST(2, s)[1])[0] % 3 == 2)
    say(f"provable-construct-SHA-224 x{s:04x}", 40, 1, 2, 5, to=S.construct(40, 1, 2, s, 5))
    a, b = min(aux[2], aux[4]), min(aux[3], aux[5])
    aux[2:] = a, b, a + 2, b + 4
    while gcd(aux[4], aux[5]) > 1 or gcd(first(4, Y, 3) - 1, e) > 1:
        aux[5] += 2
    A = only((aux[0], 0, 1), (aux[1], 1, 0), (a, 2, 0, 0), (b, 3, 0, 0), (a + 2, 2, 1, 1), (aux[5], 3, 1, (aux[5] - b) // 2))
    T = only((p, 0, 0, 1), (first(2, X, 2), 1, 0, 2), (q := first(4, Y, 3), 2, 0, 3), (first(4, Y, 0), 0, 0, 0), (first(4, Y, 1), 1, 0, 1))
    say("probableWithProbable", A, T, 2048, e, 0, 0, *(141,) * 4, aux[0] - 2, aux[1], row(X), row(a), row(b), 2, row(X), row(Y), to=(p, q))

def criteria():
    for v in (2046, 2047, 2048, 2049, 2050, 65535, 65536, 65537, 65538, 2**256 - 1, 2**256, 2**256 + 1):
        say("valid", v, to=(v % 2 == 0 and v >= 2048, v % 2 == 1 and 2**16 < v < 2**256))
    L, e = 110, 65537
    for _ in range(3):
        p, q = (next(v for v in iter(lambda: rng.randrange(root(L) + 1, 2**L) | 1, 0) if gcd(v - 1, e) == 1) for _ in "pq")
        m = lcm(p - 1, q - 1)
        d = pow(e, -1, m)
        say("privateExponent", 2 * L, e, p, q, to=d)
        good = lambda e, p, q, d: (e % 2 == 1 and 2**16 < e < 2**256 and gcd(p - 1, e) == gcd(q - 1, e) == 1 and
            root(L) < min(p, q) and max(p, q) < 2**L and abs(p - q) > 2**10 and
            2**L < d < lcm(p - 1, q - 1) and e * d % lcm(p - 1, q - 1) == 1)
        for e1, p1, q1 in ((e, p, q), (3, p, q), (e, p, p + 1024), (e, p, p + 1026), (e, root(L) - 2 | 1, q),
                           (e, p, root(L) - 2 | 1), (e, 2**L + 1, q), (e, p, 2**L + 1), *((e, p - p % (2 * e) + i, q) for i in (1, -1, e, e + 2)),
                           *((e, p, q - q % (2 * e) + i) for i in (1, -1, e, e + 2))):
            m1 = lcm(p1 - 1, q1 - 1)
            d1 = pow(e1, -1, m1) if gcd(e1, m1) == 1 else d
            for d1 in (d1, d1 + 1, d1 + m1, (d1 + p1 - 1) % m1, (d1 + q1 - 1) % m1):
                say("criteria", 2 * L, e1, p1, q1, d1, to=good(e1, p1, q1, d1))
        for d in (2**L - 1, 2**L + 1, 2**L + 3):
            if gcd(d, m) == 1:
                say("criteria", 2 * L, pow(d, -1, m), p, q, d, to=d > 2**L)
                say("privateExponent", 2 * L, pow(d, -1, m), p, q, to=d if d > 2**L else None)
    say("privateExponent", 8, 5, 8, 8, to=None); say("privateExponent", 2, 4, 8, 8, to=None)
    say("privateExponent", 2, 5, 8, 8, to=3); say("privateExponent", 2, 7, 8, 8, to=None)
    for p, p1, p2 in ((29, 7, 5), (29, 7, 15), (29, 14, 5), (29, 5, 7), (29, 7, 7), (29, 5, 5), (29, 1, 5), (29, 2, 3)):
        say("Auxiliary", p, p1, p2, to=(p1, p2) in ((7, 5), (2, 3)))
    for nlen, s in ((2048, 8), (2047, 8), (2046, 8), (2049, 8), (2048, 9), (2048, 7)):
        say("getSeed", nlen, s, "x1234", to=[0x1234] if nlen == 2048 and s < 9 else ["fail"] * (1 + (s > 8)))
    for nlen, (lo, hi, top) in ((2048, (140, 1007, 494)), (3071, (140, 1007, 494)), (3072, (170, 1518, 750)),
                                (4095, (170, 1518, 750)), (4096, (200, 2030, 1005)), (8192, (200, 2030, 1005))):
        say("TableA1-default", nlen, to=hi)
        for c, (N1, N2) in itertools.product((0, 5), ((lo, lo + 1), (lo + 1, lo), (lo + 1, lo + 1), (1, 1), (1, lo + 1), (lo + 1, 1),
                (0, 1), (1, 0), (2, 1), (1, 2), *((s - 300 + i, 300) for s in (hi, hi - 3, top) for i in (0, 1)))):
            most = hi - 3 * (c > 0)
            say("TableA1", nlen, c, N1, N2, to=(lo, most, top, min(N1, N2) > lo and N1 + N2 <= most, min(N1, N2) > lo and N1 + N2 <= top))
            if nlen % 2 == 0 == c:
                say("acceptable", nlen // 2, N1, N2, to=all(N == 1 or N > lo for N in (N1, N2)) and N1 + N2 <= top)
    say("acceptable", 1023, 1, 1, to=0); say("acceptable", 1535, 141, 141, to=1); say("acceptable", 2047, 171, 171, to=1)
    for N, s in ((223, None), (224, 112), (255, 112), (256, 128), (383, 128), (384, 192), (511, 192), (512, 256)):
        say("Table1", N, to=s)

def methods():
    """The five methods at 2046, 2048 and 2050 bits. The tests pass chosen numbers only, and 3 divides e."""
    e, S = 65541, Seeded("SHA-256", 4)
    def refusals(op, tail, strength=()):
        for nlen, e1, s in ((2048, 1, 16), (2048, e + 1, 16), (2048, e, 17), (2049, e, 16), (2048, e, 256), (2048, e, 257)):
            if strength or s == 16:
                say(op, nlen, e1, *[s] * len(strength), tail, to=["fail"] * (1 + (nlen % 2 or s > 256)))
    for (seed, L), N in itertools.product(SEEDS, ((1, 1, 1, 1), (141, 150, 142, 160))):
        p, _, _, s = S.construct(L, N[0], N[1], seed, e)
        q, _, _, t = S.construct(L, N[2], N[3], s, e)
        op, tail = f"provable{'Primes' if N[0] == 1 else 'WithProvable'}-SHA-256 x{seed:08x}", " ".join(map(str, N)) * (N[0] > 1)
        say(op, 2 * L, e, 16, tail, to=(p, q))
        say(op, 2046, e, 16, tail, to=None); refusals(op, tail, [1])
        if N[0] == 1 and L == 1024:
            say(f"provableQ-SHA-256 x{seed:08x}", 2048, e, 1, 1, p + 2**924, to=q)
            say(f"provableQ-SHA-256 x{seed:08x}", 2048, e, 1, 2, p, to=None)
            say(f"provable-SHA-256 x{seed:08x}", L, 4, 1, e, to=None)
    # With seeds of one octet, the first q is close to p, and step 8 returns to step 7.
    for name, s, N in (("provablePrimes-SHA-512/224", 145, (1, 1)), ("provableWithProvable-SHA-256", 35, (141, 150))):
        T = Seeded(name.split("-", 1)[1], 1)
        p, q, r = (u := T.construct(1024, *N, s, e)), (u := T.construct(1024, *N, u[3], e)), T.construct(1024, *N, u[3], e)
        assert close(2048, p[0], q[0])
        say(f"{name} x{s:02x}", 2048, e, 4, *N * 2 * (N[0] > 1), to=(p[0], r[0]))
    for N in ((140, 141, 141, 141), (141, 141, 300, 195), (300, 195, 141, 141)):
        say(op, 2048, e, 16, *N, to=("fail", "fail"))
    N, seed, aux = (170, 180, 141, 142), rng.getrandbits(32), []
    for n in N + N[2:] * 2:
        aux.append((r := S.ST(n, r[1] if aux else seed))[0])
    odd, lengths = lambda i: aux[i] - 2 * (i % 3), " ".join(map(str, N))
    for L, a, c in ((1023, 0, 0), (1024, 0, 5), (1024, 3, 0), (1025, 7, 1)):
        nlen, D, inside = 2 * L, 2**(L - 100), lambda: rng.randrange(root(L) + 2**(L - 4), 2**L - 2**(L - 4))
        allowed = lambda *r: r if L > 1023 else None
        p, q, bad = (next(v for v in iter(lambda: adjust(r, inside()), 0) if (gcd(v - 1, e) == 1) == want)
                     for r, want in ((a, 1), (c, 1), (c, 0)))
        op, tail = f"probablePrimes fail {row(p, q, bad, p + 8 + (q - p) % 8)}", f"{a} {c} {row(5, p)} {row(p + 8, bad, q)}"
        say(op, nlen, e, tail, to=allowed(p, q))
        if a == 3:
            refusals(op, tail)
            for i in (1, 0):  # the last candidate that the limit allows, and the next
                say(op, nlen, e, a, c, row(f"fail {5 * nlen - i} {2**L - 13}", p), row(q), to=(p, q) if i else None)
                say(op, nlen, e, a, c, row(p), row(f"fail {10 * nlen - i} {2**L - 13}", q), to=(p, q) if i else None)
        # The first candidate from each of these starts fails the check of the GCD.
        barred = lambda i, r: next(v for v in iter(inside, 0) if factor(bool, *aux[i:i + 2], nlen, 1, r, [v]) != factor(bool, *aux[i:i + 2], nlen, e, r, [v]))
        X = barred(0, a)
        p = factor(bool, *aux[:2], nlen, e, a, [X])[0]
        for Xq in ([barred(2, c), X, X], *(l for v in (X - D, X + D + 1, X - D - 1) for l in ([v, inside(), X], [X, v, inside()]))):
            qs = [factor(bool, *aux[2 + 2 * i:4 + 2 * i], nlen, e, c, [v])[0] for i, v in enumerate(Xq)]
            far = next(i for i in range(3) if not close(nlen, p, qs[i]) and not close(nlen, X, Xq[i]))
            firsts = [factor(bool, *aux[2 * i:2 * i + 2], nlen, 1, r, [v])[0] for i, r, v in ((0, a, X), (1, c, Xq[0]))]
            test, starts = f"fail {row(p, *qs, *firsts)}", f"3 {' '.join(row(v) for v in Xq)}"
            ops = ((f"probableWithProvable-SHA-256 x{seed:08x}", [16], f"{a} {c} {lengths} {row(X)} {starts}"),
                   (f"probableWithProbable fail {row(*aux)}", [], f"{a} {c} {lengths} {odd(0)} {odd(1)} {row(X)} "
                    f"{row(odd(2), odd(4), odd(6))} {row(odd(3), odd(5), odd(7))} {starts}"))
            for op, strength, tail in ops:
                say(op, test, nlen, e, *strength, tail, to=allowed(p, qs[far]))
        if L == 1024:
            for op, strength, tail in ops:
                refusals(f"{op} {test}", tail.replace(starts, f"1 {row(X)}"), strength)
                say(op, f"fail {row(p)}", nlen, e, *strength, tail, to=None)
            for i, N1 in itertools.product((0, 1), ((141, 141, 141, 141), (500, 507 - 3 * (a > 0), 141, 141), (141, 141, 500, 507 - 3 * (c > 0)))):
                N1 = [n + i * (n > 500) - i * (N1[0] == N1[2] and j % 3 == 0) for j, n in enumerate(N1)]
                v = [2**n - 1 for n in N1]
                say(ops[0][0], test, nlen, 1, 16, a, c, *N1, row(X), 1, row(X), to=["fail"] * (1 + i))
                say(ops[1][0], test, nlen, 1, a, c, *N1, v[0], v[1], row(X), row(v[2]), row(v[3]), 1, row(X), to=["fail"] * (1 + i))

SEEDS = ((94, 1024), (0, 1025))  # with the first, e changes q

def der(tag, body):
    return bytes([tag, len(body)]) + body

def rsa():
    while True:
        p, q = prime(rng.randrange(330, 340)), prime(340)
        if gcd(65537, (p - 1) * (q - 1)) == 1:
            break
    key = RSA.construct((p * q, 65537, pow(65537, -1, lcm(p - 1, q - 1)), p, q), consistency_check=False)
    name, h = rng.choice([("SHA-224", SHA224), ("SHA-256", SHA256)])
    hLen, M, emBits = h.digest_size, rng.randbytes(rng.randrange(40)), key.n.bit_length() - 1
    for g, mask in ((0, lambda s, n: pss.MGF1(s, n, h)), (128, lambda s, n: SHAKE128.new(s).read(n)), (256, lambda s, n: SHAKE256.new(s).read(n))):
        for sLen in (0, hLen, hLen + 1, rng.randrange(hLen)):
            salt = rng.randbytes(sLen)
            S = pss.new(key, mask_func=mask, salt_bytes=sLen, rand_func=lambda n: salt).sign(h.new(M))
            say(f"PSS-sign-{name}", g, sLen, x(M), x(salt), key.n, key.d, to=[x(S)] if sLen <= hLen else ["fail"] * 2)
            say(f"PSS-verify-{name}", g, sLen, x(M), x(S), key.n, key.e, to=sLen <= hLen)
            say(f"PSS-verify-{name}", g, sLen, x(M + b"."), x(S), key.n, key.e, to=0)
            say(f"recoveredDB-{name}", g, x(S), key.n, key.e, to=x(bytes(ceil(emBits, 8) - hLen - sLen - 2) + b"\1" + salt))
    say(f"recoveredDB-{name}", 0, x(key.n.to_bytes(99, "big")), key.n, key.e, to=None)
    for k in (33, 34, 35):
        n, EM = 256**k - 1, b"\x7f" + rng.randbytes(k - 1)
        DB = bytes(a ^ c for a, c in zip(EM, SHAKE128.new(EM[-33:-1]).read(k - 33)))
        say("recoveredDB-SHA-256", 128, x(EM), n, 1, to=x(bytes([DB[0] & 127]) + DB[1:]) if k > 33 else None)
    say("recoveredDB-SHA-256", 128, x(b"\1" + bytes(40)), 256**40 + 1, 1, to=None)
    for DB in (b"", b"\0\0", b"\1", b"\0\1", b"\0\2ab", b"\1\0\0", b"\0\0\1abc"):
        say("actualSaltLength", x(DB), to=len(DB.lstrip(b"\0")) - 1 if any(DB) else None)
    digest, arcs, oid = H("SHA-256", M), row(2, 16, 840, 1, 101, 3, 4, 2, 1), bytes.fromhex("608648016503040201")
    info = lambda oid=oid, parameters=b"\5\0", digest=digest: der(48, der(48, der(6, oid) + parameters) + der(4, digest))
    T, pad = info(), b"\0\1" + b"\xff" * 9 + b"\0"
    for EM, right, after in ((pad + T, 1, 1), (b"\0\1\0" + T, 1, 1), (T, 1, 0), (T[1:], 0, 0), (b"\0\2" + pad[2:] + T, 1, 0),
            (b"\1" + pad[1:] + T, 1, 0), (pad[:5] + b"\xfe" + pad[6:] + T, 1, 0), (pad[:-1] + b"\1" + T, 1, 0), (pad + b"\0" + T, 1, 0),
            (pad + T + b"\0", 0, 0), (pad + info(oid[:-1] + b"\2"), 0, 0), (pad + info(parameters=b"\4\0"), 0, 0),
            (pad + info(parameters=b""), 0, 0), (pad + info(parameters=b"", digest=digest + b"ab"), 0, 0), (pad + T[:-1], 0, 0)):
        say("recoveredHash-SHA-256", arcs, x(EM), to=(51, *(x(digest) if w else "fail" for w in (right, after))))
    say("recoveredHash-SHA-256", row(9), x(pad + T), to=["fail"] * 3)
    for n in range(8):
        say("extract", n, "x0001ff00abcd", to=(x(bytes.fromhex("0001ff00abcd")[6 - n:]) if n < 7 else "fail", "xabcd" if n == 2 else "fail"))

def reduce(v, l, n, eps):
    r = Fraction(2**l % (n - 1), n - 1)
    return None if 2**l < n or 2 * r * (1 - r) * (n - 1) > eps * 2**l or eps > Fraction(1, 2**64) else v % (n - 1) + 1

class Small:
    """A curve of prime order over a small prime field."""
    def __init__(self):
        while True:
            self.p, self.a, self.b = p, a, c = prime(rng.randrange(4, 8)), rng.randrange(7), rng.randrange(1, 7)
            points = [(u, v) for u in range(p) for v in range(p) if (v * v - u**3 - a * u - c) % p == 0]
            self.n = len(points) + 1
            if isPrime(self.n) and self.n > 4 and (4 * a**3 + 27 * c * c) % p:
                self.G = rng.choice(points)
                return
    def add(self, P, Q):
        if not P or not Q:
            return P or Q
        if P[0] == Q[0] and (P[1] + Q[1]) % self.p == 0:
            return None
        l = (3 * P[0]**2 + self.a) * pow(2 * P[1], -1, self.p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, self.p)
        u = (l * l - P[0] - Q[0]) % self.p
        return u, (l * (P[0] - u) - P[1]) % self.p
    def mul(self, k, P=0):
        R = None
        for _ in range(k % self.n):
            R = self.add(R, self.G if P == 0 else P)
        return R
    def domain(self, n=None):
        return f"{self.p} {self.a} {self.b} {self.G[0]} {self.G[1]} {n or self.n} 1"
    def pair(self, d, e, k):
        r = self.mul(k)[0] % self.n
        return r, pow(k, -1, self.n) * (e + r * d) % self.n

def fill(name, nlen, K, V):
    T, mac = b"", lambda K, m: hmac.new(K, m, lambda d=b"": Digest(name, d)).digest()
    while 8 * len(T) < nlen:
        T += (V := mac(K, V))
    return V, T, mac

class Digest:
    def __init__(self, name, d):
        self.name, self.d, self.block_size, self.digest_size = name, d, BLOCK.get(name, 64), len(H(name, b""))
    def update(self, d): self.d += d
    def digest(self): return H(self.name, self.d)
    def copy(self): return Digest(self.name, self.d)

def search(name, n, nlen, K, V):
    """None if the state returns, as it can with a short hash function, so that the loop never ends."""
    seen = set()
    while (K, V) not in seen:
        seen.add((K, V))
        V, T, mac = fill(name, nlen, K, V)
        if 0 < (k := left(int.from_bytes(T, "big"), 8 * len(T), nlen)) < n:
            return k
        V = mac(K := mac(K, V + b"\0"), V)

def deterministic(name, n, d, h):
    seed, mac = d.to_bytes(ceil(n.bit_length(), 8), "big") + bits2octets(int.from_bytes(h, "big"), 8 * len(h), n), fill(name, 0, 0, 0)[2]
    K, V = bytes(len(h)), b"\1" * len(h)
    for octet in (b"\0", b"\1"):
        V = mac(K := mac(K, V + octet + seed), V)
    return search(name, n, n.bit_length(), K, V)

def ecdsa():
    n, l = rng.getrandbits(rng.randrange(2, 20)) + 2, rng.randrange(90, 99)
    v, r = rng.getrandbits(l), 2**l % (n - 1)
    exact = Fraction(2 * r * (n - 1 - r), (n - 1) * 2**l)
    for eps in (exact, exact * Fraction(999, 1000), Fraction(1, 2**64), Fraction(1001, 1000 * 2**64), Fraction(0)):
        say("modularReduction", b(v, l), n, eps.numerator, eps.denominator, to=reduce(v, l, n, eps))
    for l, n in ((3, 9), (3, 5), (0, 2), (1, 2), (3, 8), (70, 2**70), (70, 2**70 + 1), (70, 2**70 - 1)):
        say("modularReduction", b(2**l - 1, l), n, 1, 2**64, to=reduce(2**l - 1, l, n, Fraction(1, 2**64)))
    say("modularReduction", "b101", 1, 0, 1, to=("fail", "fail")); say("modularReduction", "b101", 3, -1, 2**70, to=("fail", "fail"))
    for l, n in ((4, 0), (4, 1), (4, 2), (4, 15), (4, 16), (4, 17), (4, rng.randrange(2, 16))):
        for v in {0, max(n - 2, 0), min(max(n - 1, 0), 15), rng.randrange(16)}:
            say("discard", b(v, l), n, to=v + 1 if 1 < n < 2**l and v <= n - 2 else None)
    E = Small()
    point = lambda P: list(P) if P else ["fail"]
    for N, low in ((223, 1), (224, 1), (224, 0), (225, 1)):
        n, t = low * rng.getrandbits(N) | 1 << N - 1, rng.randrange(64, 70)
        for v in (rng.randrange(n - 1), n - 2, n - 1, min(n + 5, 2**N - 1), "fail"):
            d = v + 1 if v != "fail" and v <= n - 2 and N > 223 else None
            say("secretRejection", n, v, to=d)
            say("keyPairRejection", E.domain(n), v, to=d and [d, *point(E.mul(d))])
        for t, v in ((t, rng.getrandbits(N + t) | 1 << N + t - 1), (64, rng.getrandbits(N + 64)), (63, 5), (t, "fail")):
            say("secretExtraBits", n, t, v, to=v % (n - 1) + 1 if v != "fail" and N > 223 and t > 63 else None)
            for l in (N + t, N + t - 3):
                w = v if v == "fail" else v % 2**l
                d = reduce(w, l, n, Fraction(1, 2**t)) if v != "fail" and N > 223 else None
                say("keyPairExtraBits", E.domain(n), t, l, w, to=("fail", "fail") if t < 64 else d and [d, *point(E.mul(d))])
    k = rng.randrange(1, 12)
    for n in (2**k - 1, 2**k, 2**k + 1):
        for l in range(k - 1, k + 4):
            v, c = rng.getrandbits(l) | 1, (n - 1).bit_length()
            v %= 2**l
            say("e", n, b(v, l), to=(v if n.bit_length() >= l else left(v, l, c), left(v, l, c)))
    name = rng.choice(["cut-1", "cut-2", "cut-5", "SHA-256", "SHA3-224"])
    h = H(name, b"")
    K, V, nlen = rng.randbytes(len(h)), rng.randbytes(len(h)), rng.choice([0, 8 * len(h), 8 * len(h) + 1, rng.randrange(99)])
    say(f"fill-{name}", nlen, x(K), x(V), to=tuple(map(x, fill(name, nlen, K, V)[:2])))
    for n, nlen in ((2, 2), (3, 2), (5, 4), (2**20 + 9, 21)):
        if k := search(name, n, nlen, K, V): say(f"while-{name}", n, nlen, x(K), x(V), to=k)
    n = rng.getrandbits(8 * len(h) - 3) | 1 << 8 * len(h) - 4
    for n, h in ((n, (8 * n + 3).to_bytes(len(h), "big")), (n, K), (2**70 + 5, V), (256, V), (rng.getrandbits(300) + 2, K)):
        d = rng.randrange(1, n)
        if k := deterministic(name, n, d, h): say(f"secretDeterministic-{name}", n, d, x(h), to=k)
    d, n = rng.randrange(1, E.n), E.n
    for _ in range(6):
        M = rng.randbytes(3)
        e = left(int.from_bytes(h := H("SHA-256", M), "big"), 256, n.bit_length())
        ks = sorted(range(1, n), key=lambda k: (all(E.pair(d, e, k)), rng.random()))[rng.randrange(2):4] + [next(k for k in range(1, n) if all(E.pair(d, e, k)))]
        r, s = next(E.pair(d, e, k) for k in ks if all(E.pair(d, e, k)))
        say("ECDSA-sign-SHA-256", E.domain(), x(M), d, row(*ks), to=(r, s))
        σ = E.pair(d, e, deterministic("SHA-256", n, d, h))
        say("ECDSA-deterministic-SHA-256", E.domain(), x(M), d, to=σ if all(σ) else None)
        for r, s in ((r, s), (r + n, s), (r, s + n), (r - n, s), (r, s - n), (0, s), (r, 0), (n, s), (r, n), (1, n - 1), (n - 1, 1),
                     (-e * pow(d, -1, n) % n, s), (rng.randrange(n), rng.randrange(n))):
            R = 0 < r < n and 0 < s < n and E.mul((e + r * d) * pow(s, -1, n))
            say("ECDSA-verify-SHA-256", E.domain(), x(M), r, s, *E.mul(d), to=bool(R) and R[0] % n == r)
    say("pair", E.domain(2 * n), d, e, 2, to=None); say("pair", E.domain(n + n * n), 1, e, 1, to=(E.G[0] % (n + n * n), (e + E.G[0]) % (n + n * n)))
    say("pair", E.domain(2 * n + 1), d, e, n, to=None); say("ECDSA-sign-SHA-256", E.domain(2 * n), x(M), d, row(2, 1), to=None)
    say("ECDSA-verify-SHA-256", E.domain(2 * n), x(M), 1, 2, *E.G, to=0)

def edges():
    """Valid signatures at the ends of the ranges, s = 0 in the deterministic variant, and the limit of B.6, step 32."""
    E = next(E for E in iter(Small, 0) if {1, E.n - 1} <= {E.mul(k)[0] % E.n for k in range(1, E.n)})
    n, seen = E.n, set()
    for M, d in itertools.product((bytes([m]) for m in range(256)), range(1, n)):
        e = left(int.from_bytes(h := H("SHA-256", M), "big"), 256, n.bit_length())
        for i, v in {p for k in range(1, n) if all(E.pair(d, e, k)) for p in enumerate(E.pair(d, e, k)) if p[1] in (1, n - 1)} - seen:
            seen.add((i, v))
            say("ECDSA-verify-SHA-256", E.domain(), x(M), *next(σ for k in range(1, n) if all(σ := E.pair(d, e, k)) and σ[i] == v), *E.mul(d), to=1)
        if "s" not in seen and (σ := E.pair(d, e, deterministic("SHA-256", n, d, h)))[0] and not σ[1]:
            seen.add("s"); say("ECDSA-deterministic-SHA-256", E.domain(), x(M), d, to=None)
        if len(seen) == 5:
            break
    S, t = Seeded("SHA-224", 1), next(t for t in itertools.count(2**18 + 2**16) if not isPrime(2062 * t + 1) and isPrime(2062 * t + 2063))
    for i in (1, 2):
        say("ST-long-SHA-224 x07", 30, 1031, 5, t, 125 - i, to=S.long(30, 1031, 5, t, 7, 125 - i))

def libraries():
    for name, B in BLOCK.items():
        m = rng.randbytes(rng.randrange(200))
        say(f"hash-{name}", x(m), to=(x(H(name, m)), B, 8 * len(H(name, m)))); say(f"hash-bytes-{name}", x(m), to=x(H(name, m)))
    for curve, name, h in ((ec.SECP224R1(), "SHA-256", hashes.SHA256()), (ec.SECP256R1(), "SHA3-224", hashes.SHA3_224())):
        n, M, tail = curve.group_order, rng.randbytes(50), f"{name}-P-{curve.key_size}"
        key = ec.derive_private_key(d := rng.randrange(1, n), curve)
        r, s = utils.decode_dss_signature(key.sign(M, ec.ECDSA(h, deterministic_signing=True)))
        e, Q = left(int.from_bytes(H(name, M), "big"), 8 * h.digest_size, n.bit_length()), key.public_key().public_numbers()
        say(f"ECDSA-deterministic-{tail}", x(M), d, to=(r, s))
        say(f"ECDSA-sign-{tail}", x(M), d, 1, (e + r * d) * pow(s, -1, n) % n, to=(r, s))
        say(f"ECDSA-verify-{tail}", x(M), r, s, Q.x, Q.y, to=1)

def edwards(name, p, a, d, n, c, size, prehash):
    key = ECC.construct(curve=name, seed=(seed := rng.randbytes(size)))
    G = ECC._curves[name].G
    Q, encode = key.public_key().export_key(format="raw"), lambda u, v: (v | (u & 1) << 8 * size - 1).to_bytes(size, "little")
    expand = lambda m: hashlib.sha512(m).digest() if size == 32 else hashlib.shake_256(m).digest(114)
    clamp = lambda h: (v := int.from_bytes(h[:size], "little") & 2**(p.bit_length() - 1) - 2**c | 2**(p.bit_length() - 1))
    bits = lambda h: "b" + "".join(f"{o:08b}"[::-1] for o in h)
    say(f"{name}-parameters", to=(p, n, c, 8 * size))
    say(f"{name}-expand", x(seed), to=(bits(h := expand(seed)), clamp(h), x(h[size:])))
    for v in (bytes(2 * size), b"\xff" * 2 * size):
        say(f"{name}-s", x(v), to=clamp(v))
    for m in (2**125 - 3, 2**125 - 2):
        say(f"{name}-short", m, "x0000", to=size > 32 or m + 2 < 2**125)
    for k in range(1, 9):
        u, v = map(int, (G * k).xy)
        say(f"{name}-encode", u, v, to=x(encode(u, v))); say(f"{name}-decode", x(encode(u, v)), to=(u, v))
    for v in (0, 1, 2, 3, p - 1, p, p + 1, 2**(8 * size - 1) - 1, 2**(8 * size - 2) + 1, *(rng.randrange(p) for _ in range(4))):
        w = (v * v - 1) * pow(d * v * v - a, -1, p) % p
        u = v < p and (w == 0 or pow(w, p // 2, p) == 1) and [int(Integer(w).sqrt(p))]
        for sign in (0, 1):
            say(f"{name}-decode", x(encode(sign, v)), to=(u[0] if u[0] % 2 == sign else p - u[0], v) if u and (w or not sign) else None)
    # T has order 4, and N order 2.
    T, N, one = (int(Integer(a % p).sqrt(p)), 0), (0, p - 1), (0, 1)
    add = lambda P, R: (((P[0] * R[1] + R[0] * P[1]) * pow(1 + (t := d * P[0] * R[0] * P[1] * R[1]), -1, p)) % p, (P[1] * R[1] - a * P[0] * R[0]) * pow(1 - t, -1, p) % p)
    mul = lambda k: tuple(map(int, (G * k).xy))
    for t, u, R, A in ((17, 3, mul(2), mul(5)), (17, 3, add(mul(2), T), mul(5)), (17, 3, mul(2), add(mul(5), N)), (18, 3, mul(2), mul(5))):
        say(f"{name}-holds", 1, t, u, *R, *A, to=t == 17); say(f"{name}-holds", 0, t, u, *R, *A, to=t == 17 and (R, A) == (mul(2), mul(5)))
    say(f"{name}-keyPair", x(seed), to=(x(seed), x(Q))); say(f"{name}-keyPair", "fail", to=None)
    M, O = rng.randbytes(20), encode(*one)
    for ph, C in ((0, b""), (0, b"context"), (1, b""), (1, b"context")):
        op = name + "ph" * ph
        S = eddsa.new(key, "rfc8032", None if size == 32 and not ph else C).sign(prehash(M) if ph else M)
        say(f"{op}-sign", x(M), x(seed), x(Q), x(C), to=x(S))
        say(f"{op}-verify", len(C) % 2, x(M), x(S), x(Q), x(C), to=1)
        if C:
            say(f"{op}-verify", 0, x(M), x(encode(*N) + bytes(size)), x(O), x(C), to=0)
            say(f"{op}-verify", 1, x(M), x(encode(*N) + bytes(size)), x(O), x(C), to=1)
            say(f"{op}-verify", 0, x(M), x(O + n.to_bytes(size, "little")), x(O), x(C), to=0)
            say(f"{op}-verify", 0, x(M), x(encode(*mul(n - 1)) + (n - 1).to_bytes(size, "little")), x(O), x(C), to=1)
            say(f"{op}-verify", 0, x(M), x(encode(1, 1) + bytes(size)), x(O), x(C), to=0)
            say(f"{op}-verify", 0, x(M), x(O + bytes(size)), x(encode(1, 1)), x(C), to=0)

for _ in range(count):
    numbers(); tests(); keys()
for _ in range(ceil(count, 4)):
    provable(); ecdsa()
uses(); criteria(); last_candidate(); rsa(); rsa(); libraries(); methods()
edwards("Ed25519", 2**255 - 19, -1, -121665 * pow(121666, -1, 2**255 - 19), 2**252 + 27742317777372353535851937790883648493, 3, 32, SHA512.new)
edwards("Ed448", 2**448 - 2**224 - 1, 1, -39081, 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885, 2, 57, SHAKE256.new)
edges()
