#!/usr/bin/env python3
"""Sp800186.py SEED COUNT: vectors on random inputs. OpenSSL, through the package cryptography, gives points on the
prime curves. On small fields the results are found by search, and the rest is computed from the mathematics."""
import functools, hashlib, math, operator, random, sys
from fractions import Fraction
from cryptography.hazmat.primitives.asymmetric import ec
import BinaryField as B
from Domain import SMALL, add, curve, mul, name, neg, on, points, show, size

rng = random.Random(int(sys.argv[1]))
p25519, p448 = 2**255 - 19, 2**448 - 2**224 - 1
is_prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
least_root = lambda p, a: next((x for x in range(p) if (x * x - a) % p == 0), "fail")
order = lambda E, P: next(k for k in range(1, 999) if mul(E, k, P) is None)

def openssl():
    for nist, C in ("P-192", ec.SECP192R1), ("P-224", ec.SECP224R1), ("P-256", ec.SECP256R1), ("P-384", ec.SECP384R1), \
                   ("P-521", ec.SECP521R1), ("secp256k1", ec.SECP256K1):
        d, x, t = rng.randrange(1, C.group_order), rng.randrange(2 ** (C.key_size - 1)), rng.randrange(2)
        Q = ec.derive_private_key(d, C()).public_key().public_numbers()
        print(f"public-{nist} {d} => {Q.x} {Q.y}\nvalidate-{nist} {Q.x} {Q.y} => 1 1")
        try:
            y = ec.EllipticCurvePublicKey.from_encoded_point(C(), bytes([2 + t]) + x.to_bytes((C.key_size + 7) // 8, "big"))
            print(f"decompress-{nist} {x} {t} => 1 {x} {y.public_numbers().y}")
        except ValueError:
            print(f"decompress-{nist} {x} {t} => fail")

def weierstrass():
    K = rng.choice(SMALL)
    q, E = size(K), curve(rng, K)
    Ps = points(E)
    if len(Ps) == 1:
        return
    G = rng.choice(Ps[1:])
    n = order(E, G)
    head = f"{name(K)} {E[1]} {E[2]} {show(G)} {n} {len(Ps) // n}"
    bit = lambda P: P[1] % 2 if len(K) == 1 else B.mul(*K, P[1], B.inverse(*K, P[0])) % 2
    print(f"validate {head} fail => 0 0\ncompress {head} fail => fail\ndecompress {head} fail => 1 fail")
    for P in rng.sample(Ps[1:], min(4, len(Ps) - 1)) + [P for P in Ps[1:] if P[0] < 2]:
        print(f"validate {head} {show(P)} => 1 {int(mul(E, n, P) is None)}\ncompress {head} {show(P)} => {P[0]} {bit(P)}")
        for Q in (P[0] + q, P[1]), (P[0], P[1] + q), (rng.randrange(q), rng.randrange(q)):
            if Q not in Ps:
                print(f"validate {head} {show(Q)} => 0 0")
    for x in range(min(q, 8)):
        for t in 0, 1:
            found = [P for P in Ps[1:] if P[0] == x and bit(P) == t]
            print(f"decompress {head} {x} {t} =>", "1 " + show(*found) if found else "fail")

def edwards_add(p, a, d, P, Q):
    (x, y), (s, t) = P, Q
    return (x * t + s * y) * pow(1 + d * x * s * y * t, -1, p) % p, (y * t - a * x * s) * pow(1 - d * x * s * y * t, -1, p) % p

def edwards_mul(p, a, d, k, P):
    R = 0, 1
    for bit in bin(k)[2:]:
        R = edwards_add(p, a, d, R, R)
        R = edwards_add(p, a, d, R, P) if bit == "1" else R
    return R

def models():
    """A complete Edwards curve, with the Montgomery and Weierstrass curves that belong to it."""
    p = rng.choice([11, 13, 17, 29, 31])
    inv = lambda v: pow(v, -1, p)
    a, d = rng.randrange(1, p) ** 2 % p, rng.choice([d for d in range(p) if least_root(p, d) == "fail"])
    A, Bm = 2 * (a + d) * inv(a - d) % p, 4 * inv(a - d) % p
    wa, wb = (3 - A * A) * inv(3 * Bm * Bm) % p, (2 * A**3 - 9 * A) * inv(27 * Bm**3) % p
    Ps = [(x, y) for x in range(p) for y in range(p) if (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0]
    for x, y in [(0, 1), (0, p - 1)] + rng.sample(Ps, 3):
        M = ((1 + y) * inv(1 - y) % p, (1 + y) * inv((1 - y) * x) % p) if x else None if y == 1 else (0, 0)
        W = M and ((M[0] * inv(Bm) + A * inv(3 * Bm)) % p, M[1] * inv(Bm) % p)
        assert on(((p,), wa, wb), W)
        print(f"from-edwards {p} {a} {d} {x} {y} => {A} {Bm} {show(M, W)}")
        print(f"from-montgomery {p} {A} {Bm} {show(M)} => {a} {d} {wa} {wb} {x} {y} {show(W)}")
        n = rng.choice([len(Ps), len(Ps) // 2, len(Ps) // 4])
        full = int(edwards_mul(p, a, d, n, (x, y)) == (0, 1) and M is not None)
        print(f"validate-edwards {p} {a} {d} {n} {x} {y} => 1 {full}")
        print(f"validate-montgomery {p} {A} {Bm} {n} {show(M)} => {int(M is not None)} {full}")
        for s, t in (p, 0), (0, p), (0, 2):
            if ((x + s), (y + t) % (2 * p)) not in Ps:
                if t != 2 or (x, (y + 2) % p) not in Ps:
                    print(f"validate-edwards {p} {a} {d} {len(Ps)} {x + s} {(y + t) % p if t == 2 else y + t} => 0 0")
            if M and (t != 2 or (Bm * (M[1] + 2) ** 2 - M[0] ** 3 - A * M[0] ** 2 - M[0]) % p):
                print(f"validate-montgomery {p} {A} {Bm} {len(Ps)} {M[0] + s} {(M[1] + t) % p if t == 2 else M[1] + t} => 0 0")

def auxiliary():
    p = rng.choice([3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 61, 73, 97, 101, 109, 193, 257, 641])
    u, v, x0 = rng.randrange(p), rng.randrange(1, p), rng.randrange(2)
    for a in 0, u, rng.randrange(p):
        print(f"sqrt {p} {a} =>", least_root(p, a))
        print(f"select {p} {a} {x0} =>", "fail" if a == 0 and x0 else a if a % 2 == x0 else p - a)
        print(f"legendre {p} {a} =>", 0 if a == 0 else p - 1 if least_root(p, a) == "fail" else 1,
              next(z for z in range(p) if least_root(p, z) == "fail"))
        for op in ["sqrt-3-mod-4"] * (p % 4 == 3) + ["sqrt-5-mod-8"] * (p % 8 == 5):
            print(f"{op} {p} {a} {v} =>", least_root(p, a * pow(v, -1, p)))
    print(f"inverse {p} {v} =>", pow(v, -1, p))
    k = rng.randrange(1, 999) << rng.randrange(9)
    s = (k & -k).bit_length() - 1
    print(f"factorTwos {k} => {k >> s} {s}\nelement {p} {k} => {k % p}\nbits 18 {k} => b{k:018b} {k}")
    K = rng.choice([(1, 1), (3, 3), (5, 5), (7, 3), (9, 3)])
    q, w = size(K), rng.randrange(size(K))
    powers = [B.power(*K, w, 2**i) for i in range(K[0])]
    xor = lambda l: l[0] ^ xor(l[1:]) if l else 0
    solvable = any(B.mul(*K, x, x ^ 1) == w for x in range(q))
    print(f"binary {name(K)} {w} =>", next(x for x in range(q) if B.mul(*K, x, x) == w), int(not solvable),
          xor(powers[::2]), xor(powers[::2]) if solvable else "fail")
    print(f"element {name(K)} {k} => {k % q}")
    if w:
        print(f"inverse {name(K)} {w} =>", next(x for x in range(q) if B.mul(*K, x, w) == 1))

def H(d, s):
    return int.from_bytes(hashlib.sha1(s.to_bytes(20, "big")).digest(), "big") if d == 160 else (s + 3) ** 3 // 5 % 2**d

def seeds():
    d = rng.choice([3, 4, 5, 8, 160])
    s = rng.choice([2**d - 1, rng.randrange(2**d)])
    def string(s, v, w):
        c = 0
        for i in range(v + 1):
            c = c << d | H(d, (s + i) % 2**d)
        return c % 2 ** (v * d + w)
    prime = lambda p, s: string(s, (p.bit_length() - 1) // d, (p.bit_length() - 1) % d)
    binary = lambda m, s: string(s, (m - 1) // d, (m - 1) % d + 1)
    p = rng.choice([11, 17, 23, 31, 37, 61, 127, 257, p25519])
    c, m = prime(p, s), rng.choice([3, 4, 5, 8, 9, 17, 233])
    for b in {rng.randrange(p)} | {b for b in range(min(p, 300)) if (b * b * c + 27) % p == 0}:
        print(f"verify-prime {d} {p} {b} {s} => {c} {int((b * b * c + 27) % p == 0)}")
    for b in binary(m, s), binary(m, s) ^ 1 << rng.randrange(m):
        print(f"verify-binary {d} {m} {b} {s} => {binary(m, s)} {int(b == binary(m, s))}")
    for a, anything in ((p - 3, 0), (p - 3, 1), (0, 1)) * (p < 62):
        for t in range(s, s + 40):
            c = prime(p, t % 2**d)
            b = next((b for b in range(p) if (c * b * b - a**3) % p == 0), None)
            if c and (4 * c + 27) % p and b is not None and (anything or is_prime(len(points(((p,), a, b))))):
                print(f"generate-prime {d} {p} {s} {a} {anything} => {t % 2**d} {a} {b}")
                break
    i = next((i for i in range(40) if (i % 2**m + 2 * binary(m, (s + i) % 2**d)) % 5 == 0), None)
    if i is not None:
        print(f"generate-binary {d} {m} {s} 5 => {(s + i) % 2**d} {i % 2**m} {binary(m, (s + i) % 2**d)}")

def reductions():
    for nist, p in ("P-224", 2**224 - 2**96 + 1), ("P-256", 2**256 - 2**224 + 2**192 + 2**96 - 1), \
                   ("P-384", 2**384 - 2**128 - 2**96 + 2**32 - 1), ("P-521", 2**521 - 1), ("Curve448", p448):
        A = rng.choice([p * p - 1, rng.randrange(p * p), rng.randrange(p * p)])
        print(f"reduce-{nist} {A} => {A % p}")

def sequences(a, m):
    """s0 + s1 t = (t^m - 1) / (t - 1) times the conjugate, and V = t^m + its conjugate, where t^2 = mu t - 2."""
    mu, x, y, d0, d1 = 2 * a - 1, 1, 0, 0, 0
    for _ in range(m):
        d0, d1, x, y = d0 + x, d1 + y, -2 * y, x + mu * y
    return mu, d0 + mu * d1, -d1, 2 * x + mu * y

def koblitz():
    a, m, C = rng.randrange(2), rng.choice([3, 5, 7, 9, 11, 13, 17, 163]), rng.randrange(6, 12)
    mu, s0, s1, V = sequences(a, m)
    print(f"koblitz-sequences {a} {m} => {s0} {s1} {V}\nkoblitz-curve b 3 3 {a} => {a} 1")
    for k in [rng.randrange(2**m) for _ in range(12)]:
        rnd, f, e = lambda x: math.floor(x + Fraction(1, 2)), [], []
        for s in s0, s1:
            g = s * math.floor(k / Fraction(2) ** (a - C + (m - 9) // 2))
            l = Fraction(rnd(Fraction(g + V * (g >> m), 2 ** ((m + 5) // 2))), 2**C)
            f, e = f + [rnd(l)], e + [l - rnd(l)]
        eta, h0, h1 = 2 * e[0] + mu * e[1], 0, 0
        low, high = e[0] - 3 * mu * e[1], e[0] + 4 * mu * e[1]
        if eta >= 1: h0, h1 = (0, mu) if low < -1 else (1, 0)
        elif high >= 2: h1 = mu
        if eta < -1: h0, h1 = (h0, -mu) if low >= 1 else (-1, h1)
        elif high < -2: h1 = -mu
        q0, q1 = f[0] + h0, f[1] + h1
        print(f"koblitz-reduce {a} {m} {C} {k} =>", k - (s0 + mu * s1) * q0 - 2 * s1 * q1, s1 * q0 - s0 * q1)
    K = rng.choice([(5, 5), (7, 3)])
    E, h = (K, a, 1), 4 - 2 * a
    P, k = mul(E, h, rng.choice(SMALL_KOBLITZ[E])), rng.randrange(size(K))
    print(f"koblitz {name(K)} {a} 1 0 1 1 {h} {C} {k} {show(P)} =>", show(mul(E, k, P)))

SMALL_KOBLITZ = {(K, a, 1): points((K, a, 1)) for K in [(5, 5), (7, 3)] for a in (0, 1)}

def normal():
    """The Gaussian periods of type T in GF(2^m), found inside the ring of polynomials modulo x^p - 1."""
    m, T = rng.choice([(3, 2), (5, 2), (7, 4), (9, 2), (11, 2), (13, 4)])
    p = m * T + 1
    u = rng.choice([u for u in range(1, p) if next(t for t in range(1, p) if pow(u, t, p) == 1) == T])
    period = [sum(1 << 2**i * u**j % p for j in range(T)) for i in range(m)]
    lift = lambda a: sum(period[i] for i in range(m) if a >> (m - 1 - i) & 1)
    def times(a, b):
        c = B.mul(p, 1, lift(a), lift(b))
        c ^= (c & 1) * (2**p - 1)
        return sum((c >> 2**i % p & 1) << (m - 1 - i) for i in range(m))
    a, b = rng.randrange(2**m), rng.randrange(2**m)
    print(f"normal {m} {T} {u} {a} {b} =>", a ^ b, times(a, a), times(a, b))
    rows = [2**m - 1]
    while len(rows) < m:
        rows.insert(0, times(rows[0], b))
    image = functools.reduce(operator.xor, (rows[i] for i in range(m) if a >> (m - 1 - i) & 1), 0)
    print(f"normal-matrix {m} {T} {u} {b} {a} =>", image, *rows)
    print(f"normal-F {m} {T} {rng.choice([1, u * 2 % p])} => fail\nnormal-F {m + 1} {T} {u} => fail")

for _ in range(int(sys.argv[2])):
    for part in weierstrass, models, auxiliary, seeds, reductions, koblitz, normal:
        part()
for _ in range(int(sys.argv[2]) // 10):
    openssl()
