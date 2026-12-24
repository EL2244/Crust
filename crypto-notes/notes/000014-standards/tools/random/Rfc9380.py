#!/usr/bin/env python3
"""Rfc9380.py SEED COUNT: the functions on any field, from Python's integers and hashlib. On small fields the
mappings run on every input, so on all exceptional ones. The suites are compared with Go and Rust in vectors/Rfc9380."""
import hashlib, hmac, itertools, random, sys
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda b: "x" + b.hex()
bit = lambda *b: "b" + "".join(str(int(bool(c))) for c in b)
forever = lambda f: (f() for _ in itertools.count())

class Field:
    """GF(p), or GF(p^2) with I^2 = beta."""
    def __init__(F, p, beta=None):
        F.p, F.beta, F.m = p, beta, 1 if beta is None else 2
        F.q, F.small = p**F.m, p**F.m < 400
        F.name = f"1 {p}" if beta is None else f"2 {p} {beta}"
        F.gen = F(1) if beta is None else F(0, 1)
        F.squares = {str(r * r) for r in F.all()} if F.small else None
        F.nonsquare = next(z for z in forever(F.random) if not z.square())
    def __call__(F, a, b=0): return a if isinstance(a, Elem) else Elem(F, a % F.p, b % F.p)
    def random(F): return F(rng.randrange(F.p), rng.randrange(F.p) * (F.m - 1))
    def nonzero(F): return next(z for z in forever(F.random) if z != 0)
    def all(F): return [F(n % F.p, n // F.p) for n in range(F.q)]
    def inputs(F): return F.all() if F.small else [F(0), F(1), F.random(), F.random(), F.random()]

class Elem:
    def __init__(s, F, a, b): s.F, s.a, s.b = F, a, b
    def __add__(s, o): o = s.F(o); return s.F(s.a + o.a, s.b + o.b)
    def __neg__(s): return s.F(-s.a, -s.b)
    def __sub__(s, o): return s + -s.F(o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o): o = s.F(o); return s.F(s.a * o.a + (s.F.beta or 0) * s.b * o.b, s.a * o.b + s.b * o.a)
    __radd__, __rmul__ = __add__, __mul__
    def __pow__(s, k): return s.F(1) if k == 0 else (s * s) ** (k // 2) * (s if k % 2 else 1)
    def __truediv__(s, o):
        o = s.F(o)
        return s * s.F(o.a, -o.b) * pow(o.a**2 - (s.F.beta or 0) * o.b**2, -1, s.F.p) if o != 0 else o
    def __rtruediv__(s, o): return s.F(o) / s
    def __eq__(s, o): o = s.F(o); return (s.a, s.b) == (o.a, o.b)
    def __str__(s): return f"{s.a} {s.b}" if s.F.m == 2 else str(s.a)
    def sign(s): return (s.a or s.b) % 2
    def square(s): return str(s) in s.F.squares if s.F.small else s ** ((s.F.q - 1) // 2) != -1
    def root(s, sign=0):
        """The root with this sign: by search, or as a root of a random factor of X^2 - s."""
        F = s.F
        if F.small or s == 0:
            r = next(r for r in (F.all() if F.small else [s]) if r * r == s)
        else:
            while True:
                a, (u, v), k = (F.random(), F(1)), (F(1), F(0)), (F.q - 1) // 2
                while k:  # (c + X)^k modulo X^2 - s
                    if k % 2: u, v = u * a[0] + s * v * a[1], u * a[1] + v * a[0]
                    a, k = (a[0] * a[0] + s * a[1] * a[1], 2 * a[0] * a[1]), k // 2
                if u == 0 and v != 0: r = 1 / v; break
        return r if r.sign() == sign else -r

last = []  # The searches come last, the large fields first, since a wrong one may not end.
def line(op, F, *args, out):
    text = " ".join(map(str, [f"{op}-{F.name}", *args, "=>", *out]))
    last.append((-F.q, text)) if op.startswith("find") else print(text)

def first_square(g, xs, sign):
    for c in xs:
        if g(c).square(): return c, g(c).root(sign)

def smooth(A, B): return 4 * A**3 + 27 * B**2 != 0

def svdw_ok(A, B, Z):
    g = lambda t: t**3 + A * t + B
    h = -(3 * Z**2 + 4 * A) / (4 * g(Z))
    return Z != 0 and g(Z) != 0 and h != 0 and h.square() and (g(Z).square() or g(-Z / 2).square())

def sswu_ok(A, B, Z, irreducible=True):
    g = lambda t: t**3 + A * t + B
    return (A != 0 and B != 0 and not Z.square() and Z != -1 and g(B / (Z * A)).square()
            and (not irreducible or all(g(t) != Z for t in A.F.all())))

def ell2_ok(J, K, Z): return J != 0 and K != 0 and not ((J**2 - 4) / K**2).square() and not Z.square()

def svdw(A, B, Z, u):
    g = lambda t: t**3 + A * t + B
    w, c = u**2 * g(Z), (-g(Z) * (3 * Z**2 + 4 * A)).root()
    d = u * c / (1 + w) if (1 - w) != 0 else A.F(0)
    x3 = Z - 4 * g(Z) / (3 * Z**2 + 4 * A) * ((1 + w) / (1 - w))**2
    return first_square(g, [-Z / 2 - d, -Z / 2 + d, x3], u.sign())

def sswu(A, B, Z, u):
    t = Z * u**2
    x1 = -B / A * (1 + 1 / (t**2 + t)) if t**2 + t != 0 else B / (Z * A)
    return first_square(lambda s: s**3 + A * s + B, [x1, t * x1], u.sign())

def ell2(J, K, Z, u):
    """On the curve itself: the first candidate s for which there is a t, with the sign on t / K."""
    g = lambda s: (s**3 + J * s**2 + s) / K**3
    s1 = -J / (1 + Z * u**2) if 1 + Z * u**2 != 0 else -J
    s = s1 if g(s1).square() else -s1 - J
    return s, g(s).root(int(g(s1).square())) * K

def to_edwards(s, t): return (s / t, (s - 1) / (s + 1)) if t != 0 and s != -1 else (s.F(0), s.F(1))

def find(ok, ctr):
    for _ in range(min(ctr.F.p, 500)):
        for Z in (ctr, -ctr):
            if ok(Z): return Z
        ctr = ctr + 1

def choose(F, ok): return next(c for c in forever(lambda: (F.random(), F.random(), F.random())) if ok(*c))

def criteria(F, A, B, Z):
    line("criteria", F, A, B, Z, out=map(bit, [smooth(A, B), svdw_ok(A, B, Z), sswu_ok(A, B, Z), ell2_ok(A, B, Z)]))

def mappings(F):
    n, r4, r8, r16 = F.nonsquare, F.q % 4 == 3, F.q % 8 == 5, F.q % 16 == 9
    for a in F.inputs():
        b = F.nonzero()
        line("field", F, a, b, out=[a + b, a - b, a * b, a / b, -a, a**5, a + 9])
        line("utility", F, a, b, out=[bit(a.square()), 1 / a, bit(a.sign()), a, b, -a if a.sign() else a, a if a.sign() else -a])
        print(f"m{F.m} {F.p}", *[F.beta] * (F.m - 1), a, "=>", bit(a.sign()), *[bit(a.square())] * (F.m - 1))
        for op, cond, args in ("sqrt", 1, [n]), ("sqrt-3", r4, []), ("sqrt-5", r8, [n]), ("sqrt-9", r16, [n]):
            if cond: line(op, F, *args, a * a, out=[(a * a).root()])
        square = (a / b).square()
        y = (a / b * (1 if square else n)).root()
        line("ratio", F, n, a, b, out=[bit(square and a != 0), y])
        for op, cond in ("ratio-3", r4), ("ratio-5", r8):
            if cond: line(op, F, n, a, b, out=[bit(square), y])
        for flag, z in itertools.product((0, 1), (y, -y, y + 1)):
            line("is-ratio", F, n, a, b, F(flag), z, out=[bit(flag == square and z * z == y * y)])
    A, B, Z = choose(F, lambda A, B, Z: smooth(A, B) and svdw_ok(A, B, Z))
    special = [] if F.small else [r.root() for r in (1 / (Z**3 + A * Z + B), -1 / (Z**3 + A * Z + B)) if r.square()]
    for u in F.inputs() + special:
        line("svdw", F, n, A, B, Z, u, out=svdw(A, B, Z, u) * 2)
    A, B, Z = choose(F, lambda A, B, Z: smooth(A, B) and sswu_ok(A, B, Z, F.small))
    for u in F.inputs() + [r.root() for r in [-1 / Z] if r.square()]:
        P = sswu(A, B, Z, u)
        for op, cond in ("sswu", 1), ("sswu-F", P[1] != 0), ("sswu-3", r4), ("sswu-5", r8):
            if cond: line(op, F, Z, A, B, u, out=P)
    J, K, Z = choose(F, ell2_ok)
    J1 = choose(F, lambda J, *_: ell2_ok(J, F(1), Z))[0]
    for u in F.inputs() + [r.root() for r in [-1 / Z] if r.square()]:
        line("ell2", F, Z, J, K, u, out=ell2(J, K, Z, u) * 2)
        line("ell2-edwards", F, Z, J, K, u, out=to_edwards(*ell2(J, K, Z, u)))
        if r4:
            line("ell2-3", F, J, K, u, out=ell2(J, K, F(-1), u))
            line("ell2-448", F, J1, u, out=ell2(J1, F(1), F(-1), u))
        if r8:
            line("ell2-5", F, n, J, K, u, out=ell2(J, K, F(2), u))
            line("ell2-25519", F, n, J1, u, out=ell2(J1, F(1), F(2), u))
    for s, t in [(F.random(), F.random()), (F(-1), F.random()), (F.random(), F(0)), (F(0), F.random()), (F.random(), F(1))]:
        a, b, c, d, e, f = (F.nonzero() for _ in range(6))
        back = [(1 + t) / (1 - t), (1 + t) / s / (1 - t)] if s != 0 and t != 1 else ["fail"]
        line("D", F, a, b, s, t, out=[2 * (a + b) / (a - b), 4 / (a - b), (a + 2) / b, (a - 2) / b, (1 - a**2 / 3) / b**2,
             a * (2 * a**2 - 9) / (3 * b)**3, *to_edwards(s, t) * 2, (s + a / 3) / b, t / b, b * s - a / 3, t * b, *back])
        line("G1", F, a, b, c, d, out=[a / b, c / d, a / c, b / c, a / c**2, b / c**3, a, b, F(1), a * d, c * b, b * d,
             a / b * (b * d)**2, c / d * (b * d)**3, b * d])
        for u in s, -c, -f:
            image = [(a + b * u) / (c + u), t * (d + e * u) / (f + u)] if c + u != 0 and f + u != 0 else ["fail"]
            line("isogeny", F, a, b, c, d, e, f, u, t, out=image)
    special = lambda: rng.choice([F(0), F(-1), F(2), F(-3)]) if rng.random() < 0.3 else F.random()
    for _ in range(30 if F.small else 2):
        A, B, Z = special(), special(), special()
        if F.small:
            criteria(F, A, B, Z)
            if A != 0 and B != 0 and (found := find(lambda Z: sswu_ok(A, B, Z), F.gen)):
                line("find-sswu", F, A, B, F.gen, out=[found])
        for start in F.gen, F(0):
            if found := find(lambda Z: svdw_ok(A, B, Z), start):
                line("find-svdw", F, A, B, start, out=[found])
    line("find-ell2", F, F.gen, out=[find(lambda Z: not Z.square(), F.gen)])
    if F.small: line("elements", F, out=F.all())

def composed(F):
    """The mapping of 6.6.1 to the Montgomery curve and to the twisted Edwards curve with the coefficients a and b."""
    W = lambda J, K: ((1 - J**2 / 3) / K**2, J * (2 * J**2 - 9) / (3 * K)**3)
    back = lambda J, K, P: (K * P[0] - J / 3, K * P[1])
    while True:
        a, b = F.nonzero(), F.nonzero()
        M = (a, b), (2 * (a + b) / (a - b), 4 / (a - b))
        if a != b and a**2 != 4 and all(found := [find(lambda Z: svdw_ok(*W(*c), Z), F.gen) for c in M]): break
    Y, Z = found
    for u in F.inputs():
        line("svdw-D", F, F.nonsquare, a, b, Y, Z, u,
             out=[*back(*M[0], svdw(*W(*M[0]), Y, u)), *to_edwards(*back(*M[1], svdw(*W(*M[1]), Z, u)))])

def xmd(H, msg, dst, n):
    h = lambda m: H(m).digest()
    if -(-n // H().digest_size) > 255 or n > 65535 or len(dst) > 255: return None
    dst += bytes([len(dst)])
    b0 = h(bytes(H().block_size) + msg + n.to_bytes(2, "big") + b"\0" + dst)
    out, b = b"", bytes(len(b0))
    for i in range(1, -(-n // len(b0)) + 1):
        b = h(bytes(s ^ t for s, t in zip(b0, b)) + bytes([i]) + dst)
        out += b
    return out[:n]

def xof(H, msg, dst, n):
    return None if n > 65535 or len(dst) > 255 else H(msg + n.to_bytes(2, "big") + dst + bytes([len(dst)])).digest(n)

show = lambda b: "fail" if b is None else x(b)
hashes = {"SHA-256": hashlib.sha256, "SHA-384": hashlib.sha384, "SHA-512": hashlib.sha512, "SHA3-256": hashlib.sha3_256}
xofs = {"SHAKE128": hashlib.shake_128, "SHAKE256": hashlib.shake_256}

def strings():
    msg, dst = rng.randbytes(rng.randrange(200)), rng.randbytes(rng.choice([0, 1, 254, 255, 256, rng.randrange(300)]))
    for name, H in hashes.items():
        n = rng.choice([0, 1, H().digest_size, H().digest_size + 1, rng.randrange(600)])
        print(f"xmd-{name} {x(msg)} {x(dst)} {n} => {show(xmd(H, msg, dst, n))}")
        short = x(H(b"H2C-OVERSIZE-DST-" + dst).digest())
        print(f"short-xmd-{name} {x(dst)} => {short if len(dst) > 255 else 'fail'}")
        print(f"tag-xmd-{name} {x(dst)} => {short if len(dst) > 255 else x(dst) if dst else 'fail'}")
        key = H(b"DERIVE-HMAC-KEY-" + dst + b"\0").digest()
        print(f"separated-{name} {x(dst)} => {x(key)}")
        print(f"separated-{name} {x(dst)} {x(msg)} =>", *(x(H(m).digest()) for m in (msg + dst, dst + msg + b"\0", dst + msg)),
              x(hmac.digest(key, msg, H)))
    for name, H in xofs.items():
        n, k = rng.choice([0, 1, rng.randrange(600)]), rng.randrange(300)
        print(f"xof-{name} {x(msg)} {x(dst)} {n} => {show(xof(H, msg, dst, n))}")
        short = x(H(b"H2C-OVERSIZE-DST-" + dst).digest(-(-k // 4))) if len(dst) > 255 else "fail"
        print(f"short-xof-{name} {k} {x(dst)} => {short}")
        print(f"tag-xof-{name} {k} {x(dst)} => {short if len(dst) > 255 else x(dst) if dst else 'fail'}")
        print(f"separated-{name} {x(dst)} {x(msg)} {n} =>", *(x(H(m).digest(n)) for m in (msg + dst, dst + msg + b"\0")))
    p, m, L, count = rng.choice([7, 251, 2**61 - 1]), rng.randrange(1, 5), rng.randrange(12), rng.randrange(4)
    u = xof(hashlib.shake_128, msg, dst, count * m * L)
    print(f"field {p} {m} {x(dst)} {L} {x(msg)} {count} =>",
          *["fail"] if u is None else [int.from_bytes(u[L * i:L * i + L], "big") % p for i in range(count * m)])
    v = [rng.choice([0, 0, rng.randrange(p)]) for _ in range(m)]
    print(f"vector {p}", *v, "=>", bit(next((c % 2 for c in v if c), 0)))
    p, k = rng.choice([2**m, 2**m + 1, rng.getrandbits(300) + 2]), rng.randrange(300)
    log = next(e for e in itertools.count() if 2**e >= p)
    print(f"L {p} {k} => {log} {-(-(log + k) // 8)}\nk {p} => {next(e for e in itertools.count() if 4**e >= p)}")
    a, n, other = rng.randrange(len(msg) + 1), rng.randrange(20), rng.randbytes(len(msg))
    for n in n, len(msg) - a, len(msg) - a + 1:
        print(f"substr {x(msg)} {a} {n} => {x(msg[a:a + n]) if a + n <= len(msg) else 'fail'}")
    print(f"strxor {x(msg)} {x(other)} => {x(bytes(s ^ t for s, t in zip(msg, other)))}")

def suites():
    """The parameters, the mappings without an isogeny on their exceptional inputs, and the functions of G.3."""
    bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
    z = -0xd201000000010000
    h2 = (z**8 - 4 * z**7 + 5 * z**6 - 4 * z**4 + 6 * z**3 - 4 * z**2 - 4 * z + 13) // 9 * 3 * (z**2 - 1)
    p256, p384, p521 = 2**256 - 2**224 + 2**192 + 2**96 - 1, 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**521 - 1
    p255, p448 = 2**255 - 19, 2**448 - 2**224 - 1
    for name, *parameters in [("P256_XMD:SHA-256_SSWU", p256, 1, 128, 48, 1), ("P384_XMD:SHA-384_SSWU", p384, 1, 192, 72, 1),
            ("P521_XMD:SHA-512_SSWU", p521, 1, 256, 98, 1), ("curve25519_XMD:SHA-512_ELL2", p255, 1, 128, 48, 8),
            ("edwards25519_XMD:SHA-512_ELL2", p255, 1, 128, 48, 8), ("curve448_XOF:SHAKE256_ELL2", p448, 1, 224, 84, 4),
            ("edwards448_XOF:SHAKE256_ELL2", p448, 1, 224, 84, 4), ("secp256k1_XMD:SHA-256_SSWU", 2**256 - 2**32 - 977, 1, 128, 48, 1),
            ("BLS12381G1_XMD:SHA-256_SSWU", bls, 1, 128, 64, 1 - z), ("BLS12381G2_XMD:SHA-256_SSWU", bls, 2, 128, 64, h2)]:
        for kind in "RO", "NU":
            print(f"{name}_{kind}_parameters =>", *parameters[:4], *parameters[3:])
            print(f"{name}_{kind}_ {x(bytes(256))} x => fail")
    print("curves =>", p256 - 3, 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b, p384 - 3,
          0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef, p521 - 3,
          0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00,
          0, 7, 0, 4, 0, 0, 4, 4, 486662, 1, p255 - 1, -121665 * pow(121666, -1, p255) % p255, 156326, 1, 1, p448 - 39081)
    print("ratios-0 => 0 1 1 1 0 1 1 1")
    F, G = Field(p255), Field(p448)
    c = F(-486664).root()
    rational25519 = lambda s, t: (c * s / t, (s - 1) / (s + 1)) if t != 0 and s != -1 else (0, 1)
    def rational448(s, t):
        a, b = s**4 - 2 * s**2 + 4 * t**2 + 1, s**5 - 2 * s**2 * t**2 - 2 * s**3 - 2 * t**2 + s
        return (4 * t * (s**2 - 1) / a, -(s**5 - 2 * s**3 - 4 * s * t**2 + s) / b) if a != 0 and b != 0 else (0, 1)
    for u in F(0), F(1), F(-1), F.random():
        P = ell2(F(486662), F(1), F(2), u)
        print("curve25519_XMD:SHA-512_ELL2_RO_map", u, "=>", *P)
        print("edwards25519_XMD:SHA-512_ELL2_RO_map", u, "=>", *rational25519(*P))
        for P in (u, F.random()), (F.random(), u):
            print("rational-25519", *P, "=>", *rational25519(*P))
    for u in G(0), G(1), G(-1), G.random():
        P = ell2(G(156326), G(1), G(-1), u)
        print("curve448_XOF:SHAKE256_ELL2_RO_map", u, "=>", *P)
        print("edwards448_XOF:SHAKE256_ELL2_RO_map", u, "=>", *rational448(*P))
        for P in (u, G.random()), (G.random(), u), (u, G(0)):
            print("rational-448", *P, "=>", *rational448(*P))
    # Pairs at which only the second denominator vanishes. The first vanishes only with it.
    for s in itertools.islice((s for s in forever(G.random) if (s * (s**2 - 1)**2 / (2 * s**2 + 2)).square()), 2):
        print("rational-448", s, (s * (s**2 - 1)**2 / (2 * s**2 + 2)).root(), "=> 0 1")
    # An input that the mapping to E' takes to the kernel of the 11-isogeny.
    print("BLS12381G1_XMD:SHA-256_SSWU_RO_map",
          0xa2605e5991fcf3e63728a7a1468d79bacaa5f23f3816aadcd38efdd330c6d4f5bbf450f92156e0e23e16e3252bcd042, "=> fail")
    F = Field(bls, bls - 1)
    def add(P, Q):
        if P is None or Q is None: return P or Q
        if P[0] == Q[0] and P[1] == -Q[1]: return None
        l = 3 * P[0]**2 / (2 * P[1]) if P[0] == Q[0] else (Q[1] - P[1]) / (Q[0] - P[0])
        return l**2 - P[0] - Q[0], l * (2 * P[0] + Q[0] - l**2) - P[1]
    mul = lambda k, P: None if k == 0 else add(mul(k // 2, add(P, P)), P if k % 2 else None)
    psi = lambda s, t: (s**bls / F(1, 1)**((bls - 1) // 3), t**bls / F(1, 1)**((bls - 1) // 2))
    s = next(s for s in forever(F.random) if (s**3 + F(4, 4)).square())
    P, (a, b, c, d) = (s, (s**3 + F(4, 4)).root()), (F.random() for _ in range(4))
    print("psi", *P, "=>", *psi(*P), *psi(*psi(*P)), "\npsi fail => fail fail\nclear-G2 fail => fail fail")
    print("psi-ratios", a, b, c, d, "=>", *psi(a / b, c / d), *psi(*psi(a / b, c / d)))
    print("clear-G2", *P, "=>", *mul(h2, P) * 2)

suites()
print("vector 7 2 0 1 => b0\ntags =>", *(x(t) for t in (b"XMD", b"XOF", b"SVDW", b"SSWU", b"ELL2")))
for n in 0, 1, 255, 256:
    tag = x(bytes(n)) if n else "fail"
    print(f"tag-xmd-table 4 1 270 1 {x(bytes(n))} => {tag if n < 256 else 'fail'}")
    print(f"tag-xof-SHAKE128 0 {x(bytes(n))} => {tag if n < 256 else 'x'}")
for F in Field(7), Field(11):
    for triple in itertools.product(F.all(), repeat=3):
        criteria(F, *triple)
for p, k in itertools.product((7, 11, 13), range(7)):
    print(f"is-sqrt {p} {k} =>", bit(all(pow(a, 4 * k, p) == a * a % p for a in range(p))))
for F in [Field(p) for p in (11, 13, 17, 19, 29, 41)] + [Field(5, 2), Field(7, 6), Field(11, 7)]:
    mappings(F)
for a in [b"", b"RO", b"RO:V02", b"NU", b"NUx", b"R", b"xRO", b"a" * 64, b"a" * 65] + [bytes([c]) for c in b"\x20\x21\x5e\x5f\x60\x7e\x7f"]:
    valid = len(a) <= 64 and all(0x21 <= c <= 0x7e and c != 0x5f for c in a)
    print(f"ID {x(a)} x62 x63 x64 =>", x(a + b"_b_c_d_"), x(a + b":b"), x(b"ristretto255_" + a + b"_R255MAP_RO_"),
          x(b"decaf448_" + a + b"_D448MAP_RO_"), bit(valid), bit(a[:2] == b"RO"), bit(a[:2] == b"NU"))
for name, H in hashes.items():
    for n in 255 * H().digest_size, 255 * H().digest_size + 1:
        print(f"xmd-{name} x x01 {n} => {show(xmd(H, b'', bytes([1]), n))}")
for n in 65535, 65536:
    print(f"xof-SHAKE128 x x01 {n} => {show(xof(hashlib.shake_128, b'', bytes([1]), n))}")
    print(f"xmd-table 300 300 1000 3 x x01 {n} => {show(bytes(n) if n < 65536 else None)}")
# The limit on the length of the input of a hash function, here 300 bytes.
for n in 0, 1:
    zero = "fail" if n else "x00"
    print(f"xmd-table 4 1 300 3 {x(bytes(290 + n))} x01 1 => {zero}\nshort-xmd-table 4 1 300 1 {x(bytes(282 + n))} => {zero}")
    print(f"tag-xmd-table 4 1 300 1 {x(bytes(282 + n))} => {zero}\nseparated-table 4 1 300 1 {x(bytes(282 + n))} => {zero}")
    print(f"separated-table 4 1 300 2 {x(bytes(282 + n))} x => x00 x00 x00 {zero}")
    print(f"separated-table 4 1 300 2 x01 {x(bytes(295 + n))} => x00 x00 x00 {zero}")
    print(f"separated-table 4 1 300 2 x01 {x(bytes(297 + n))} => x00 {zero} x00 fail")
    print(f"separated-table 4 1 300 2 x01 {x(bytes(298 + n))} => {zero} fail {zero} fail")
large = [(2**61 - 1,), (2**64 - 59,), (2**255 - 19,), (2**64 - 2**32 + 1,), (2**31 - 2**27 + 1, 31), (2**61 - 1, 2**61 - 2), (2**64 - 59, 2)]
for _ in range(int(sys.argv[2])):
    strings()
for parameters in rng.sample(large, min(len(large), int(sys.argv[2]))):
    mappings(Field(*parameters))
for F in Field(11), Field(13), Field(5, 2), Field(2**61 - 1):
    composed(F)
print(*(text for _, text in sorted(last)), sep="\n")
