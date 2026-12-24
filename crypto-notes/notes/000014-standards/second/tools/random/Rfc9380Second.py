#!/usr/bin/env python3
"""Rfc9380Second.py SEED COUNT: vectors on random inputs (Python's Mersenne Twister) from hashlib and Python's
integers. In small fields, squares, roots and inverses are found by search, and every exceptional input occurs."""
import hashlib, hmac, random, sys
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
bits = lambda *b: "b" + "".join("01"[bool(c)] for c in b)

class Field:
    """GF(p) if n = 0, and otherwise GF(p)[I] with I^2 = n."""
    def __init__(F, p, n=0):
        F.p, F.n, F.q = p, n, p * p if n else p
        F.all = [F(a, b) for b in range(p if n else 1) for a in range(p)]
        F.roots = {}
        for r in F.all:
            F.roots.setdefault(r * r, []).append(r)
        F.inverse = {a: b for a in F.all for b in F.all if a * b == F(1)}
    def __call__(F, a, b=0): return a if isinstance(a, Element) else Element(F, a % F.p, b % F.p if F.n else 0)
    def random(F, test=lambda _: True): return rng.choice([e for e in F.all if test(e)])
    def emit(F, op, args, *out): print(f"second.{op} {F.p} {F.n}", *args, "=>", *out)

class Element:
    def __init__(s, F, a, b): s.F, s.a, s.b = F, a, b
    def __add__(s, o): o = s.F(o); return s.F(s.a + o.a, s.b + o.b)
    def __neg__(s): return s.F(-s.a, -s.b)
    def __sub__(s, o): return s + -s.F(o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o): o = s.F(o); return s.F(s.a * o.a + s.F.n * s.b * o.b, s.a * o.b + s.b * o.a)
    __radd__, __rmul__ = __add__, __mul__
    def __truediv__(s, o): return s * s.F.inverse.get(s.F(o), 0)
    def __rtruediv__(s, o): return s.F(o) / s
    def __pow__(s, k): return s.F(1) if k == 0 else s * s ** (k - 1)
    def __eq__(s, o): o = s.F(o); return (s.a, s.b) == (o.a, o.b)
    def __hash__(s): return hash((s.a, s.b))
    def __str__(s): return f"{s.a} {s.b}" if s.F.n else str(s.a)
    def square(s): return s in s.F.roots
    def negative(s): return (s.a or s.b) % 2 == 1
    def root(s, negative=False):
        """The root with this sign, or 0."""
        return next(r for r in s.F.roots[s] if r == 0 or r.negative() == negative)

def svdw(A, B, Z, u):
    g = lambda x: x ** 3 + A * x + B
    c, t = (-g(Z) * (3 * Z * Z + 4 * A)).root(), u * u * g(Z)
    i = 1 / (1 - t * t)
    X = next(X for X in (-Z / 2 - u * (1 - t) * i * c, -Z / 2 + u * (1 - t) * i * c,
                         Z - 4 * g(Z) / (3 * Z * Z + 4 * A) * (1 + t) ** 4 * i * i) if g(X).square())
    return c, X, g(X).root(u.negative())

def sswu(A, B, Z, u):
    g, d = lambda x: x ** 3 + A * x + B, Z * Z * u ** 4 + Z * u * u
    x1 = B / (Z * A) if d == 0 else -B / A * (1 + 1 / d)
    X = next(X for X in (x1, Z * u * u * x1) if g(X).square())
    return g(x1) != 0, X, g(X).root(u.negative())

def ell2(J, K, Z, u):
    g = lambda x: x ** 3 + J / K * x * x + x / K ** 2
    x1 = -J / K / (1 + Z * u * u)
    x1 = -J / K if x1 == 0 else x1
    X, y = (x1, g(x1).root(True)) if g(x1).square() else (-x1 - J / K, g(-x1 - J / K).root())
    return X * K, y * K

def first(start, test):
    for n in range(2 * start.F.p):
        Z = (start + n // 2) * (-1) ** n
        if test(Z):
            return n, Z

def small(F):
    a, b, c, d = (F.random() for _ in range(4))
    Z, s, v, i = F.random(lambda e: not e.square()), a * a, F.random(lambda e: e != 0), F.roots.get(F(-1), [0])[0]
    twos = ((F.q - 1) & -(F.q - 1)).bit_length() - 1
    for e in (a, F(0), F(0, b.a)):
        F.emit("basic", [e, b], e + b, e - b, e * b, e / b, -e, 1 / e, e ** 5, bits(e.square(), e.negative()), F.q, twos,
               (F.q - 1) >> twos)
        if F.n:
            print("second.quadratic", F.p, F.n, e, "=>", bits(e.square(), e.negative(), e.a % 2))
    F.emit("sqrt", [Z, s], s.root())
    ratio = lambda Z, u: (bits((u / v).square()), (u / v if (u / v).square() else Z * u / v).root())
    for u in (a, b, F(0)):
        # F.2.1.1 reports that 0 is not a square.
        F.emit("ratio", [Z, u, v], *(ratio(Z, u) if u != 0 else ("b0", u)))
        if F.q % 4 == 3:
            F.emit("ratio3", [rng.choice(F.roots[-Z]), u, v], *ratio(Z, u))
        if F.q % 8 == 5:
            F.emit("ratio5", [Z, i, rng.choice(F.roots[Z / i]), u, v], *ratio(Z, u))
    if F.q % 4 == 3:
        F.emit("sqrt3", [s], s.root())
    if F.q % 8 == 5:
        F.emit("sqrt5", [i, s], s.root())
    if F.q % 16 == 9:
        F.emit("sqrt9", [i, rng.choice(F.roots[i]), rng.choice(F.roots[-i]), s], s.root())

    A, B, gen = a, b, F(0, 1) if F.n else F(1)
    g = lambda x: x ** 3 + A * x + B
    h = lambda Z: -(3 * Z * Z + 4 * A) / (4 * g(Z))
    searches = [("findSvdw", [A, B], lambda Z: g(Z) != 0 and h(Z) != 0 and h(Z).square()
                 and (g(Z).square() or g(-Z / 2).square())),
                ("findSswu", [A, B], lambda Z: A * B != 0 and not Z.square() and Z != -1
                 and all(g(e) != Z for e in F.all) and g(B / (Z * A)).square()),
                ("findEll2", [], lambda Z: not Z.square())]
    if 4 * A ** 3 + 27 * B * B != 0:
        for op, args, test in searches:
            if found := first(gen, test):
                F.emit(op, [found[0], gen, *args], "b1", found[1])
                F.emit(op, [found[0] + 1, gen, *args], "b0", (gen + (found[0] + 1) // 2) * (-1) ** (found[0] + 1))
            if choices := [e for e in F.all if test(e)]:
                Y = rng.choice(choices)
                for u in F.all:
                    if op == "findSvdw" and (u == c or (u * u * g(Y)) ** 2 == 1 or u == 0):
                        k, *P = svdw(A, B, Y, u)
                        F.emit("svdw", [Z, A, B, Y, k, u], *P, *P)
                    if op == "findSswu" and (u == c or u * u * Y == -1 or u == 0 or not sswu(A, B, Y, u)[0]):
                        same, *P = sswu(A, B, Y, u)
                        F.emit("sswu", [Y, A, B, u], *P)
                        if same:
                            F.emit("sswuStraight", [Y, A, B, u], *P)
    K = v
    for K in (v, F(1)):
        J = F.random(lambda J: J != 0 and not (J * J - 4).square())
        for u in F.all:
            if u == c or u == 0 or Z * u * u == -1:
                F.emit("ell2", [Z, J, K, u], *ell2(J, K, Z, u), *ell2(J, K, Z, u))
            for name, applies, Y, args in (("ell3", F.q % 4 == 3, F(-1), []), ("ell5", F.q % 8 == 5, F(2), [i])):
                if applies and (u == c or u == 0 or u * u == 1):
                    (S, T), xd = ell2(J, K, Y, u), K * (1 if Y * u * u == -1 else 1 + Y * u * u)
                    F.emit(name, [*args, J, K, u], S * xd, xd, T, F(1))
                    if K == 1:
                        F.emit(name + "one", [*args, J, u], S * xd, xd, T, F(1))
    for S, T in ((c, d), (F(-1), d), (c, F(0)), (F(0), d), (c, F(1))):
        edw = (F(0), F(1)) if T == 0 or S == -1 else (S / T, (S - 1) / (S + 1))
        xd = S ** 4 - 2 * S ** 2 + 4 * T ** 2 + 1
        yd = S ** 5 - 2 * S ** 2 * T ** 2 - 2 * S ** 3 - 2 * T ** 2 + S
        four = (F(0), F(1)) if xd == 0 or yd == 0 else (4 * T * (S * S - 1) / xd,
                                                        -(S ** 5 - 2 * S ** 3 - 4 * S * T * T + S) / yd)
        F.emit("rational", [a, v, S, T], 2 * (a + v) / (a - v), 4 / (a - v), (a + 2) / v, (a - 2) / v, *edw, *edw,
               (3 - a * a) / (3 * v * v), (2 * a ** 3 - 9 * a) / (27 * v ** 3), (3 * S + a) / (3 * v), T / v,
               (3 * v * S - a) / 3, T * v, *four,
               *(["fail"] if S == 0 or T == 1 else [(1 + T) / (1 - T), (1 + T) / (S * (1 - T))]))
    w = F.random(lambda e: e != 0)
    F.emit("projective", [a, v, b, w], a * w, b * v, v * w, a * v * w * w, b * w * w * v ** 3, v * w, a, b * 0 + v, F(1),
           *(a / v, b / w) * 3)

HASHES = {"XMD:SHA-256": hashlib.sha256, "XMD:SHA-384": hashlib.sha384, "XMD:SHA-512": hashlib.sha512,
          "XMD:short": hashlib.sha256, "XOF:SHAKE128": hashlib.shake_128, "XOF:SHAKE256": hashlib.shake_256}

def expand(name, msg, dst, n, k=None):
    """The output, or the number of the abort. With k, a long tag is hashed first."""
    H, limit = HASHES[name], 400 if name == "XMD:short" else 2**61
    if k and len(dst) > 255:
        if 17 + len(dst) >= limit:
            return -3
        dst = H(b"H2C-OVERSIZE-DST-" + dst).digest(*([-(-2 * k // 8)] if name[1] == "O" else []))
    if n > 65535 or name[1] == "M" and -(-n // H().digest_size) > 255:
        return -1
    if len(dst) > 255:
        return -2
    dst += bytes([len(dst)])
    if name[1] == "O":
        return H(msg + n.to_bytes(2, "big") + dst).digest(n)
    first = bytes(H().block_size) + msg + n.to_bytes(2, "big") + b"\0" + dst
    if len(first) >= limit:
        return -3
    b0 = H(first).digest()
    out = [H(b0 + b"\1" + dst).digest()]
    while len(out) * len(b0) < n:
        out.append(H(bytes(a ^ b for a, b in zip(b0, out[-1])) + bytes([len(out) + 1]) + dst).digest())
    return b"".join(out)[:n]

def strings(name):
    show = lambda r: x(r) if isinstance(r, bytes) else r
    size = HASHES[name]().digest_size
    msg, dst = rng.randbytes(rng.randrange(200)), rng.randbytes(rng.choice([0, 1, 254, 255, 256, 257, 382, 383, rng.randrange(400)]))
    n = rng.choice([0, 1, 255, 256, size, size + 1, 255 * size, 255 * size + 1, 65535, 65536, rng.randrange(600)])
    k = rng.choice([128, 129, 224, 1020, 1021])
    if name == "XMD:short" and len(dst) < 256:
        msg = rng.randbytes(rng.choice([331, 332]) - len(dst))
    print(f"second.{name}.expand {k} {x(msg)} {x(dst)} {n} =>", show(expand(name, msg, dst, n, k)))
    print(f"second.{name}.printed {x(msg)} {x(dst)} {n} =>", show(expand(name, msg, dst, n)))
    p, L, count = rng.randrange(3, 2**rng.randrange(3, 300)), rng.randrange(60), rng.choice([0, 1, 2, 3, 200])
    def field(m):
        r = expand(name, msg, dst, count * m * L)
        return [int.from_bytes(r[L * j:L * j + L], "big") % p for j in range(count * m)] if isinstance(r, bytes) else [r]
    print(f"second.{name}.field {p} {L} {x(msg)} {x(dst)} {count} =>", *field(1), *field(2))
    if name[1] == "M":
        pre, H = b"DERIVE-HMAC-KEY-" + dst + b"\0", HASHES[name]
        long = name == "XMD:short" and (len(pre) >= 400 or 64 + len(msg) >= 400)
        print(f"second.{name}.Hro {x(dst)} {x(msg)} =>", -3 if long else x(hmac.digest(H(pre).digest(), msg, H)))
    print(f"second.separated {x(dst)} {x(msg)} => {x(msg + dst)} {x(dst + msg + bytes(1))} {x(dst + msg)}")
    a = rng.randrange(len(msg) + 1); b = rng.randrange(len(msg) - a + 1)
    print(f"second.substr {x(msg)} {a} {b} => {x(msg[a:a + b])}")
    r = max(2, 2**rng.randrange(1, 300) + rng.randrange(-1, 2))
    log = next(e for e in range(400) if 2**e >= r)
    print(f"second.lengths {r} {k} => {log} {-(-(log + k) // 8)} {next(e for e in range(400) if 4**e >= r)}")

fields = [Field(*f) for f in [(5,), (7,), (11,), (13,), (17,), (29,), (41,), (73,), (97,), (193,), (257,), (103,), (101,),
                              (5, 2), (7, 6), (7, 3), (11, 10), (13, 2), (17, 3), (19, 18)]]
for _ in range(int(sys.argv[2])):
    small(rng.choice(fields))
    strings(rng.choice(list(HASHES)))
