#!/usr/bin/env python3
"""Rfc7664.py SEED COUNT: vectors on random inputs. The document has no vectors and names no functions. The steps are
written here, with the functions and encodings of lean/Run/Rfc7664.lean, and hashlib gives SHAKE."""
import hashlib, math, random, sys
import Domain

rng = random.Random(int(sys.argv[1]))
b = lambda *ss: " ".join("b" + s for s in ss)
x = lambda s: "x" + s.encode().hex()
string = lambda n: "".join(rng.choice("01") for _ in range(rng.randrange(n)))
ascii = lambda s: "".join(f"{c:08b}" for c in s.encode())
is_prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
lgr = lambda a, p: 0 if a % p == 0 else 1 if pow(a, p // 2, p) == 1 else -1
least = lambda A, B: "0" if A == B else min(A, B)
most = lambda A, B: "0" if A == B else max(A, B)

def shake(F, s, n):
    out = F(int("1" + s, 2).to_bytes(len(s) // 8 + 1, "big")).digest(-(-n // 8))
    return "".join(f"{c:08b}" for c in out)[:n]

H = lambda n, s: shake(hashlib.shake_128, s, n)
KDF = lambda n, k, label: shake(hashlib.shake_256, ascii(label) + k + f"{n:016b}", n)
base = lambda n, A, B, pw, c: H(n, most(A, B) + least(A, B) + pw + f"{c % 256:08b}")
seed = lambda p, s, label: int(KDF(p.bit_length() + 64, s, label), 2) % (p - 1) + 1

class ECC:
    def __init__(self, p, a, b, G, q):
        self.p, self.q, self.E, self.G, self.one = p, q, ((p,), a, b), G, None
        self.params = f"{p} {a} {b} {G[0]} {G[1]} {q}"
        self.head = "0 " + self.params
    show = staticmethod(Domain.show)
    op = lambda s, X, Y: Domain.add(s.E, X, Y)
    mul = lambda s, k, X: Domain.mul(s.E, k, X)
    inv = lambda s, X: Domain.neg(s.E, X)
    F = lambda s, X: X[0] if X else "fail"
    valid = lambda s, X: X and all(0 < v < s.p for v in X) and Domain.on(s.E, X)
    numbers = lambda s, X: X or ()
    junk = lambda s: (rng.randrange(s.p + 2), rng.randrange(s.p + 2))
    def edges(s):
        y = next((y for y in range(s.p) if Domain.on(s.E, (0, y))), 1) if s.p < 999 else 1
        return [None, (0, y), (s.G[0] + s.p, s.G[1]), (s.G[0], s.G[1] + s.p), (s.G[0], 0)]
    def hunt(s, n, A, B, pw, label, k):
        for c in range(1, 257):
            save = base(n, A, B, pw, c)
            u = seed(s.p, save, label)
            v = (u**3 + s.E[1] * u + s.E[2]) % s.p
            if lgr(v, s.p) == 1:
                y = pow(v, (s.p + 1) // 4, s.p)
                print("ECC-PE", n, b(A, B, pw), x(label), k, rng.randrange(2), s.params, "=>", u,
                      y if y % 2 == int("0" + save, 2) % 2 else s.p - y)
                return

class FFC:
    def __init__(self, p, G, q):
        self.p, self.q, self.G, self.one, self.params = p, q, G, 1, f"{p} {G} {q}"
        self.head = "1 " + self.params
    show = staticmethod(lambda *Xs: " ".join(map(str, Xs)))
    op = lambda s, X, Y: X * Y % s.p
    mul = lambda s, k, X: pow(X, k, s.p)
    inv = lambda s, X: pow(X, -1, s.p)
    F = lambda s, X: X
    valid = lambda s, X: 1 < X < s.p - 1 and pow(X, s.q, s.p) == 1
    numbers = lambda s, X: (X,)
    junk = lambda s: rng.randrange(s.p + 2)
    edges = lambda s: [0, 1, 2, s.p - 2, s.p - 1, s.p, s.G + s.p]
    def hunt(s, n, A, B, pw, label, k):
        for c in range(1, 257):
            t = pow(seed(s.p, base(n, A, B, pw, c), label), (s.p - 1) // s.q, s.p)
            if t > 1:
                return print("FFC-PE", n, b(A, B, pw), x(label), k, s.params, "=>", t)

def small_curve():
    while True:
        E = Domain.curve(rng, (rng.choice([19, 31, 127, 131]),))
        Ps = Domain.points(E)
        if is_prime(len(Ps)) and len(Ps) > 10:
            return ECC(E[0][0], E[1], E[2], rng.choice(Ps[1:]), len(Ps))

def small_field():
    p, q = rng.choice([(23, 11), (31, 5), (61, 5), (71, 7), (131, 13), (263, 131), (29, 7)])
    return FFC(p, rng.choice([g for g in range(2, p) if pow(g, q, p) == 1]), q)

def exchange(G):
    p, q, n = G.p, G.q, rng.choice([1, 8, 13, 256])
    number = lambda v: f"{v:0{p.bit_length() + 16}b}"
    element = lambda X: "".join(map(number, G.numbers(X)))
    A, B, pw, label = string(9), string(9), string(30), rng.choice(["Dragonfly Hunting And Pecking", "other"])
    c = rng.choice([1, 2, 255, 256, 300])
    print("seed", n, b(A, B, pw), x(label), c, p, "=>", b(base(n, A, B, pw, c)), seed(p, base(n, A, B, pw, c), label))
    if n > 8:
        G.hunt(n, A, B, pw, label, rng.choice([0, 1, 2, 40]))
    X, Y, k = G.mul(rng.randrange(q), G.G), G.mul(rng.randrange(q), G.G), rng.randrange(30)
    print("group", G.head, G.show(X, Y), k, "=>", p, q, G.F(X), G.show(G.mul(k, X), G.op(X, Y), G.inv(X), G.mul(k + 1, X)))
    for Z in [X, G.junk(), *G.edges()]:
        print("validate", G.head, G.show(Z), "=>", G.show(Z) if G.valid(Z) else "b")
    PE = G.mul(rng.randrange(1, q), G.G)
    def commit():
        r = rng.randrange(2, q - 1)
        pairs = [(r, q - r), (r + 1, q - r)][:rng.randrange(3)]
        while len(pairs) < 9 and (not pairs or sum(pairs[-1]) % q < 2):
            pairs.append(rng.choice([(r, (q - r + 2) % q if r > 2 else 2), (rng.randrange(2, q), rng.randrange(2, q))]))
        r, m = pairs[-1]
        c = (r + m) % q, G.inv(G.mul(m, PE))
        print("commit", G.head, G.show(PE), len(pairs) + 1, *sum(pairs, ()), 2, 3, "=>", r, c[0], G.show(c[1]))
        return r, c
    text = lambda c: f"{c[0]} {G.show(c[1])}"
    (r, own), (_, peer) = commit(), commit()
    s = rng.randrange(2, q)
    for c in [peer, own, (own[0], peer[1]), (peer[0], own[1]), (s, G.inv(G.mul(s, PE))), (s, G.junk()),
              *((v, peer[1]) for v in (0, 1, 2, q - 1, q, q + 2))]:
        ok = c != own and 1 < c[0] < q and G.valid(c[1])
        print("sharedSecret", G.head, G.show(PE), r, text(own), text(c), "=>",
              G.F(G.mul(r, G.op(c[1], G.mul(c[0], PE)))) if ok else "fail")
    ss, l = rng.randrange(p), p.bit_length()
    keys = KDF(2 * l, "0" + number(ss), "Dragonfly Key Derivation")
    kck, mk = keys[:l], keys[l:]
    confirm = lambda u, v, id: H(n, kck + "1" + number(u[0]) + "1" + number(v[0]) + element(u[1]) + element(v[1]) + id)
    print("subkeys", G.head, n, ss, "=>", b(kck, mk))
    print("confirm", G.head, n, b(kck), text(own), text(peer), b(A), "=>", b(confirm(own, peer, A)))
    for t in confirm(peer, own, B), confirm(own, peer, B), confirm(peer, own, B + "0"), confirm(peer, own, B)[:-1]:
        print("accept", G.head, n, ss, text(own), text(peer), b(B, t), "=>", b(mk) if t == confirm(peer, own, B) else "fail")

def notation():
    n, s, p = rng.choice([0, 1, 2, 3, 255, 256, rng.randrange(999)]), string(12), rng.choice([3, 5, 7, 13, 101, 103])
    print("len", n, "=>", n.bit_length(), n % 2)
    print("lsb", b(s), "=>", int("0" + s, 2) % 2)
    for A, B in (s, s), (s, string(5)), (s, s + string(3)):
        print("min-max", b(A, B), "=>", b(least(A, B), most(A, B)))
    symbol = lambda a: 0 if a % p == 0 else 1 if any((a - y * y) % p == 0 for y in range(p)) else -1
    for a in 0, p, rng.randrange(999):
        print("lgr", a, p, "=>", symbol(a))
    draws = [0, p][:rng.randrange(3)] + [rng.randrange(999) for _ in range(60)]
    qr, qnr = (next(d % p for d in draws if symbol(d) == v) for v in (1, -1))
    print("qr", p, *draws, "=>", qr, qnr)
    for val in 0, rng.randrange(p), rng.randrange(999):
        print("is_quadratic_residue", val, p, qr, qnr, rng.randrange(999), "=>", int(symbol(val) == 1))
        # With other multipliers, the result shows the coin and the blinded value.
        u, v, r = rng.randrange(p), rng.randrange(p), rng.randrange(999)
        odd = (r % (p - 1) + 1) % 2
        print("is_quadratic_residue", val, p, u, v, r, "=>", int(symbol(val * (u if odd else v)) == (1 if odd else -1)))
    # With a composite modulus, the result shows r as well.
    m = rng.choice([15, 21, 33, 35])
    euler = lambda a: {0: 0, 1: 1}.get(pow(a, (m - 1) // 2, m), -1)
    for r in range(1, m):
        val, u, v = rng.randrange(m), rng.randrange(m), rng.randrange(m)
        print("is_quadratic_residue", val, m, u, v, r - 1, "=>",
              int(euler(val * r * r * (u if r % 2 else v)) == (1 if r % 2 else -1)))
    for v in 0, 1, 2, p - 1, p:
        print("range", p, v, "=>", v if 1 < v < p else "fail")

for a in range(14):
    print("lgr", a, 13, "=>", 0 if a % 13 == 0 else 1 if a in (1, 3, 4, 9, 10, 12) else -1)
print("labels =>", b(ascii("Dragonfly Hunting and Pecking"), ascii("Dragonfly Hunting And Pecking")))
print("cofactor 11 1 6 2 7 13 1 => 13\ncofactor 11 1 6 2 7 13 2 => fail\ncofactor 11 1 6 2 7 13 0 => fail")
for _ in range(int(sys.argv[2])):
    notation()
# An even order, for which p - 1 passes the second condition, p - 2, and a curve with a point of order 2.
print("validate 1 13 4 6 12 => b\nvalidate 1 13 4 6 10 => 10\nvalidate 1 11 3 5 9 => 9\nvalidate 0 7 1 4 4 3 10 2 0 => b")
G = small_curve()
for P in Domain.points(G.E):
    print("validate", G.head, G.show(P), "=>", G.show(P) if G.valid(P) else "b")
p256 = 2**256 - 2**224 + 2**192 + 2**96 - 1
exchange(ECC(p256, p256 - 3, 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
             (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
              0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5),
             0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551))
for _ in range(int(sys.argv[2])):
    exchange(small_curve())
    exchange(small_field())
    ECC(7, 1, 4, (4, 3), 10).hunt(16, "0", "1", string(30), "a", 40)
    FFC(13, 12, 2).hunt(16, "0", "1", string(30), "a", 0)
    for _ in range(3):
        FFC(13, 3, 3).hunt(16, "0", "1", string(30), "a", 0)
