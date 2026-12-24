#!/usr/bin/env python3
"""Rfc9496Second.py SEED COUNT: vectors on random inputs from affine formulas with division, in Python's
integers. Square roots are found by Cipolla's method and chosen as the lists in 4.2 and 5.2 say."""
import random, sys
rng = random.Random(int(sys.argv[1]))
x_ = lambda v, n: "x" + v.to_bytes(n, "little").hex()
show = lambda *v: " ".join(map(str, v))

class Group:
    def __init__(G, name, n, p, l, a, d):
        G.name, G.n, G.p, G.l, G.a, G.d = name, n, p, l, a, d % p
    def div(G, u, v):
        return u * pow(v, -1, G.p) % G.p
    def square(G, u):
        return pow(u, (G.p - 1) // 2, G.p) != G.p - 1
    def root(G, u):
        """The even square root."""
        p, t = G.p, 0
        while u % p and G.square(t * t - u):
            t += 1
        w, r, b = t * t - u, (1, 0), (t, 1)
        mul = lambda c, e: ((c[0] * e[0] + c[1] * e[1] * w) % p, (c[0] * e[1] + c[1] * e[0]) % p)
        for bit in bin((p + 1) // 2)[2:]:
            r = mul(mul(r, r), b) if bit == "1" else mul(r, r)
        assert (r[0] ** 2 - u) % p == 0
        return G.abs(r[0])
    def abs(G, u):
        return -u % G.p if u % G.p % 2 else u % G.p
    def sqrt(G, u, v):
        if u % G.p == 0 or v % G.p == 0:
            return int(u % G.p == 0), 0
        q = G.div(u, v)
        return (1, G.root(q)) if G.square(q) else (0, G.root(G.nonsquare * q))
    def add(G, P, Q):
        (x, y), (s, t) = P, Q
        return G.div(x * t + s * y, 1 + G.d * x * s * y * t), G.div(y * t - G.a * x * s, 1 - G.d * x * s * y * t)
    def mul(G, k, P):
        R = (0, 1)
        for bit in bin(k)[2:]:
            R = G.add(R, R)
            R = G.add(R, P) if bit == "1" else R
        return R
    def affine(G, *Ps):
        return show(*(c for x, y in Ps for c in (x, y, x * y % G.p)))
    def scaled(G, P):
        z = rng.randrange(1, G.p)
        return show(*(c * z % G.p for c in (*P, 1, P[0] * P[1])))

R = Group("ristretto255", 32, 2**255 - 19, 2**252 + 0x14def9dea2f79cd65812631a5cf5d3ed, -1,
          -121665 * pow(121666, -1, 2**255 - 19))
y = R.div(4, 5)
R.generator = R.root(R.div(y * y - 1, R.d * y * y + 1)), y
R.nonsquare = i = R.root(-1)
R.torsion = [(0, 1), (0, R.p - 1), (i, 0), (R.p - i, 0)]
def decode(s, G=R):
    y, v = G.div(1 - s * s, 1 + s * s), -G.d * (1 - s * s)**2 - (1 + s * s)**2
    if G.square(v) and y and not G.root(G.div(4 * s * s, v)) * y % G.p % 2:
        return G.root(G.div(4 * s * s, v)), y
def elligator(b, G=R):
    t = b % 2**255
    r = i * t * t
    v = (-1 - r * G.d) * (r + G.d)
    square, s = G.sqrt((r + 1) * (1 - G.d**2), v)
    s, c = (s, -1) if square else (-G.abs(s * t), r)
    return G.div(2 * s * v, (c * (r - 1) * (G.d - 1)**2 - v) * -G.root(-G.d - 1)), G.div(1 - s * s, 1 + s * s)
R.decode, R.map = decode, elligator

D = Group("decaf448", 56, 2**448 - 2**224 - 1,
          2**446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d, 1, -39081)
y = 298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660
D.generator = D.mul(2, (D.root(D.div(y * y - 1, D.d * y * y - 1)), y))
D.nonsquare, D.torsion = -1, [(0, 1), (0, D.p - 1)]
def decode(s, G=D):
    u = (1 + s * s)**2 - 4 * G.d * s * s
    if G.square(u):
        w = G.root(G.div(1, u * (1 + s * s)**2)) * (1 + s * s)
        sign = -1 if 2 * s * w * G.root(-G.d) % G.p % 2 else 1
        return G.div(sign * 2 * s, 1 + s * s), (1 - s * s) * w % G.p
def elligator(t, G=D):
    r = -t * t
    square, v = G.sqrt(1 - 2 * G.d, (r + 1) * (G.d * (r - 1) + 1) * (G.d * (r - 1) - r))
    v, sign = (v, 1) if square else (t * v, -1)
    s = v * (r + 1)
    return G.div(2 * G.abs(s), s * s + 1), G.div(s * s - 1, v * s * (r - 1) * (1 - 2 * G.d) + sign)
D.decode, D.map = decode, elligator

for G in (R, D):
    op, p, l, n = f"second.{G.name}.", G.p, G.l, G.n
    print(f"{op}points => {G.affine((0, 1), G.generator)}")
    print(f"{op}equals 1 1 1 1 1 1 1 1 => b1")
    for k in (n - 1, n + 1):
        print(f"{op}decode {x_(0, k)} => fail")
    for s in (l - 1, l):
        print(f"{op}decodeScalar {x_(s, n)} => {s if s < l else 'fail'}")
    for _ in range(int(sys.argv[2])):
        u, v = (rng.choice([0, 1, p - 1, rng.randrange(p), rng.randrange(p)]) for _ in range(2))
        print(f"{op}sqrt {u} {v} => b{show(*G.sqrt(u, v))}")
        s = 2 * rng.randrange(p // 2)
        P = G.decode(s)
        print(f"{op}decode {x_(s, n)} =>", show(*P, 1, P[0] * P[1] % p) if P else "fail")
        if P:
            for T in G.torsion:
                print(f"{op}encode {G.scaled(G.add(P, T))} => {x_(s, n)}")
        b = rng.choice([0, 1, p, rng.getrandbits(8 * n), rng.getrandbits(8 * n)])
        print(f"{op}map {x_(b, n)} => {G.affine(G.map(b))}")
        P, Q = G.map(rng.randrange(p)), G.map(rng.randrange(p))
        for other in [G.add(P, T) for T in G.torsion] + [Q, (-P[0] % p, P[1])]:
            print(f"{op}equals {G.scaled(P)} {G.scaled(other)} => b{int(other != Q and other != (-P[0] % p, P[1]))}")
        j, k, minus = rng.randrange(l), rng.randrange(l), (-Q[0] % p, Q[1])
        print(f"{op}arithmetic {G.scaled(P)} {G.scaled(Q)} {j} {k} =>", G.affine(G.add(P, Q), G.add(P, minus),
              (-P[0] % p, P[1]), G.mul(j, P), G.add(G.mul(j, P), G.mul(k, Q)), (0, 1)))
        b = rng.getrandbits(512)
        print(f"{op}decodeScalar {x_(j, n)} => {j}\n{op}encodeScalar {j} => {x_(j, n)}")
        print(f"{op}deriveScalar {x_(b, 64)} => {b % l}")
for _ in range(int(sys.argv[2])):
    u, v = rng.randrange(7), rng.randrange(7)
    print(f"second.ct 7 {u} {v} => b{u % 2}{int(u == v)} {u} {v} {7 - u if u % 2 else u}")
    s, a, b = rng.randbytes(rng.randrange(6)), rng.randrange(6), rng.randrange(6)
    print(f"second.slice x{s.hex()} {a} {b} =>", "x" + s[a:b].hex() if a <= b <= len(s) else "fail")
