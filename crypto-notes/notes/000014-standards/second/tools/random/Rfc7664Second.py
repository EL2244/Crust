#!/usr/bin/env python3
"""Rfc7664Second.py SEED COUNT: vectors on random inputs in small groups, P-256 and a group of residues. The loops of
the text are run as loops, with the functions that lean/Run/Rfc7664Second.lean names."""
import hashlib, random, sys
from Crypto.Math.Numbers import Integer
from Crypto.Math.Primality import generate_probable_prime, test_probable_prime
from Crypto.PublicKey import ECC
rng = random.Random(int(sys.argv[1]))
bits = lambda n: "".join(rng.choice("01") for _ in range(n))
string = lambda s: "".join(f"{c:08b}" for c in s)
lgr = lambda a, p: int(Integer.jacobi_symbol(a, p))
order = lambda a, b: ("0", "0") if a == b else (min(a, b), max(a, b))

def shake(X, n):
    X += "1" + "0" * (7 - len(X) % 8)
    return string(hashlib.shake_256(int(X, 2).to_bytes(len(X) // 8)).digest(n))[:n]

class Curve:
    def __init__(self, p, a, b, q):
        self.p, self.a, self.b, self.q, self.name, self.I = p, a, b, q, f"0 {p} {a} {b} {q}", ()
    def add(self, P, Q):
        p = self.p
        if not P or not Q:
            return P or Q
        if P[0] == Q[0] and (P[1] + Q[1]) % p == 0:
            return ()
        s = (3 * P[0] ** 2 + self.a) * pow(2 * P[1], -1, p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p)
        u = (s * s - P[0] - Q[0]) % p
        return u, (s * (P[0] - u) - P[1]) % p
    def neg(self, P):
        return P and (P[0], -P[1] % self.p)
    def valid(self, P):
        return len(P) == 2 and all(0 < c < self.p for c in P) and (P[1] ** 2 - P[0] ** 3 - self.a * P[0] - self.b) % self.p == 0
    def peck(self, seed, bit):
        v = (seed ** 3 + self.a * seed + self.b) % self.p
        if lgr(v, self.p) == 1:
            y = int(Integer(v).sqrt(self.p))
            return seed, y if y % 2 == bit else self.p - y

class Residues:
    def __init__(self, p, q):
        self.p, self.q, self.name, self.I = p, q, f"1 {p} {q}", (1,)
    def add(self, X, Y):
        return X[0] * Y[0] % self.p,
    def neg(self, X):
        return pow(X[0], -1, self.p),
    def valid(self, X):
        return len(X) == 1 and 1 < X[0] < self.p - 1 and pow(X[0], self.q, self.p) == 1
    def peck(self, seed, _):
        t = pow(seed, (self.p - 1) // self.q, self.p)
        return (t,) if t > 1 else None

def mul(G, k, P):
    return G.I if k == 0 else G.add(mul(G, k // 2, G.add(P, P)), P if k % 2 else G.I)

def small_curve():
    while True:
        p = rng.choice([13, 17, 19, 41, 97, 193, 257, 509])
        a, b = rng.randrange(p), rng.randrange(p)
        q = p + 1 + sum(lgr((u ** 3 + a * u + b) % p, p) for u in range(p))
        if (4 * a ** 3 + 27 * b ** 2) % p and q > 4 and test_probable_prime(q):
            return Curve(p, a, b, q)

def residues(size):
    q = int(generate_probable_prime(exact_bits=size, randfunc=rng.randbytes)) if size >= 160 else rng.choice([5, 7, 11, 13, 83])
    return Residues(next(p for k in range(rng.randint(1, 50), 9999) if test_probable_prime(p := 2 * k * q + 1)), q)

def seed(G, a, b, password, counter):
    base = shake("".join(order(a, b)[::-1]) + password + f"{counter:08b}", 12)
    return base, int(shake(base + string(b"Dragonfly Hunting And Pecking"), G.p.bit_length() + 64), 2) % (G.p - 1) + 1

def PE(G, a, b, password, k):
    found, counter = None, 1
    while found is None or counter <= k:
        base, s = seed(G, a, b, password, counter)
        found = found or G.peck(s, int(base[-1]))
        counter += 1
    return found

c = ECC._curves["p256"]
P256 = Curve(int(c.p), int(c.p) - 3, int(c.b), int(c.order))
show = lambda X: " ".join(map(str, X))
for i in range(int(sys.argv[2])):
    for G in small_curve(), small_curve(), residues(8), residues(8), [P256, residues(256)][i % 2]:
        a, b, password = bits(rng.randint(0, 9)), bits(rng.randint(0, 9)), bits(rng.randint(0, 40))
        element = PE(G, a, b, password, rng.randint(0, 40))
        counter = rng.randrange(256)
        base, s = seed(G, a, b, password, counter)
        print(f"seed {G.name} b{a} b{b} b{password} {counter} => b{base} {s}")
        print(f"PE {G.name} b{a} b{b} b{password} => {show(element)}")
        for X in [element, G.neg(element), (), (0,), (1,), (G.p - 1,), (G.p + 1,), (element[0] + G.p, *element[1:]),
                  (*element[:-1], element[-1] + G.p), (*element[:-1], element[-1] + 1), (*element, 0)] + \
                 [(0, y) for y in range(min(G.p, 20))]:
            print(f"valid {G.name} {show(X)} =>", show(X) if G.valid(X) else "fail")

        def draw():
            while sum(d := (rng.randint(2, G.q - 1), rng.randint(2, G.q - 1))) % G.q < 2:
                pass
            return d[0], d[1], (sum(d) % G.q, G.neg(mul(G, d[1], element)))
        number = lambda n: f"{n % 2 ** G.p.bit_length():0{G.p.bit_length()}b}"
        commit = lambda c: show((c[0], len(c[1]), *c[1]))
        confirm = lambda kck, c, d, who: "b" + shake(kck + number(c[0]) + number(d[0]) + "".join(map(number, c[1] + d[1])) + who, 12)
        private, mask, sent = draw()
        peer = f"peer {G.name} b{a} b{b} b{password} {private} {mask}"
        print(f"{peer} => {commit(sent)} 0\n{peer} b1 => {commit(sent)} fail 1")
        t = rng.randint(2, G.q - 1)
        for got in [draw()[2], sent, (sent[0], draw()[2][1]), (draw()[2][0], sent[1]), (1, element), (2, element), (G.q - 1, element),
                    (G.q, element), (2, ()), (2, (G.p - 1,)), (2, (0, 1)), (t, G.neg(mul(G, t, element)))]:
            head = f"{peer} {commit(got)}"
            why = 2 if got == sent else 3 if not 1 < got[0] < G.q else 4 if not G.valid(got[1]) else 0
            K = why or mul(G, private, G.add(got[1], mul(G, got[0], element)))
            if why or not K:
                print(f"{head} => {commit(sent)} fail {why or 5}")
                continue
            keys = shake(number(K[0]) + string(b"Dragonfly Key Derivation"), 2 * G.p.bit_length())
            kck, mk = keys[:len(keys) // 2], keys[len(keys) // 2:]
            mine, theirs = confirm(kck, sent, got, a), confirm(kck, got, sent, b)
            print(f"{head} => {commit(sent)} {mine} 0\n{head} {theirs} => {commit(sent)} {mine} b{mk}")
            print(f"{head} {theirs}0 => {commit(sent)} {mine} fail 6\n{head} {commit(got)} => {commit(sent)} {mine} fail 6")

        p, v = G.p, rng.choice([0, rng.randrange(G.p), rng.randrange(G.p)])
        draws = [0] + [rng.randrange(3 * p) for _ in range(40)]
        qr, qnr = (next(r % p for r in draws if lgr(r % p, p) == s) for s in (1, -1))
        print(f"symbol {p} 1 {show(draws)} => {qr}\nsymbol {p} -1 {show(draws)} => {qnr}\nsymbol {p} 0 {show(draws)} => 0")
        print(f"lgr {v} {p} => {lgr(v, p)}\nlen {p} => {p.bit_length()}\nlsb b{a}1 => 1\nlsb b{a}0 => 0")
        for r in rng.randrange(p ** 2), p - 2, p - 1:
            n = (r % (p - 1) + 1) ** 2 * v
            print(f"blinded {p} {qr} {qnr} {v} {r} => b{int(lgr(v, p) == 1)}")
            print(f"blinded {p} {qnr} {qr} {v} {r} => b{int(lgr(v, p) == -1)}")
            print(f"blinded {p} {qr} {qr} {v} {r} => b{int(lgr(v, p) == (1 if r % (p - 1) % 2 == 0 else -1))}")
        print(f"order b{a} b{b} =>", *("b" + s for s in order(a, b)))
        print(f"order b{a} b{a} => b0 b0\norder b{a} b{a}0 => b{a} b{a}0")
        q = G.q
        print(f"keep {q} 2 {q - 2} {private} {mask} => {private} {sent[0]}\nkeep {q} 2 {q - 1} {private} {mask} => {private} {sent[0]}")
        print(f"keep {q} 3 {q - 1} {private} {mask} => 3 2\nkeep {q} 1 2 2 2 => fail\nkeep {q} 2 {q} 2 2 => fail")
