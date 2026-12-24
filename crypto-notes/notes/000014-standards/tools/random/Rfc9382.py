#!/usr/bin/env python3
"""Rfc9382.py SEED COUNT: vectors on random inputs. The package pycryptodome gives the five curves, HKDF and CMAC, and
hashlib and hmac give the rest. The steps of the protocol are written here, and run on small curves too."""
import hashlib, hmac, math, os, random, sys
from Crypto.Cipher import AES
from Crypto.Hash import CMAC, SHA256, SHA512
from Crypto.Protocol.KDF import HKDF
from Crypto.PublicKey import ECC
from Crypto.Signature import eddsa
import Domain

x = lambda *bs: " ".join("fail" if b is None else "x" + b.hex() for b in bs)
length = lambda s: len(s).to_bytes(8, "little")
prefixed = lambda *ss: b"".join(length(s) + s for s in ss)
halves = lambda s: (s[:len(s) // 2], s[len(s) // 2:])
is_prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))

class Named:
    """Elements are their encodings."""
    def __init__(self, name, h, M, N):
        self.name, self.h, key = name, h, ECC.generate(curve=name)
        self.p, self.edwards, self.n = int(key._curve.order), name.startswith("ed"), key.pointQ.size_in_bytes()
        self.G = key._curve.G
        self.size = len(M) // 2 if self.edwards else 2 * self.n + 1
        self.I, self.P = self.encode(self.G.point_at_infinity()), self.encode(self.G)
        self.M, self.N = (self.encode(self.decode(bytes.fromhex(s))) for s in (M, N))
    def encode(self, Q):
        if self.edwards:
            return (int(Q.y) | int(Q.x) % 2 << 8 * self.size - 1).to_bytes(self.size, "little")
        return b"\0" if Q.is_point_at_infinity() else b"\4" + int(Q.x).to_bytes(self.n, "big") + int(Q.y).to_bytes(self.n, "big")
    def decode(self, s):
        if s == self.I:
            return self.G.point_at_infinity()
        return (eddsa.import_public_key(s) if self.edwards else ECC.import_key(s, curve_name=self.name)).pointQ
    add = lambda self, X, Y: self.encode(self.decode(X) + self.decode(Y))
    neg = lambda self, X: X if X == self.I else self.encode(-self.decode(X))
    mul = lambda self, k, X: self.encode(self.decode(X) * k)

class Small:
    """A curve with a cofactor over a field of fewer than 256 elements, which p divides or not."""
    def __init__(self, rng, divides):
        while True:
            self.E = Domain.curve(rng, (rng.choice([61, 101, 251]),))
            Ps = Domain.points(self.E)
            self.p = max(d for d in range(2, len(Ps) + 1) if len(Ps) % d == 0 and is_prime(d))
            self.h = len(Ps) // self.p
            if self.p > 4 and self.h % self.p == 0 if divides else self.p > 10 and self.h > 1 and self.h % self.p:
                break
        self.all, self.I, self.size = [self.encode(P) for P in Ps], b"\0", 3
        self.P, self.M, self.N = rng.sample([X for X in self.all[1:] if self.mul(self.p, X) == self.I], 3)
        self.head = f"{self.E[0][0]} {self.E[1]} {self.E[2]} {self.P[1]} {self.P[2]} {self.p} {self.h} {x(self.M, self.N)}"
    encode = lambda self, P: bytes([4, *P]) if P else b"\0"
    decode = lambda self, s: tuple(s[1:]) or None
    add = lambda self, X, Y: self.encode(Domain.add(self.E, self.decode(X), self.decode(Y)))
    neg = lambda self, X: self.encode(Domain.neg(self.E, self.decode(X)))
    mul = lambda self, k, X: self.encode(Domain.mul(self.E, k, self.decode(X)))

def printed():
    """The points as section 6 prints them."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../vectors/Rfc9382/text.vec")
    lines = [l.split() for l in open(path) if l.startswith("printed-")]
    return {l[0][8:]: (l[2][1:], l[4][1:]) for l in lines}

class Suite:
    def __init__(self, G, name, head, max):
        self.G, self.name, self.head, self.max = G, name, head, max
        self.H, self.cmac = (SHA512 if "512" in name else SHA256), "CMAC" in name
        self.L, self.B, self.scalar = self.H.digest_size, self.H.block_size, ((G.p - 1).bit_length() + 7) // 8
    op = lambda self, name: f"{name}-{self.name}{self.head}"
    hash = lambda self, s: self.H.new(s).digest()
    kdf = lambda self, ikm, salt, info, L: HKDF(ikm, L, salt or bytes(self.L), self.H, context=info)
    mac = lambda self, key, s: (CMAC.new(key, s, ciphermod=AES).digest() if self.cmac
                                else hmac.digest(key, s, "sha512" if self.L == 64 else "sha256"))
    number = lambda self, w: w.to_bytes(self.scalar, "big")

def suites():
    names = {"P256": ("p256", 1), "P384": ("p384", 1), "P521": ("p521", 1), "edwards25519": ("ed25519", 8), "edwards448": ("ed448", 4)}
    groups = {k: Named(*names[k], *v) for k, v in printed().items()}
    rows = ("P256-SHA256-HMAC P256-SHA512-HMAC P384-SHA256-HMAC P384-SHA512-HMAC P521-SHA512-HMAC edwards25519-SHA256-HMAC "
            "edwards448-SHA512-HMAC P256-SHA256-CMAC P256-SHA512-CMAC")
    return [Suite(groups[r.split("-")[0]], r, "", 2 ** 61) for r in rows.split()]

def small(rng, max, divides=False):
    G = Small(rng, divides)
    return Suite(G, "small", f" {G.head} {max}", max)

def flip(rng, s):
    i = rng.randrange(len(s))
    return s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:]

def run(rng, S, refusals):
    G, string = S.G, lambda: rng.randbytes(rng.randrange(20))
    A, B, AAD, (w, a, b) = string(), string(), string(), (rng.randrange(G.p) for _ in range(3))
    share = lambda r, M: G.add(G.mul(w, M), G.mul(r, G.P))
    secret = lambda r, Q, M: G.mul(G.h * r, G.add(Q, G.neg(G.mul(w, M))))
    def keys(pA, pB, K):
        TT = prefixed(A, B, pA, pB, K, S.number(w))
        Ke, Ka = halves(S.hash(TT))
        KcA, KcB = halves(S.kdf(Ka, b"", b"ConfirmationKeys" + AAD, 32 if S.cmac else S.L))
        return TT, Ke, Ka, KcA, KcB, S.mac(KcA, TT), S.mac(KcB, TT)
    pA, pB = share(a, G.M), share(b, G.N)
    K = secret(a, pB, G.N)
    TT, Ke, Ka, KcA, KcB, cA, cB = keys(pA, pB, K)
    print(S.op("group"), "=>", G.p, G.h, G.size, S.scalar, x(G.I, G.P, G.M, G.N))
    print(S.op("w"), x(A), "=>", int.from_bytes(S.hash(A), "big") % G.p)
    print(S.op("TT"), x(A, B, pA, pB, K), w, "=>", x(TT))
    print(S.op("secrets"), x(TT), "=>", x(Ke, Ka))
    print(S.op("confirmationKeys"), x(Ka, AAD), "=>", x(KcA, KcB))
    print(S.op("MAC"), x(KcA, TT), "=>", x(cA))
    print(S.op("KDF"), x(TT, A, B), 99, "=>", x(S.kdf(TT, A, B, 99)))
    print(S.op("A"), x(A, B, AAD), w, a, x(pB, cB), "=>", x(Ke, pA, cA))
    print(S.op("B"), x(A, B, AAD), w, b, x(pA, cA), "=>", x(Ke, pB, cB))
    print(S.op("decode"), x(G.I), "=>", x(G.I))
    for s in pA + b"\0", pA[:-1], b"", *([] if getattr(G, "edwards", 0) else [bytes([2 + pA[-1] % 2]) + pA[1:len(pA) // 2 + 1]]):
        print(S.op("decode"), x(s), "=>", x(s if s == G.I else None))
    if refusals:
        print(S.op("shares"), w, a, b, "=>", x(pA, pB, K, secret(b, pA, G.M)))
        print(S.op("A"), x(A, B, AAD), w, a, "=> fail", x(pA))
        print(S.op("B"), x(A, B, AAD), w, b, "=> fail")
        print(S.op("A"), x(A, B, AAD), w, a, x(pB), "=> fail", x(pA, cA))
        print(S.op("B"), x(A, B, AAD), w, b, x(pA), "=> fail", x(pB))
        print(S.op("A"), x(A, B, AAD), w, a, x(pB, flip(rng, cB)), "=> fail", x(pA, cA))
        print(S.op("B"), x(A, B, AAD), w, b, x(pA, flip(rng, cA)), "=> fail", x(pB))
        bad = bytes([4, rng.randrange(256), rng.randrange(256)])
        if bad not in G.all:
            print(S.op("A"), x(A, B, AAD), w, a, x(bad, cB), "=> fail", x(pA))
            print(S.op("B"), x(A, B, AAD), w, b, x(bad, cA), "=> fail")
        Q = rng.choice(G.all)  # any element of the group is taken
        _, Ke, _, _, _, cA, cB = keys(pA, Q, secret(a, Q, G.N))
        print(S.op("A"), x(A, B, AAD), w, a, x(Q, cB), "=>", x(Ke, pA, cA))
        _, Ke, _, _, _, cA, cB = keys(Q, pB, secret(b, Q, G.M))
        print(S.op("B"), x(A, B, AAD), w, b, x(Q, cA), "=>", x(Ke, pB, cB))

def limits(rng):
    m = 64 + 32 + 2 ** 13 + 2
    S, z = small(rng, m), bytes
    G = S.G
    print(small(rng, m - 1).op("group"), "=> fail")
    for d in 0, 1:
        out = lambda f: "fail" if d else f()
        n = m - 1 - 64 - 48 - 9 - S.scalar + d
        for A, B in (z(n - 5), z(5)), (z(5), z(n - 5)):
            print(S.op("TT"), x(A, B, G.M, G.N, G.P), 1, "=>", out(lambda: x(prefixed(A, B, G.M, G.N, G.P, S.number(1)))))
        print(S.op("secrets"), x(z(m - 1 + d)), "=>", out(lambda: x(*halves(S.hash(z(m - 1))))))
        print(S.op("confirmationKeys"), x(z(16), z(8176 + d)), "=>",
              out(lambda: x(*halves(S.kdf(z(16), b"", b"ConfirmationKeys" + z(8176), 32)))))
        print(S.op("MAC"), x(z(16), z(m - 65 + d)), "=>", out(lambda: x(S.mac(z(16), z(m - 65)))))
        for args in (z(m - 65 + d), b"", b"", 9), (b"k", z(m - 1 + d), b"", 9), (b"k", b"", z(m - 98 + d), 9), (b"k", b"", b"", 8160 + d):
            print(S.op("KDF"), x(*args[:3]), args[3], "=>", out(lambda: x(S.kdf(*args))))
        for A, B in (z(72 + d), z(3)), (z(3), z(72 + d)):
            print("perUser 100", x(A, B), "=>", out(lambda: x(*(S.hash(c + b" SPAKE2" + prefixed(A, B)) for c in (b"M", b"N")))))
    print("symmetric 100 =>", x(S.hash(b"M AND N SPAKE2")))

def appendix(rng, rows):
    B, n = rng.randbytes(32), rng.randrange(5)
    series = [B]
    for _ in range(999):
        series.append(hashlib.sha256(series[-1]).digest())
    print("blocks", x(B), n, "=>", x(b"".join(series[:n])))
    for S in rows[0], rows[2], rows[4], rows[5], rows[6]:
        G, name = S.G, S.name.split("-")[0]
        n = G.size if G.edwards else G.n + 1
        form = lambda s: (s if n == 32 else s[:-1] + bytes([s[-1] & 128])) if G.edwards else bytes([s[0] & 1 | 2]) + s[1:]
        for s in rng.randbytes(n), b"\xff" * n, bytes(n - 1) + b"\xff", b"\xfe" + bytes(n - 1):
            print(f"format-{name}", x(s), "=>", x(form(s)))
        print(f"order-{name}", x(G.I), "=> 0")
        if G.edwards:
            print(f"order-{name}", x(G.P), "=> 1")
        if G.edwards:
            T = (G.G.point_at_infinity()._curve.p - 1).to_bytes(n, "little")  # the point of order 2
            print(f"order-{name}", x(G.add(G.M, T)), "=> 0")
        if name in ("edwards25519", "edwards448"):
            for i in range(1, 990):
                s = form(b"".join(series[i:i + 3])[:n])
                try:
                    if G.mul(G.p, s) == G.I:
                        break
                except ValueError:
                    pass
            print(f"generate-{name}", x(B), "=>", x(s))

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]))
    rows = suites()
    for S in rows:
        run(rng, S, False)
    limits(rng)
    appendix(rng, rows)
    for _ in range(int(sys.argv[2])):
        run(rng, small(rng, 2 ** 61), True)
        s = rng.randbytes(rng.randrange(600))
        print("len", x(s), "=>", x(length(s)))
    print("other", x(b"1.3.132.0.10"), "=>", x(b"M SPAKE2 seed OID 1.3.132.0.10", b"N SPAKE2 seed OID 1.3.132.0.10"))
