#!/usr/bin/env python3
"""Rfc8032Second.py SEED COUNT: signatures from PyCryptodome, and signatures whose points have a part of small
order, for which the group law says what each equation gives."""
import hashlib, random, sys
from Crypto.Hash import SHA512, SHAKE256
from Crypto.Signature import eddsa
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
le = lambda s: int.from_bytes(s, "little")

class Curve:
    def __init__(self, name, n, p, a, d, L, c, y, tag, H):
        self.__dict__.update(locals())
        self.B = self.decode(y.to_bytes(n, "little"))
    def sqrt(self, v):
        p = self.p
        r = pow(v, (p + 1) // 4, p) if p % 4 == 3 else pow(v, (p + 3) // 8, p)
        return next((s % p for s in (r, r * pow(2, (p - 1) // 4, p)) if (s * s - v) % p == 0), None)
    def decode(self, s):
        sign, y = divmod(le(s), 2**(8 * self.n - 1))
        r = self.sqrt((y * y - 1) * pow(self.d * y * y - self.a, -1, self.p) % self.p) if y < self.p else None
        return None if r is None or r == 0 and sign else (r if r % 2 == sign else self.p - r, y)
    def encode(self, P):
        return (P[1] + (P[0] % 2 << 8 * self.n - 1)).to_bytes(self.n, "little")
    def add(self, P, Q):
        (x, y), (u, v), p = P, Q, self.p
        t = self.d * x * y * u * v
        return (x * v + u * y) * pow(1 + t, -1, p) % p, (y * v - self.a * x * u) * pow(1 - t, -1, p) % p
    def mul(self, k, P):
        return (0, 1) if k == 0 else self.add(P, self.mul(k - 1, P)) if k % 2 else self.mul(k // 2, self.add(P, P))
    def point(self):
        return self.decode(rng.randbytes(self.n - 1) + bytes([rng.choice([0, 128])])) or self.point()

sys.setrecursionlimit(9999)
p, q = 2**255 - 19, 2**448 - 2**224 - 1
E25519 = Curve("Ed25519", 32, p, -1, -121665 * pow(121666, -1, p) % p, 2**252 + 27742317777372353535851937790883648493, 8,
               4 * pow(5, -1, p) % p, b"SigEd25519 no Ed25519 collisions", lambda s, n=64: hashlib.sha512(s).digest())
E448 = Curve("Ed448", 57, q, 1, -39081, 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885, 4,
             298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660,
             b"SigEd448", lambda s, n=114: hashlib.shake_256(s).digest(n))

for _ in range(int(sys.argv[2]) // 4):
    for E, suffix in ((E25519, ""), (E25519, "ctx"), (E25519, "ph"), (E448, ""), (E448, "ph")):
        name, M = E.name + suffix, rng.randbytes(rng.randrange(200))
        C = b"" if name == "Ed25519" else rng.randbytes(rng.choice([1, 255, rng.randrange(1, 256)]))
        k = rng.randbytes(E.n)
        key = eddsa.import_private_key(k)
        A = key.public_key().export_key(format="raw")
        s = eddsa.new(key, "rfc8032", C).sign({32: SHA512, 57: SHAKE256}[E.n].new(M) if suffix == "ph" else M)
        print(f"{name}-sign {x(k)} {x(M)} {x(C)} => {x(A)} {x(s)}")
        print(f"{name}-sign {x(k)} {x(M)} {x(bytes(256))} => {x(A)} fail")
        print(f"{name}-verify {x(A)} {x(M)} {x(s)} {x(C + b'a')} => b00")
        big = s[:E.n] + (le(s[E.n:]) + E.L).to_bytes(E.n, "little")
        print(f"{name}-verify {x(A)} {x(M)} {x(big)} {x(C)} => b00")
        # A = [a]B + T and R = [r]B + U, with T and U of small order.
        a, r = rng.randrange(E.L), rng.randrange(E.L)
        T = E.mul(E.L, E.point())
        U = E.mul(rng.randrange(E.c), T)
        A, R = E.encode(E.add(E.mul(a, E.B), T)), E.encode(E.add(E.mul(r, E.B), U))
        dom = b"" if name == "Ed25519" else E.tag + bytes([suffix == "ph", len(C)]) + C
        h = le(E.H(dom + R + A + (E.H(M, 64) if suffix == "ph" else M)))
        s = R + ((r + h * a) % E.L).to_bytes(E.n, "little")
        print(f"{name}-verify {x(A)} {x(M)} {x(s)} {x(C)} => b1{int(E.add(U, E.mul(h, T)) == (0, 1))}")
    for E in (E25519, E448):
        y = rng.choice([0, 1, E.p - 1, E.p, E.p + 1, rng.randrange(E.p), rng.randrange(2**(8 * E.n - 1))])
        s = (y + (rng.randrange(2) << 8 * E.n - 1)).to_bytes(E.n, "little")
        print(f"{E.name}-decode {x(s)} =>", x(s) if E.decode(s) else "fail")
        v = rng.randrange(E.p)
        print(f"{E.name}-sqrt {v} =>", E.sqrt(v) or "fail")
        P, Q = E.point(), E.point()
        show = lambda R: f"{R[0]} {R[1]}" + (f" {R[0] * R[1] % E.p}" if E.n == 32 else "")
        print(f"{E.name}-add {P[0]} {P[1]} {Q[0]} {Q[1]} {rng.randrange(1, E.p)} =>", *map(show, (E.add(P, P), E.add(P, Q), E.add(P, P))))
