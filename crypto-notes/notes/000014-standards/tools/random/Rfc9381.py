#!/usr/bin/env python3
"""Rfc9381.py SEED COUNT: the steps of the text on Python's integers. MGF1 is that of PyCryptodome, and public keys and
the nonces of RFC 6979 come from the package cryptography. Small curves and hash functions with short limits reach the
cases that the ciphersuites do not."""
import hashlib, itertools, math, random, sys
from Crypto.Hash import SHA1, SHA256, SHA384, SHA512
from Crypto.Signature.pss import MGF1
from Crypto.Util.number import isPrime
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519, utils
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
x = lambda s: "fail" if s is None else "x" + s.hex()
be = lambda a, n: a.to_bytes(n, "big") if a < 256**n else None
forever = lambda f: (f() for _ in itertools.count())
flip = lambda s: (int.from_bytes(s, "big") ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s), "big")
text = lambda n=40: rng.randbytes(rng.randrange(n))
FAIL = object()

def rsa():
    bits, e = rng.choice([5, 8, 9, rng.randrange(10, 400)]), rng.choice([3, 17, 65537])
    prime = lambda: next(r for r in forever(lambda: rng.getrandbits(bits) | 1 << bits - 1) if isPrime(r) and (r - 1) % e)
    p = prime()
    q = next(r for r in forever(prime) if r != p)
    n, d = p * q, pow(e, -1, math.lcm(p - 1, q - 1))
    k, alpha, salt = (n.bit_length() + 7) // 8, text(), text(3)
    for name, H, suite, fixed in (("-FDH-VRF-SHA256", SHA256, b"\1", 1), ("-FDH-VRF-SHA384", SHA384, b"\2", 1),
                                  ("-FDH-VRF-SHA512", SHA512, b"\3", 1), ("-SHA-1", SHA1, text(3), 0)):
        op = lambda o: f"{o}-RSA{name} {x(suite) * (1 - fixed)}"
        m = int.from_bytes(MGF1(suite + b"\1" + (be(k, 4) + be(n, k) if fixed else salt) + alpha, k - 1, H), "big")
        pi = be(pow(m, d, n), k)
        beta = H.new(suite + b"\2" + pi).digest()
        print(op("hash"), x(pi), "=>", x(beta))
        pi, beta = (pi, beta) if fixed or salt else (None, None)
        print(op("prove"), x(alpha), x(salt), p, q, d % (p - 1), d % (q - 1), pow(q, -1, p), "=>", x(pi))
        print(op("beta"), x(alpha), x(salt), n, d, "=>", x(beta))
        print(op("verify"), x(alpha), x(salt), x(pi or bytes(k)), n, e, "=>", x(beta))
        for other in (flip(pi or bytes(k)), be(pow(m + 1, d, n), k), be(n, k), be(pow(m, d, n) + n, k)):
            if other:
                print(op("verify"), x(alpha), x(salt), x(other), n, e, "=> fail")
    suite = text(3)
    for limit, result in ((len(suite) + 2**32 + 1, "x00"), (len(suite) + 2**32, "fail")):
        print(f"hash-RSA-table 1 1 {limit} 2 {x(suite)} x => {result}")

def sqrt(a, p):
    if p % 4 == 3 or p % 8 == 5:
        roots = [r := pow(a, (p + 1) // 4 if p % 4 == 3 else (p + 3) // 8, p), r * pow(2, p // 4, p) % p]
    return next((r for r in (roots if p > 999 else range(p)) if (r * r - a) % p == 0), None)

class Suite:
    """FAIL is "INVALID" where a point is expected, since None is the point at infinity."""
    cLen, fixed, limit = 16, True, 2**61
    def mul(S, k, P):
        return S.O if k == 0 else S.add(R := S.mul(k // 2, S.add(P, P)), P) if k % 2 else S.mul(k // 2, S.add(P, P))
    def sub(S, P, Q): return S.add(P, S.neg(Q))
    def show(S, P): return "fail" if P is FAIL else x(S.string(P))
    def line(S, op, args, *result): print(f"{op}-{S.name}", *args, "=>", *result)
    def attempt(S, salt, alpha, ctr):
        m = S.suite + b"\1" + salt + alpha + bytes([ctr, 0])
        H = S.interpret(S.hash(m)) if len(m) < S.limit else FAIL
        H = S.mul(S.h, H) if H is not FAIL and S.h > 1 else H
        return FAIL if H == S.O else H
    def encode(S, salt, alpha):
        return next((H for ctr in range(256) if (H := S.attempt(salt, alpha, ctr)) is not FAIL), FAIL)
    def field(S, msg):
        DST = b"ECVRF_" + S.ID + S.suite
        DST += bytes([len(DST)])
        b0 = S.hash(bytes(S.block) + msg + b"\0\x30\0" + DST)
        b1 = S.hash(b0 + b"\1" + DST)
        return int.from_bytes((b1 + S.hash(bytes(a ^ b for a, b in zip(b0, b1)) + b"\2" + DST))[:48], "big") % S.p
    def challenge(S, *P): return S.int(S.hash(S.suite + b"\2" + b"".join(map(S.string, P)) + b"\0")[:S.cLen])
    def proof(S, Gamma, c, s):
        pi = S.string(Gamma) + S.octets(c, S.cLen) + S.octets(s, S.qLen)
        return pi if len(pi) == S.ptLen + S.cLen + S.qLen else None
    def prove(S, SK, alpha, salt):
        Y = S.mul(a := S.x(SK), S.B)
        if (H := S.encode(S.string(Y) if S.fixed else salt, alpha)) is FAIL: return None
        Gamma, k = S.mul(a, H), S.nonce(SK, S.string(H))
        c = S.challenge(Y, H, Gamma, S.mul(k, S.B), S.mul(k, H))
        return S.proof(Gamma, c, (k + c * a) % S.q)
    def decode(S, pi):
        Gamma, c, s = S.point(pi[:S.ptLen]), S.int(pi[S.ptLen:-S.qLen]), S.int(pi[-S.qLen:])
        return None if Gamma is FAIL or s >= S.q else (Gamma, c, s)
    def beta(S, pi):
        return (D := pi and S.decode(pi)) and S.hash(S.suite + b"\3" + S.string(S.mul(S.h, D[0])) + b"\0")
    def verify(S, PK, alpha, pi, validate, salt):
        if (Y := S.point(PK)) is FAIL or validate and S.mul(S.h, Y) == S.O or not (D := S.decode(pi)): return None
        Gamma, c, s = D
        if (H := S.encode(PK if S.fixed else salt, alpha)) is FAIL: return None
        U, V = S.sub(S.mul(s, S.B), S.mul(c, Y)), S.sub(S.mul(s, H), S.mul(c, Gamma))
        return S.beta(pi) if c == S.challenge(Y, H, Gamma, U, V) else None
    def check(S, PK, alpha, pi, salt):
        S.line("verify", [x(PK), x(alpha), x(pi), x(salt)], *(x(S.verify(PK, alpha, pi, v, salt)) for v in (1, 0)))
    def random(S): return next(P for P in forever(lambda: S.interpret(rng.randbytes(32))) if P is not FAIL)
    def forge(S, PK, a, T, alpha, salt):
        """A proof for a key string, the scalar a and the point a H + T, which holds if c T and c (Y - a B) vanish."""
        if (H := S.encode(PK if S.fixed else salt, alpha)) is not FAIL and (Gamma := S.add(S.mul(a, H), T)) is not None:
            for k in itertools.islice(forever(lambda: rng.randrange(S.q)), 30):
                c = S.challenge(S.point(PK), H, Gamma, S.mul(k, S.B), S.mul(k, H))
                if c % max(S.h, 1) == 0: break
            S.check(PK, alpha, S.proof(Gamma, c, (k + c * a) % S.q), salt)
    def run(S, SK):
        alpha, salt, key = text(S.long), text(S.long), x(SK) if isinstance(SK, bytes) else SK
        P, PK, pi = [S.random() for _ in range(5)], S.string(S.mul(S.x(SK), S.B)), S.prove(SK, alpha, salt)
        P[rng.randrange(5)] = S.O
        S.line("options", [], x(S.suite), S.show(S.B), S.show(S.O), S.fLen, S.ptLen, S.q, S.qLen, S.cLen, S.h, S.hLen)
        n, s = rng.randrange(4), rng.choice([text(3), flip(PK), PK + b"\0", PK[:-1], b"\0"])
        a = rng.choice([256**n - 1, 256**n, rng.randrange(256**n)])
        S.line("convert", [a, n, x(s)], x(S.octets(a, n)), S.int(s), S.show(S.point(s)))
        S.line("keys", [key], S.x(SK), x(PK))
        S.line("group", [a, S.show(P[0]), S.show(P[1])], S.show(S.mul(a, P[0])), S.show(S.sub(P[0], P[1])))
        S.line("encode", [x(salt), x(alpha)], S.show(S.encode(salt, alpha)))
        S.line("try", [x(salt), x(alpha), a], S.show(S.attempt(salt, alpha, a) if a < 256 else FAIL))
        S.line("DST", [x(salt)], x(b"ECVRF_" + salt + S.suite))
        S.line("nonce", [key, x(s[:S.ptLen])], S.nonce(SK, s[:S.ptLen]))
        S.line("challenge", [*map(S.show, P)], S.challenge(*P))
        for T in [P[0]] + S.torsion:
            S.line("validate", [S.show(T)], int(S.mul(S.h, T) != S.O))
        S.line("prove", [key, x(alpha), x(salt)], x(pi))
        S.line("beta", [key, x(alpha), x(salt)], x(S.beta(pi)))
        pi = pi or S.proof(S.B, 0, 0)
        top = [pi[:-S.qLen] + t for s in (S.q - 1, S.q, S.int(pi[-S.qLen:]) + S.q) if (t := S.octets(s, S.qLen))]
        for other in [pi, flip(pi), flip(pi[:S.ptLen]) + pi[S.ptLen:], *top]:
            S.line("decode", [x(other)], *((S.show(D[0]), *D[1:]) if (D := S.decode(other)) else ["fail"]))
            S.line("hash", [x(other)], x(S.beta(other)))
            S.check(PK, alpha, other, salt)
        S.check(flip(PK), alpha, pi, salt); S.check(PK, alpha + b"\0", pi, salt); S.check(PK, alpha, pi, salt + b"\0")
        T, U = rng.choice(S.torsion), rng.choice(S.torsion)
        S.forge(PK, S.x(SK), T, alpha, salt); S.forge(S.string(T), 0, U, alpha, salt)
        S.forge(S.string(S.add(S.point(PK), T)), S.x(SK), U, alpha, salt)

class Weierstrass(Suite):
    O, torsion, long = None, [None], 40
    int, octets, x = staticmethod(lambda s: int.from_bytes(s, "big")), staticmethod(be), staticmethod(int)
    def neg(S, P): return P and (P[0], -P[1] % S.p)
    def add(S, P, Q):
        if P is None or Q is None: return P or Q
        if P == S.neg(Q): return None
        l = (3 * P[0]**2 + S.a) * pow(2 * P[1], -1, S.p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, S.p)
        return (u := (l * l - P[0] - Q[0]) % S.p), (l * (P[0] - u) - P[1]) % S.p
    def g(S, u): return (u**3 + S.a * u + S.b) % S.p
    def string(S, P): return bytes([2 + P[1] % 2]) + be(P[0], S.fLen) if P else b"\0"
    def point(S, s):
        u, v = S.int(s[1:S.fLen + 1]), S.int(s[S.fLen + 1:])
        if s == b"\0": return None
        if len(s) == 2 * S.fLen + 1 and s[0] == 4 and max(u, v) < S.p and v * v % S.p == S.g(u): return u, v
        if len(s) != S.fLen + 1 or s[0] not in (2, 3) or u >= S.p or (v := sqrt(S.g(u), S.p)) is None: return FAIL
        return u, v if v % 2 == s[0] % 2 else -v % S.p
    def interpret(S, s): return S.point(b"\2" + s[:S.fLen])

class P256(Weierstrass):
    name, suite, fLen, ptLen, qLen, hLen, block, h = "ECVRF-P256-SHA256-TAI", b"\1", 32, 33, 32, 32, 64, 1
    p, a, q = 2**256 - 2**224 + 2**192 + 2**96 - 1, -3, ec.SECP256R1().group_order
    B = (lambda n: (n.x, n.y))(ec.derive_private_key(1, ec.SECP256R1()).public_key().public_numbers())
    b = (B[1]**2 - B[0]**3 - a * B[0]) % p
    def hash(S, m): return hashlib.sha256(m).digest()
    def nonce(S, d, m):
        key = ec.derive_private_key(d, ec.SECP256R1())
        r, s = utils.decode_dss_signature(key.sign(m, ec.ECDSA(hashes.SHA256(), deterministic_signing=True)))
        return (S.int(S.hash(m)) + d * r) * pow(s, -1, S.q) % S.q
    def all(S):
        S.run(d := rng.choice([1, S.q - 1, rng.randrange(1, S.q), rng.randrange(1, S.q)]))
        key = ec.derive_private_key(d, ec.SECP256R1()).public_key()
        form = lambda f: key.public_bytes(serialization.Encoding.X962, f)
        S.line("keys", [d], d, x(form(serialization.PublicFormat.CompressedPoint)))
        S.forge(form(serialization.PublicFormat.UncompressedPoint), d, None, text(), b"")

class SSWU(P256):
    name, suite, ID = "ECVRF-P256-SHA256-SSWU", b"\2", b"P256_XMD:SHA-256_SSWU_NU_"
    def encode(S, salt, alpha):
        u, Z = S.field(salt + alpha), -10
        x1 = -S.b * pow(S.a, -1, S.p) * (1 + pow(Z * Z * u**4 + Z * u * u, -1, S.p)) % S.p
        x1 = x1 if sqrt(S.g(x1), S.p) is not None else Z * u * u * x1 % S.p
        return S.point(bytes([2 + u % 2]) + be(x1, 32))

class Ed25519(Suite):
    name, suite, fLen, ptLen, qLen, hLen, block, h = "ECVRF-EDWARDS25519-SHA512-TAI", b"\3", 32, 32, 32, 64, 128, 8
    p, q, O, long = 2**255 - 19, 2**252 + 27742317777372353535851937790883648493, (0, 1), 40
    d = -121665 * pow(121666, -1, p) % p
    int = staticmethod(lambda s: int.from_bytes(s, "little"))
    octets = staticmethod(lambda a, n: (s := be(a, n)) and s[::-1])
    def __init__(S):
        S.B = S.point(b"\x58" + b"\x66" * 31)
        T = next(T for T in forever(lambda: S.mul(S.q, S.random())) if S.mul(4, T) != S.O)
        S.torsion = [S.mul(i, T) for i in range(8)]
    def hash(S, m): return hashlib.sha512(m).digest()
    def neg(S, P): return -P[0] % S.p, P[1]
    def add(S, P, Q):
        t = S.d * P[0] * Q[0] * P[1] * Q[1]
        return ((P[0] * Q[1] + Q[0] * P[1]) * pow(1 + t, -1, S.p) % S.p,
                (P[1] * Q[1] + P[0] * Q[0]) * pow(1 - t, -1, S.p) % S.p)
    def string(S, P): return S.octets(P[1] | P[0] % 2 << 255, 32)
    def point(S, s):
        sign, v = divmod(S.int(s), 2**255)
        if len(s) != 32 or v >= S.p or (u := sqrt((v * v - 1) * pow(S.d * v * v + 1, -1, S.p), S.p)) is None: return FAIL
        return FAIL if u == 0 and sign else (u if u % 2 == sign else -u % S.p, v)
    def interpret(S, s): return S.point(s[:32])
    def x(S, SK): return S.int(S.hash(SK)[:32]) & (2**254 - 8) | 2**254
    def nonce(S, SK, m): return S.int(S.hash(S.hash(SK)[32:] + m)) % S.q
    def all(S):
        S.run(SK := rng.randbytes(32))
        key = ed25519.Ed25519PrivateKey.from_private_bytes(SK).public_key()
        S.line("keys", [x(SK)], S.x(SK), x(key.public_bytes_raw()))
        bad = {T[1] for T in S.torsion}
        near = [v + 1 for v in bad] + [v ^ 1 << i for v in bad for i in range(248, 255)]
        for v in [rng.getrandbits(255), *range(S.p - 2, S.p + 3), *bad, *near]:
            for s in (S.octets(v, 32), S.octets(v + 2**255, 32)):
                valid = int(v % S.p not in bad)
                print("validate-list", x(s), "=>", valid, "fail" if S.point(s) is FAIL else valid)

class ELL2(Ed25519):
    name, suite, ID = "ECVRF-EDWARDS25519-SHA512-ELL2", b"\4", b"edwards25519_XMD:SHA-512_ELL2_NU_"
    def encode(S, salt, alpha):
        u, J, p = S.field(salt + alpha), 486662, S.p
        s = -J * pow(1 + 2 * u * u, -1, p) % p
        s, sign = (s, 1) if sqrt(s**3 + J * s * s + s, p) is not None else ((-s - J) % p, 0)
        t, c = sqrt(s**3 + J * s * s + s, p), sqrt(-486664, p)
        t, c = t if t % 2 == sign else p - t, c if c % 2 == 0 else p - c
        return S.mul(8, (c * s * pow(t, -1, p) % p, (s - 1) * pow(s + 1, -1, p) % p))

class Small(Weierstrass):
    """With SHA-512, or with a short hash function that is given as a table and is zero on most tries."""
    fixed, long = False, 9
    def __init__(S, table, zero=False):
        while True:
            S.p = next(p for p in forever(lambda: rng.randrange(5, 400)) if isPrime(p))
            S.a, S.b, S.fLen = rng.randrange(S.p), rng.randrange(S.p), 1 + (S.p > 256)
            points = [(u, v) for u in range(S.p) for v in range(S.p) if v * v % S.p == S.g(u)]
            S.q = max(r for r in range(1, len(points) + 2) if (len(points) + 1) % r == 0 and (r == 1 or isPrime(r)))
            S.h = (len(points) + 1) // S.q
            if (4 * S.a**3 + 27 * S.b**2) % S.p and S.q > 4 and S.h < 9 and S.h % S.q:
                if not (table and sqrt(S.b, S.p)): break
        S.B = next(B for P in points if (B := S.mul(S.h, P)))
        S.torsion = [T for T in points + [None] if S.mul(S.h, T) is None]
        S.h *= not zero  # a cofactor that step 5d leaves unused
        S.suite, S.ptLen, S.qLen, S.points, S.table, S.calls = text(3), S.fLen + 1, 1 + (S.q > 255), points, table, {}
        S.hLen, S.late = (rng.randrange(S.fLen, 4), rng.choice([0, 0, 254, 255, 256])) if table else (64, 0)
        S.cLen, S.least = rng.randrange(min(S.hLen, 2) + 1), max(len(S.suite) + 5 * S.ptLen + 3, 2 * S.hLen + 1)
        S.limit = S.least if table else 2**125
    def random(S): return rng.choice(S.points)
    def hash(S, m):
        n = len(S.suite)
        if m[n:n + 1] == b"\1" and m[-2] < S.late: return bytes(S.hLen)
        return S.calls.setdefault(m, hashlib.sha512(m).digest()[:S.hLen])
    def nonce(S, d, m): return (d + int.from_bytes(m, "little")) % S.q
    def line(S, op, args, *result):
        args = [S.p, S.a, S.b, *S.B, S.q, S.h, x(S.suite), S.cLen, *args]
        pairs = [x(s) for pair in S.calls.items() for s in pair]
        print(*([f"{op}-small-table", S.hLen, S.hLen, S.limit, len(args), *args, *pairs] if S.table else
                [f"{op}-small-SHA-512", *args]), "=>", *result)
    def nonces(S):
        """The limits of 5.4.2, each met and missed by one."""
        S.calls, S.late, S.cLen, d = {}, 0, 0, rng.randrange(1, S.q)
        L = S.hLen = 9
        mac = lambda K, V: S.hash(bytes(b ^ 0x5c for b in K) + S.hash(bytes(b ^ 0x36 for b in K) + V))
        bits = lambda T: S.int(T) >> max(0, 8 * len(T) - S.q.bit_length())
        S.limit = 2 * L + 2 * S.qLen + 2
        m = rng.randbytes(S.limit - 1)
        X, K, V = be(d, S.qLen) + be(bits(S.hash(m)) % S.q, S.qLen), bytes(L), b"\1" * L
        for i in b"\0", b"\1": V = mac(K := mac(K, V + i + X), V)
        for _ in range(20):
            T = b""
            while 8 * len(T) < S.q.bit_length(): T += (V := mac(K, V))
            if 0 < bits(T) < S.q:
                S.line("nonce6979", [d, x(m)], bits(T))
                break
            V = mac(K := mac(K, V + b"\0"), V)
        S.line("nonce6979", [d, x(m + b"\0")], "fail")
        S.limit -= 1
        S.line("nonce6979", [d, "x"], "fail")
        for S.hLen, SK, m in ((64, 199, 167), (65, 0, 0), (63, 0, 0), (64, 200, 0), (64, 0, 168)):
            S.calls, S.limit, SK, m = {}, 200, rng.randbytes(SK), rng.randbytes(m)
            S.hash = lambda m: S.calls.setdefault(m, hashlib.shake_128(m).digest(S.hLen))
            ok = S.hLen >= 64 and len(SK) < 200 and len(m) < 168
            S.line("nonce8032", [x(SK), x(m)], S.int(S.hash(S.hash(SK)[32:64] + m)) % S.q if ok else "fail")
    def all(S):
        S.run(rng.choice([0, rng.randrange(S.q), rng.randrange(9 * S.q)]))
        for alpha in itertools.islice(forever(lambda: rng.randbytes(4)), 0 if S.table else 1000):
            S.calls = {}
            if S.interpret(S.hash(S.suite + b"\1" + alpha + b"\0\0")) in S.torsion:  # the first try gives the identity
                S.line("encode", ["x", x(alpha)], S.show(S.encode(b"", alpha)))
                break
        if S.table:
            for S.hLen, S.cLen, S.limit in ((2, 3, 99), (S.fLen - 1, 0, 99), (2, 0, len(S.suite) + 5 * S.ptLen + 2)):
                S.calls = {}
                if S.hLen: S.line("DST", ["x"], "fail")
            S.nonces()

suites = [P256(), SSWU(), Ed25519(), ELL2()]
for i in range(int(sys.argv[2])):
    if i % 2 == 0:
        suites[i // 2 % 4].all()
    rsa(); Small(False, i % 5 == 0).all(); Small(True).all()
