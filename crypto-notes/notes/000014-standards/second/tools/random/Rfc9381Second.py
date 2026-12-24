#!/usr/bin/env python3
"""Rfc9381Second.py SEED COUNT: honest, altered and dishonest proofs from Python's integers, hashlib and hmac, with
keys from the packages cryptography and pycryptodome."""
import hashlib, hmac, itertools, math, random, sys
from Crypto.Signature.pss import MGF1
from Crypto.Hash import SHA256, SHA384, SHA512
from Crypto.Util.number import getPrime
from cryptography.hazmat.primitives.asymmetric import ec, ed25519
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
text = lambda: rng.randbytes(rng.choice([0, 1, rng.randrange(150)]))
WHY = "tooLong noPoint length range point key weakKey mismatch".split()
show = lambda r: f"fail {WHY.index(r)}" if isinstance(r, str) else f"{x(r)} -1"

def rsa():
    while True:
        p, q = (getPrime(rng.randrange(150, 400), rng.randbytes) for _ in "pq")
        e = rng.choice([3, 17, 65537])
        if math.gcd(e, (p - 1) * (q - 1)) == 1: break
    n, i, alpha = p * q, rng.randrange(3), text()
    d, k, H = pow(e, -1, math.lcm(p - 1, q - 1)), (n.bit_length() + 7) // 8, [SHA256, SHA384, SHA512][i]
    m = lambda salt, alpha: int.from_bytes(MGF1(bytes([i + 1, 1]) + salt + alpha, k - 1, H))
    beta = lambda pi: H.new(bytes([i + 1, 2]) + pi).digest()
    salt, other = k.to_bytes(4) + n.to_bytes(k), text()
    print(f"rsa-salt {n} {e} => {x(salt)}")
    pi = pow(m(other, alpha), d, n).to_bytes(k)
    print(f"rsa-salted {i + 1} {x(other)} {n} {e} {d} {x(alpha)} => {x(pi)} {x(beta(pi))} {x(beta(pi))}")
    pi = pow(m(salt, alpha), d, n).to_bytes(k)
    print(f"rsa-whole {i + 1} {n} {e} {d} {x(alpha)} => {x(pi)} {x(beta(pi))} {x(beta(pi))}")
    shifted = [s.to_bytes(k) for s in (int.from_bytes(pi) + n, n, n - 1) if s < 256**k]
    for a, s in [(alpha + b"\0", pi)] + [(alpha, s) for s in [pi, flip(pi), pi[1:], b"\0" + pi, pi + b"\0", b"", *shifted]]:
        v = int.from_bytes(s)
        r = "length" if len(s) != k else "range" if v >= n else beta(s) if pow(v, e, n) == m(salt, a) else "mismatch"
        print(f"rsa-verify {i + 1} {n} {e} {x(a)} {x(s)} => {show(r)}")

def root(a, p):
    """A square root modulo p, for p = 3 mod 4 or 5 mod 8."""
    r = pow(a, (p + 1) // 4, p) if p % 4 == 3 else pow(a, (p + 3) // 8, p)
    return next((s for s in (r, r * pow(2, p // 4, p) % p) if (s * s - a) % p == 0), None)

def xmd(H, msg, dst):
    h, dst = lambda m: H(m).digest(), dst + bytes([len(dst)])
    b0 = h(bytes(H().block_size) + msg + b"\0\x30\0" + dst)
    b1 = h(b0 + b"\1" + dst)
    return (b1 + h(bytes(s ^ t for s, t in zip(b0, b1)) + b"\2" + dst))[:48]

class Suite:
    def mul(S, k, P):
        R = S.zero
        for bit in bin(k)[2:]:
            R = S.add(R, R)
            if bit == "1": R = S.add(R, P)
        return R
    def hash(S, front, body): return S.H(bytes([S.id, front]) + body + b"\0").digest()
    def point(S, salt, alpha):
        if S.id % 2 == 0:
            u = int.from_bytes(xmd(S.H, salt + alpha, b"ECVRF_" + S.ID + bytes([S.id]))) % S.p
            return S.mul(S.h, S.map(u))
        for ctr in range(256):
            P = S.interpret(S.hash(1, salt + alpha + bytes([ctr])))
            if P != "invalid" and S.mul(S.h, P) != S.zero: return S.mul(S.h, P)
    def challenge(S, *P): return int.from_bytes(S.hash(2, b"".join(map(S.enc, P)))[:16], S.order)
    def proof(S, Y, H, Gamma, U, V, s):
        c = S.challenge(Y, H, Gamma, U, V)
        return S.enc(Gamma) + c.to_bytes(16, S.order) + (s(c) % S.q).to_bytes(32, S.order)
    def prove(S, d, H, k):
        return S.proof(S.mul(d, S.B), H, S.mul(d, H), S.mul(k, S.B), S.mul(k, H), lambda c: k + c * d)
    def parts(S, pi):
        if len(pi) != S.len + 48: return "length"
        Gamma, c, s = S.dec(pi[:-48]), int.from_bytes(pi[-48:-32], S.order), int.from_bytes(pi[-32:], S.order)
        return "point" if Gamma == "invalid" else "range" if s >= S.q else (Gamma, c, s)
    def beta(S, pi):
        D = S.parts(pi)
        return D if isinstance(D, str) else S.hash(3, S.enc(S.mul(S.h, D[0])))
    def verify(S, validate, PK, alpha, pi):
        Y, D = S.dec(PK), S.parts(pi)
        if Y == "invalid": return "key"
        if validate and S.mul(S.h, Y) == S.zero: return "weakKey"
        if isinstance(D, str): return D
        (Gamma, c, s), H = D, S.point(PK, alpha)
        U, V = (S.add(S.mul(s, P), S.neg(S.mul(c, Q))) for P, Q in ((S.B, Y), (H, Gamma)))
        return S.beta(pi) if c == S.challenge(Y, H, Gamma, U, V) else "mismatch"

class P256(Suite):
    p, q, h = 2**256 - 2**224 + 2**192 + 2**96 - 1, ec.SECP256R1().group_order, 1
    zero, H, order, len, ID = None, hashlib.sha256, "big", 33, b"P256_XMD:SHA-256_SSWU_NU_"
    def __init__(S, id):
        G = ec.derive_private_key(1, ec.SECP256R1()).public_key().public_numbers()
        S.id, S.B, S.b = id, (G.x, G.y), (G.y**2 - G.x**3 + 3 * G.x) % S.p
    def neg(S, P): return P and (P[0], -P[1] % S.p)
    def add(S, P, Q):
        if P is None or Q is None: return P or Q
        if Q == S.neg(P): return None
        l = (3 * P[0]**2 - 3) * pow(2 * P[1], -1, S.p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, S.p)
        u = (l * l - P[0] - Q[0]) % S.p
        return u, (l * (P[0] - u) - P[1]) % S.p
    def enc(S, P): return b"\0" if P is None else bytes([2 + P[1] % 2]) + P[0].to_bytes(32)
    def dec(S, s):
        if s == b"\0": return None
        try: P = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), s).public_numbers()
        except ValueError: return "invalid"
        return P.x, P.y
    def interpret(S, s): return S.dec(b"\2" + s)
    def map(S, u):
        p, t = S.p, -10 * u * u
        x1 = S.b * pow(3, -1, p) * (1 + pow(t * t + t, -1, p)) % p
        a, y = next((a, y) for a in (x1, t * x1 % p) if (y := root(a**3 - 3 * a + S.b, p)) is not None)
        return a, y if y % 2 == u % 2 else p - y
    def key(S):
        d = rng.choice([1, S.q - 1, rng.randrange(1, S.q), rng.randrange(1, S.q)])
        PK = ec.derive_private_key(d, ec.SECP256R1()).public_key().public_bytes(Encoding.X962, PublicFormat.CompressedPoint)
        return d.to_bytes(32), d, PK
    def nonce(S, SK, m):
        mac, seed = lambda K, V: hmac.digest(K, V, "sha256"), SK + (int.from_bytes(S.H(m).digest()) % S.q).to_bytes(32)
        K, V = bytes(32), b"\1" * 32
        for octet in b"\0", b"\1":
            K = mac(K, V + octet + seed); V = mac(K, V)
        while True:
            V = mac(K, V)
            if 0 < int.from_bytes(V) < S.q: return int.from_bytes(V)
            K = mac(K, V + b"\0"); V = mac(K, V)
    def others(S, PK):
        P = S.dec(PK)
        return [b"\4" + P[0].to_bytes(32) + P[1].to_bytes(32), b"\0", bytes(33), b"\2" + S.p.to_bytes(32), b"\4" + PK[1:]]
    def small(S): return [None]

class Ed25519(Suite):
    p, q, h = 2**255 - 19, 2**252 + 27742317777372353535851937790883648493, 8
    zero, H, order, len, ID = (0, 1), hashlib.sha512, "little", 32, b"edwards25519_XMD:SHA-512_ELL2_NU_"
    def __init__(S, id):
        S.id, S.d = id, -121665 * pow(121666, -1, S.p) % S.p
        S.B = S.dec((4 * pow(5, -1, S.p) % S.p).to_bytes(32, "little"))
        S.T = next(T for y in itertools.count(2) if (P := S.dec(y.to_bytes(32, "little"))) != "invalid"
                   and S.mul(4, T := S.mul(S.q, P)) != S.zero)
    def neg(S, P): return -P[0] % S.p, P[1]
    def add(S, P, Q):
        t = S.d * P[0] * P[1] * Q[0] * Q[1]
        return ((P[0] * Q[1] + P[1] * Q[0]) * pow(1 + t, -1, S.p) % S.p, (P[1] * Q[1] + P[0] * Q[0]) * pow(1 - t, -1, S.p) % S.p)
    def enc(S, P): return (P[1] + (P[0] % 2 << 255)).to_bytes(32, "little")
    def dec(S, s):
        sign, y = divmod(int.from_bytes(s, "little"), 2**255)
        r = root((y * y - 1) * pow(S.d * y * y + 1, -1, S.p), S.p)
        if len(s) != 32 or y >= S.p or r is None or r == 0 and sign: return "invalid"
        return r if r % 2 == sign else S.p - r, y
    def interpret(S, s): return S.dec(s[:32])
    def map(S, u):
        p, J = S.p, 486662
        s1 = -J * pow(1 + 2 * u * u, -1, p) % p
        sign, s, t = next((c, s, t) for c, s in ((1, s1), (0, (-s1 - J) % p)) if (t := root(s**3 + J * s * s + s, p)) is not None)
        t, c = t if t % 2 == sign else p - t, root(-486664, p)
        return (c if c % 2 == 0 else p - c) * s * pow(t, -1, p) % p, (s - 1) * pow(s + 1, -1, p) % p
    def key(S):
        SK = rng.randbytes(32)
        d = int.from_bytes(S.H(SK).digest()[:32], "little") % 2**254 // 8 * 8 + 2**254
        return SK, d, ed25519.Ed25519PrivateKey.from_private_bytes(SK).public_key().public_bytes_raw()
    def nonce(S, SK, m): return int.from_bytes(S.H(S.H(SK).digest()[32:] + m).digest(), "little") % S.q
    def others(S, PK):
        return [(S.p + rng.randrange(19) + rng.randrange(2) * 2**255).to_bytes(32, "little"), (2**255 + 1).to_bytes(32, "little")]
    def small(S): return [S.mul(j, S.T) for j in range(8)]

def ecvrf(S):
    (SK, d, PK), alpha, salt = S.key(), text(), text()
    check = lambda PK, a, pi: [print(f"verify {S.id} b{v} {x(PK)} {x(a)} {x(pi)} => {show(S.verify(v, PK, a, pi))}") for v in (0, 1)]
    honest = lambda H: S.prove(d, H, S.nonce(SK, S.enc(H)))
    print(f"key {S.id} {x(SK)} => {d} {x(PK)}")
    pi = honest(S.point(salt, alpha))
    print(f"salted {S.id} {x(salt)} {x(SK)} {x(alpha)} => {x(pi)} {x(S.beta(pi))} {x(S.beta(pi))}")
    H = S.point(PK, alpha)
    pi = honest(H)
    print(f"whole {S.id} {x(SK)} {x(alpha)} => {x(pi)} {x(S.beta(pi))} {x(S.beta(pi))}")
    s = int.from_bytes(pi[-32:], S.order)
    for p in [pi[:-1], pi + b"\0", flip(pi[:-48]) + pi[-48:], pi[:-48] + flip(pi[-48:-32]) + pi[-32:], pi[:-32] + flip(pi[-32:]),
              *(pi[:-32] + t.to_bytes(32, S.order) for t in (s + S.q, S.q, S.q - 1) if t < 2**256)]:
        print(f"hash {S.id} {x(p)} => {show(S.beta(p))}")
        print(f"verify {S.id} b1 {x(PK)} {x(alpha)} {x(p)} => {show(S.verify(1, PK, alpha, p))}")
    check(PK, alpha + b"\0", pi); check(flip(PK), alpha, pi); check(PK[:-1], alpha, pi)
    # Another nonce, also zero, where U and V are the identity.
    check(PK, alpha, S.prove(d, H, rng.choice([0, rng.randrange(S.q)])))
    # Other strings as keys, with the honest proof and with one for the salt that they give.
    for other in S.others(PK):
        check(other, alpha, pi); check(other, alpha, honest(S.point(other, alpha)))
    # Keys and proofs with a component of small order.
    T, R, e = rng.choice(S.small()), rng.choice(S.small()), rng.choice([0, d])
    Y = S.add(S.mul(e, S.B), T)
    H = S.point(S.enc(Y), alpha)
    Gamma = S.add(S.mul(e, H), R)
    print(f"weak {S.id} {x(S.enc(Y))} => b{int(e == 0)}")
    for k in rng.randrange(S.q), next(k for k in itertools.count(1) if S.challenge(Y, H, Gamma, S.mul(k, S.B), S.mul(k, H)) % 8 == 0):
        check(S.enc(Y), alpha, S.proof(Y, H, Gamma, S.mul(k, S.B), S.mul(k, H), lambda c: k + c * e))

suites = [P256(1), P256(2), Ed25519(3), Ed25519(4)]
S = suites[2]
bad = {P[1] for P in S.small()} | {S.p, S.p + 1}
for y in sorted(bad | {y + 1 for y in bad} | {y - 1 for y in bad if y}):
    for sign in 0, 1:
        print(f"listed {x((y + (sign << 255)).to_bytes(32, 'little'))} => b{int(y in bad)}")
for P in S.small():
    print(f"weak 3 {x(S.enc(P))} => b1")
for n in 1, 255, 256, 257, 65535, 65536, S.q, suites[0].q:
    print(f"size {n} => {next(l for l in itertools.count() if n < 256**l)}")
for i in range(int(sys.argv[2])):
    rsa()
    if i % 2 == 0 or i < 4: ecvrf(suites[i % 4 if i < 4 else rng.randrange(4)])
    s = rng.randbytes(rng.randrange(6))
    for o, order in enumerate(["big", "little"]):
        print(f"number {o} {x(s)} => {int.from_bytes(s, order)} {x(s)}")
    b, salt, alpha = rng.randrange(256), text(), text()
    found = any(suites[0].hash(1, salt + alpha + bytes([ctr]))[0] == b for ctr in range(256))
    print(f"rare {x(bytes([b]))} {x(salt)} {x(alpha)} => {-1 if found else WHY.index('noPoint')}")
