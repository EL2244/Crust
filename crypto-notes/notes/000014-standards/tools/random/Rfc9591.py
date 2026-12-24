#!/usr/bin/env python3
"""Rfc9591.py SEED COUNT: scalars, polynomials and hashes from Python, points from PyCryptodome and OpenSSL, and
each refusal. Whole runs of the protocol are compared with another implementation in vectors/Rfc9591."""
import hashlib, math, random, sys
from Crypto.PublicKey.ECC import EccPoint, _curves
from cryptography.hazmat.primitives.asymmetric import ec, ed448, ed25519
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
L25519, L448 = 2**252 + 0x14def9dea2f79cd65812631a5cf5d3ed, 2**446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
sha256, sha512 = (lambda m: hashlib.sha256(m).digest()), (lambda m: hashlib.sha512(m).digest())
shake = lambda m: hashlib.shake_256(m).digest(114)

def xmd(m, dst):
    dst += bytes([len(dst)])
    b0 = sha256(bytes(64) + m + b"\0\x30\0" + dst)
    b1 = sha256(b0 + b"\1" + dst)
    return (b1 + sha256(bytes(a ^ b for a, b in zip(b0, b1)) + b"\2" + dst))[:48]

def edwards(curve, n):
    encode = lambda P: (int(P.y) | (int(P.x) & 1) << 8 * n - 1).to_bytes(n, "little")
    return lambda k, T=(0, 1): encode(_curves[curve].G * k + EccPoint(*T, curve=curve))

def weierstrass(curve):
    return lambda k: ec.derive_private_key(k, curve).public_key().public_bytes(Encoding.X962, PublicFormat.CompressedPoint)

# The first multiples of the generator, from RFC 9496, A.1.
ristretto = lambda k: bytes.fromhex(["e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76",
    "6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919",
    "94741f5d5d52755ece4f23f044ee27d5d1ea1e2bd196b462166b16152a9d0259"][k - 1])
SUITES = [  # name, context string, order, Ne, Ns, byte order, H, the prefix of H2, multiples of B
    ("Ed25519", b"FROST-ED25519-SHA512-v1", L25519, 32, 32, "little", sha512, b"", edwards("ed25519", 32)),
    ("ristretto255", b"FROST-RISTRETTO255-SHA512-v1", L25519, 32, 32, "little", sha512, None, ristretto),
    ("Ed448", b"FROST-ED448-SHAKE256-v1", L448, 57, 57, "little", shake, b"SigEd448\0\0", edwards("ed448", 57)),
    ("P-256", b"FROST-P256-SHA256-v1", ec.SECP256R1.group_order, 33, 32, "big", sha256, None, weierstrass(ec.SECP256R1())),
    ("secp256k1", b"FROST-secp256k1-SHA256-v1", ec.SECP256K1.group_order, 33, 32, "big", sha256, None,
     weierstrass(ec.SECP256K1()))]
p25519, p448 = 2**255 - 19, 2**448 - 2**224 - 1
# Points of order 2, 4 and 8, and of order 2 and 4.
y8 = 0x7a03ac9277fdc74ec6cc392cfa53202a0f67100d760b3cba4fd84d3d706a17c7
x8 = 0x1fd5b9a006394a28e933993238de4abb5c193c7013e5e238dea14646c545d14a
SMALL = {"Ed25519": [(0, p25519 - 1), (pow(2, (p25519 - 1) // 4, p25519), 0), (x8, y8)], "Ed448": [(0, p448 - 1), (1, 0)]}

for name, context, n, Ne, Ns, order, H, prefix, mul in SUITES:
    S, E, out = lambda v: x((v % n).to_bytes(Ns, order)), lambda k: x(mul(k % n)) if k % n else "fail", lambda s: print(f"{name}-{s}")
    if order == "big":
        scalar = lambda tag, m: int.from_bytes(xmd(m, context + tag), "big") % n
    else:
        scalar = lambda tag, m: int.from_bytes(H((prefix if tag == b"chal" and prefix is not None else context + tag) + m), order) % n
    l, slow = -(-3 * n.bit_length() // 16), order == "big"
    out(f"sizes => {n} {Ne} {Ns} {len(H(b''))} {l}")
    out(f"element {x(bytes(Ne))} => fail 0\n{name}-element {E(1)} => {E(1)} 1")
    for A, B, k in (0, 0, 1), (1, 0, 2), (2, 1, 1), (1, 1, 0), (1, 1, 2):
        if name != "ristretto255" or A == 0:
            out(f"group {E(A)} {E(B)} {k} => {E(A + B)} {E(A - B)} {E(-A)} {E(A * k)} {E(k)} {int(A == B)} 1")
    for T in SMALL.get(name, []):
        out(f"element {x(mul(0, T))} => fail 0\n{name}-element {x(mul(5, T))} => fail 0")
        # The equation is multiplied by the cofactor, so that R can have a component of small order.
        s, r = rng.randrange(n), rng.randrange(n)
        c = scalar(b"chal", mul(r, T) + mul(s) + b"m")
        out(f"verify x6d {x(mul(r, T))}{S(r + c * s)[1:]} {E(s)} => 1\n{name}-verify x6d {x(mul(r, T))}{S(r + c * s + 1)[1:]} {E(s)} => 0")
        out(f"prime-order-verify x6d {x(mul(r, T))}{S(r + c * s)[1:]} {E(s)} => fail")
    if name in SMALL:
        out(f"element {x(mul(0))} => fail 0\n{name}-element {x(b'\2' + bytes(Ne - 1))} => fail 0")
        sk = (ed25519.Ed25519PrivateKey if Ne == 32 else ed448.Ed448PrivateKey).from_private_bytes(rng.randbytes(Ne))
        pk = x(sk.public_key().public_bytes_raw())
        out(f"verify x6d {x(sk.sign(b'm'))} {pk} => 1\n{name}-prime-order-verify x6d {x(sk.sign(b'm'))} {pk} => 1")
    if slow:
        out(f"element x04{E(1)[3:]} => fail 0\n{name}-element x02{'ff' * 32} => fail 0")
        for v in range(2, 8):
            try:
                buf = bytes([2 + v % 2]) + v.to_bytes(32, "big")
                ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1() if name == "P-256" else ec.SECP256K1(), buf)
                out(f"element {x(buf)} => {x(buf)} 1")
            except ValueError:
                out(f"element {x(buf)} => fail 0")
    for a, b, c in (0, 0, 0), (1, 1, 1), (2, 1, 3), (2, 2, 1), (2, 3, 2), (1, 2, n - 1), (1, 2, n):
        out(f"participants {a} {b} {c} => {int(0 < a <= c < n)} {int(a <= b <= c)}")
    # Lists of commitments, with refusals in each place.
    raw = lambda *L: " ".join(f"{S(i)} {E(D)} {E(B)}" for i, D, B in L)
    lst = lambda *L: " ".join(f"{i} {E(D)} {E(B)}" for i, D, B in L)
    a, b, bad = (1, 1, 2), (256, 3, 1), x(bytes(Ne))
    out(f"ascending {lst(a, b)} => 1\n{name}-ascending {lst(b, a)} => 0\n{name}-ascending {lst(a, a)} => 1")
    out(f"list {lst(a, b)} => x{raw(a, b).replace('x', '').replace(' ', '')} 1 256\n{name}-list => x")
    out(f"list {lst(a, (2, 0, 1))} => fail 1 2\n{name}-list {lst((2, 1, 0))} => fail 2")
    out(f"validate {lst(b)} {raw(a, b)} => {lst(a, b)}\n{name}-validate {lst(a)} {raw(b, a)} => fail")
    for other in (2, 1, 2), (1, 2, 2), (1, 1, 1), (1, 2, 1), (256, 1, 2):
        out(f"validate {lst(other)} {raw(a, b)} => fail")
    for more in f"{S(0)} {E(1)} {E(1)}", f"x{'ff' * Ns} {E(1)} {E(1)}", f"{S(1)} {bad} {E(1)}", f"{S(1)} {E(1)} {bad}":
        out(f"validate {lst(b)} {more} {raw(b)} => fail")
    out(f"factor 2 1 5 2 6 2 7 => {S(6)}\n{name}-factor 3 1 5 2 6 => fail\n{name}-factor 3 => fail")
    out(f"factors fail x {lst(a)} => fail\n{name}-factors {E(1)} x {lst((1, 0, 1))} => fail\n{name}-factors {E(1)} x =>")
    out(f"group-commitment 1 {lst(a)} 2 5 => 0\n{name}-group-commitment 0 => fail\n{name}-group-commitment 1 {lst(a)} 1 1 => {E(3)}")
    out(f"challenge fail {E(1)} x => fail\n{name}-challenge {E(1)} fail x => fail")
    out(f"challenge {E(1)} {E(2)} x6d => {S(scalar(b'chal', mul(1) + mul(2) + b'm'))}")
    out(f"nonce 1 fail => fail\n{name}-commit 1 fail x{'00' * 32} => fail\n{name}-commit 1 x{'00' * 32} fail => fail")
    out(f"sign 2 1 {E(1)} 1 1 x {lst(a)} => fail\n{name}-sign 1 1 {E(1)} 1 1 x {lst(a, a)} => fail")
    out(f"verify-share 2 {E(1)} {E(1)} {E(1)} 1 {E(1)} x {lst(a)} => fail\n{name}-aggregate fail x 1 {lst(a)} 1 => fail")
    out(f"aggregate {E(1)} x 0 => fail {S(0)} fail\n{name}-aggregate {E(1)} x 0 2 3 => fail {S(5)} fail")
    out(f"prime-order-sign x 0 1 => fail\n{name}-prime-order-sign x 1 0 => fail")
    out(f"prime-order-sign x6d 2 3 => {E(3)}{S(3 + 2 * scalar(b'chal', mul(3) + mul(2) + b'm'))[1:]}")
    out(f"prime-order-verify x fail 1 {E(1)} => fail\n{name}-prime-order-verify x {E(1)} 1 fail => fail")
    out(f"prime-order-verify x {E(1)}{'ff' * Ns} {E(1)} => fail")
    out(f"keygen 1 1 2 => 1 {S(2)} {E(2)} {E(2)}\n{name}-keygen 2 2 1 1 => 1 {S(2)} 2 {S(3)} {E(1)} {E(1)} {E(1)}")
    out(f"shares {S(1)} {S(-1)} => 1 {n - 1}\n{name}-shares {S(1)} x{'ff' * Ns} => fail")
    out(f"rejection x{'ff' * Ns} {x(n.to_bytes(Ns, order))} {S(5)} {S(6)} => {S(5)}\n{name}-rejection x{'ff' * Ns} fail {S(5)} => fail")
    out(f"rejection {S(7)} => {S(7)}\n{name}-wide fail => fail")
    for b in n.bit_length() - 1, n.bit_length():
        out(f"without-rejection {b} {2**b - 1} => {S(2**b - 1) if (n - 2**b)**2 < 2**b else 'fail'}")
    for _ in range(int(sys.argv[2])):
        m, v, w = rng.randbytes(rng.randrange(70)), rng.choice([n - 1, n, rng.randrange(n), rng.getrandbits(8 * Ns)]), rng.randbytes(l)
        out(f"scalar {x(v.to_bytes(Ns, order))} => {f'{v} {S(v)}' if v < n else 'fail'}")
        out(f"hashes {x(m)} => {' '.join(S(scalar(t, m)) for t in (b'rho', b'chal', b'nonce'))} {x(H(context + b'msg' + m))} {x(H(context + b'com' + m))}")
        out(f"nonce {v % n} {x(w[:32])} => {S(scalar(b'nonce', w[:32] + (v % n).to_bytes(Ns, order)))}")
        out(f"wide {x(w)} => {S(int.from_bytes(w, 'big'))}")
        xs, i = [rng.choice([rng.randrange(1, 6), rng.randrange(1, n)]) for _ in range(rng.randrange(5))], rng.randrange(1, 6)
        i = rng.choice(xs + [i])
        good = i in xs and len(set(xs)) == len(xs)
        out(f"interpolate {i} {' '.join(map(str, xs))} => {S(math.prod(j * pow(j - i, -1, n) for j in xs if j != i)) if good else 'fail'}")
        f = [rng.randrange(n) for _ in range(rng.randrange(len(xs) + 1))]
        at = lambda t: sum(c * t**j for j, c in enumerate(f))
        out(f"evaluate {i} {' '.join(map(str, f))} => {S(at(i))}")
        t = rng.randrange(len(xs) + 2)
        out(f"combine {t} {' '.join(f'{j} {at(j) % n}' for j in xs)} => {S(at(0)) if len(set(xs)) == len(xs) >= t else 'fail'}")
for p, b in (12, 4), (13, 4), (19, 4), (20, 4), (10, 3), (11, 3), (5, 3), (6, 3):
    print(f"close {p} {b} => {int(abs(p - 2**b) < 2**(b / 2))}")
