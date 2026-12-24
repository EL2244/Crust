#!/usr/bin/env python3
"""Rfc9497.py SEED COUNT: scalars, strings and hashes from Python, points from OpenSSL, and refusals. Whole runs of
the protocols are compared with another implementation in vectors/Rfc9497."""
import hashlib, random, sys
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
prefixed = lambda s: len(s).to_bytes(2, "big") + s

def xmd(H):
    def expand(m, dst, n):
        dst += bytes([len(dst)])
        b0 = H(bytes(H().block_size) + m + n.to_bytes(2, "big") + b"\0" + dst).digest()
        b = [H(b0 + b"\1" + dst).digest()]
        while len(b) * len(b0) < n:
            b.append(H(bytes(u ^ v for u, v in zip(b0, b[-1])) + bytes([len(b) + 1]) + dst).digest())
        return b"".join(b)[:n]
    return expand, lambda m: H(m).digest()

xof = (lambda m, dst, n: hashlib.shake_256(m + n.to_bytes(2, "big") + dst + bytes([len(dst)])).digest(n),
       lambda m: hashlib.shake_256(m).digest(64))

def weierstrass(curve):
    return curve.group_order, lambda k: ec.derive_private_key(k, curve()).public_key().public_bytes(
        Encoding.X962, PublicFormat.CompressedPoint)

# The identity and the generator, from RFC 9496, A.1 and B.1.
ristretto = 2**252 + 0x14def9dea2f79cd65812631a5cf5d3ed, lambda k: [bytes(32), bytes.fromhex(
    "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76")][k]
decaf = 2**446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d, lambda k: [bytes(56), b"\x66" * 28 + b"\x33" * 28][k]
SUITES = [  # name, hash, order, multiples of the generator, byte order, L, expand_message, Hash
    ("ristretto255", "SHA512", *ristretto, "little", 64, *xmd(hashlib.sha512)),
    ("decaf448", "SHAKE256", *decaf, "little", 64, *xof),
    ("P256", "SHA256", *weierstrass(ec.SECP256R1), "big", 48, *xmd(hashlib.sha256)),
    ("P384", "SHA384", *weierstrass(ec.SECP384R1), "big", 72, *xmd(hashlib.sha384)),
    ("P521", "SHA512", *weierstrass(ec.SECP521R1), "big", 98, *xmd(hashlib.sha512))]

for n in 0, 65534, 65535, 65536:
    print(f"length {n} => {int(n <= 65535)} {int(n <= 65535)} {int(n < 65535)}")
for p, b in (12, 4), (13, 4), (19, 4), (20, 4), (10, 3), (11, 3), (5, 3), (6, 3):
    print(f"close {p} {b} => {int(abs(p - 2**b) < 2**(b / 2))}")
for name, h, n, mul, order, L, expand, H in SUITES:
    identifier, Ns, G = f"{name}-{h}".encode(), -(-n.bit_length() // 8), x(mul(1))
    S, out = lambda v: x((v % n).to_bytes(Ns, order)), lambda s: print(f"{name}-{s}")
    context = lambda mode: b"OPRFV1-" + bytes([mode]) + b"-" + identifier
    scalar = lambda m, dst: int.from_bytes(expand(m, dst, L), order) % n
    l, nist, big = -(-3 * n.bit_length() // 16), order == "big", "x" + "ff" * Ns
    print(f"context {Ns} {x(identifier)} => {x(context(Ns))}")
    out(f"sizes => {x(identifier)} {n} {len(mul(1))} {Ns} {len(H(b''))} {l}")
    out(f"setup 5 {G} => {x(context(0))} " + " ".join(f"{x(context(i))} {S(5)}" for i in range(3))
        + f" {x(context(1))} {G} {x(context(2))} {G}")
    out(f"GenerateKeyPair 1 => {S(1)} {G}\n{name}-element {G} => {G}")
    out(f"proof {S(1)}{S(-1)[1:]} => 1 {n - 1} {S(1)}{S(-1)[1:]}")
    out(f"proof {big}{S(1)[1:]} => fail\n{name}-proof {S(1)}{big[1:]} => fail")
    # Tags of more than 255 bytes, and a context string whose length does not fit.
    out(f"HashToGroup x{'00' * 244} x => fail\n{name}-HashToScalar x{'00' * 243} x => fail")
    out(f"HashToScalar x{'00' * 242} x => {S(scalar(b'', b'HashToScalar-' + bytes(242)))}")
    for c in 243, 65531:
        c = "x" + "00" * c
        out(f"composites {c} 1 {G} {G} {G} => fail fail\n{name}-GenerateProof {c} 1 {G} {G} 1 {G} {G} => fail")
        out(f"VerifyProof {c} {G} {G} {S(1)}{S(1)[1:]} {G} {G} => fail\n{name}-DeriveKeyPair {c} x{'00' * 32} x => fail")
        out(f"Blind {c}00 x 1 => fail\n{name}-Evaluate {c}00 1 x => fail")
    # The identity has an encoding of Ne bytes in two of the groups only.
    final = lambda m, k: "fail" if nist and not k else x(H(prefixed(m) + prefixed(mul(k)) + b"Finalize"))
    out(f"OPRF-Finalize x6d 2 0 => {final(b'm', 0)}\n{name}-Evaluate 0 0 x6d => {final(b'm', 0)}")
    out(f"OPRF-Finalize x{'6d' * 65535} 1 {G} => {final(b'm' * 65535, 1)}")
    if nist:
        out(f"element x04{G[3:]} => fail\n{name}-element x02{'ff' * Ns} => fail")
        for B, C, D in (0, G, G), (G, 0, G), (G, G, 0):
            out(f"composites 1 1 {B} {C} {D} => fail fail")
        out(f"GenerateProof 1 0 {G} {G} 1 {G} {G} => fail\n{name}-GenerateProof 1 1 0 {G} 1 {G} {G} => fail")
        out(f"VerifyProof 1 0 {G} {S(0)}{S(1)[1:]} {G} {G} => fail\n{name}-VerifyProof 1 {x(mul(2))} {G} {S(1)}{S(-1)[1:]} {G} {G} => fail")
    out(f"rejection {big} {x(n.to_bytes(Ns, order))} {S(0)} {S(5)} {S(6)} => {S(5)}\n{name}-rejection {big} fail {S(5)} => fail")
    out(f"rejection {S(0)} fail {S(5)} => fail\n{name}-rejection {S(7)} => {S(7)}\n{name}-extra fail => fail fail")
    for b in n.bit_length() - 1, n.bit_length():
        out(f"without-rejection {b} {2**b - 1} => {S(2**b - 1) if (n - 2**b)**2 < 2**b else 'fail'}")
    for w in 0, n - 2, n - 1, n:
        out(f"extra {x(w.to_bytes(l, 'big'))} => {S(w)} {S(w % (n - 1) + 1)}")
    for i in range(int(sys.argv[2])):
        m, v, w = rng.randbytes(rng.randrange(70)), rng.choice([n - 1, n, rng.randrange(n), rng.getrandbits(8 * Ns)]), rng.getrandbits(8 * l)
        out(f"scalar {x(v.to_bytes(Ns, order))} => {f'{v} {S(v)}' if v < n else 'fail'}")
        out(f"inverse {w % n} => {S(pow(w, -1, n))}\n{name}-Hash {x(m)} => {x(H(m))}")
        out(f"HashToScalar {i} {x(m)} => {S(scalar(m, b'HashToScalar-' + context(i)))}")
        out(f"HashToScalar {i} {x(m)} {x(m[:9])} => {S(scalar(m, m[:9]))}")
        out(f"extra {x(w.to_bytes(l, 'big'))} => {S(w)} {S(w % (n - 1) + 1)}")
        if nist and i < 2:
            out(f"GenerateKeyPair {w % n} => {S(w)} {x(mul(w % n))}")
