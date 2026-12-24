#!/usr/bin/env python3
"""Rfc9578.py SEED COUNT: structures from Python, signatures and DER from PyCryptodome, a point from OpenSSL, and
each refusal. Tokens of type 0x0001 are compared with another implementation in vectors/Rfc9578."""
import base64, hashlib, math, random, sys
from Crypto.Hash import SHA384
from Crypto.PublicKey import RSA
from Crypto.Signature import pss
from Crypto.Util.asn1 import DerBitString, DerInteger, DerNull, DerObjectId, DerSequence
from Crypto.Util.number import getPrime
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda *s: "x" + b"".join(s).hex()
sha256, sha384 = (lambda m: hashlib.sha256(m).digest()), (lambda m: hashlib.sha384(m).digest())

print("types => 1 48 32 2 256 32")
for _ in range(int(sys.argv[2])):
    v, Nk, Nid = rng.choice([1, 2, 0x0102]), rng.randrange(4), rng.randrange(4)
    t, T = v.to_bytes(2, "big"), f"{v} {Nk} {Nid}"
    # A structure, and the same with another type, a byte more and a byte less.
    def show(op, body, result):
        print(f"{op(t + body)} => {result}")
        for X in bytes([t[0] ^ 1, t[1]]) + body, bytes([t[0], t[1] ^ 1]) + body, t + body + b"\0", t + body[:-1]:
            print(f"{op(X)} => fail")
    a, b, c = (rng.randbytes(rng.choice(n)) for n in ([0, 1, 9, 300], [0, 1, 31, 32, 32, 33], [0, 1, 300]))
    body = len(a).to_bytes(2, "big") + a + bytes([len(b)]) + b + len(c).to_bytes(2, "big") + c
    show(lambda X: f"TokenChallenge {x(X)} {T}", body, f"{x(a)} {x(b)} {x(c)} {x(t, body)}" if a and len(b) in (0, 32) else "fail")
    f = [rng.randbytes(n) for n in (32, 32, Nid, Nk)]
    show(lambda X: f"Token {x(X)} {T}", b"".join(f), f"{' '.join(map(x, f))} {x(t, *f[:3])} {x(t, *f)}")
    show(lambda X: f"TokenRequest {x(X)} {Nid} {T}", f[0][:1] + f[2], f"{f[0][0]} {x(f[2])} {x(t, f[0][:1], f[2])}")
    for X in t, t + a, t[:1], a + t, t[::-1]:
        print(f"Matches {x(X)} {T} => {int(X[:2] == t)}")
    ids = [rng.randbytes(31) + bytes([rng.randrange(6)]) for _ in range(rng.randrange(5))]
    print(f"NoCollision {' '.join(map(x, ids))} => {int(len({i[31] for i in ids}) == len(ids))}")
    print(f"token-key {x(c + b)} => {x(base64.urlsafe_b64encode(c + b))}")
    keys, now = [(rng.choice([v, v, 3]), rng.randbytes(2), rng.choice([None, 4, 5, 6])) for _ in range(rng.randrange(5))], 5
    first = next((x(k) for u, k, s in keys if u == v and (s is None or s <= now)), "fail")
    print(f"preferredKey {v} {now} {' '.join(f'{u} {x(k)} {s or 'fail'}' for u, k, s in keys)} => {first}")
for a, c in (65535, 0), (1, 65535):
    X = x(b"\0\1", a.to_bytes(2, "big"), bytes(a), b"\0", c.to_bytes(2, "big"), bytes(c))
    print(f"TokenChallenge {X} 1 0 0 => {x(bytes(a))} x {x(bytes(c))} {X}")
for now, key in (1686913810, "x02"), (1686913812, "x01"):
    print(f"preferredKey 2 {now} 2 x01 1686913811 2 x02 fail => {key}")

seed, dst = rng.randbytes(48), b"DeriveKeyPairOPRFV1-\1-P384-SHA384\x21"
b0 = sha384(bytes(128) + seed + b"\0\x0bPrivacyPass\0" + b"\0\x48\0" + dst)
b1 = sha384(b0 + b"\1" + dst)
sk = int.from_bytes((b1 + sha384(bytes(u ^ v for u, v in zip(b0, b1)) + b"\2" + dst))[:72], "big") % ec.SECP384R1.group_order
pk = ec.derive_private_key(sk, ec.SECP384R1()).public_key().public_bytes(Encoding.X962, PublicFormat.CompressedPoint)
print(f"VOPRF-generateKeys {x(seed)} => {x(sk.to_bytes(48, 'big'))} {x(pk)}\nVOPRF-generateKeys fail => fail")

def spki(n, e, oid="1.2.840.113549.1.1.10", h="2.16.840.1.101.3.4.2.2", g="2.16.840.1.101.3.4.2.2", null=(0, 0), salt=48, more=b""):
    tag = lambda i, v: bytes([0xa0 + i, len(v.encode())]) + v.encode()
    params = DerSequence([tag(0, DerSequence([DerObjectId(h)] + [DerNull()] * null[0])),
        tag(1, DerSequence([DerObjectId("1.2.840.113549.1.1.8"), DerSequence([DerObjectId(g)] + [DerNull()] * null[1])])),
        tag(2, DerInteger(salt))])
    return DerSequence([DerSequence([DerObjectId(oid), params]), DerBitString(DerSequence([n, e]).encode() + more)]).encode()

def key():
    while True:
        p, q = getPrime(1024, rng.randbytes), getPrime(1024, rng.randbytes)
        if (p * q).bit_length() == 2048 and math.gcd(65537, (p - 1) * (q - 1)) == 1:
            return p * q, 65537, pow(65537, -1, math.lcm(p - 1, q - 1)), p

n, e, d, p = key()
good, sha256_oid = spki(n, e), "2.16.840.1.101.3.4.2.1"
for a, b in (0, 0), (0, 1), (1, 0), (1, 1):
    X = spki(n, e, null=(a, b))
    print(f"BlindRSA-key {x(X)} => {n} {e} {a} {b}\nBlindRSA-key {n} {e} {a} {b} => {x(X)} {x(sha256(X))}")
print(f"BlindRSA-key {n >> 1} {e} 0 0 => fail\nBlindRSA-key {n << 1} {e} 0 0 => fail")
# The last has a bit string with an unused bit.
for X in (spki(n >> 1, e), spki(n << 1, e), spki(n, e, oid="1.2.840.113549.1.1.1"), spki(n, e, h=sha256_oid), spki(n, e, g=sha256_oid),
          spki(n, e, null=(2, 0)), spki(n, e, null=(0, 2)), spki(n, e, salt=0), spki(n, e, more=b"\0"), good + b"\0",
          (lambda s: s[:71] + b"\1" + s[72:])(spki(n, e, more=b"\0"))):
    print(f"BlindRSA-key {x(X)} => fail")
# Other exponents give a key with another truncated identifier and one with the same.
ids = {f: sha256(spki(n, f))[31] for f in range(3, 9999, 2)}
other, twin = (next(f for f in ids if (ids[f] == sha256(good)[31]) == same) for same in (False, True))
o = lambda v: v.to_bytes(256, "big")
for name, sLen in ("PSS", 48), ("PSSZERO", 0):
    challenge, nonce, salt, r = rng.randbytes(rng.randrange(60)), rng.randbytes(32), rng.randbytes(sLen), rng.randrange(1, n)
    M = b"\0\2" + nonce + sha256(challenge) + sha256(good)
    sig = pss.new(RSA.construct((n, e, d)), rand_func=lambda _: salt, salt_bytes=sLen).sign(SHA384.new(M))
    s, inv, head = int.from_bytes(sig, "big"), pow(r, -1, n), b"\0\2" + M[-1:]
    z, blind_sig = o(pow(s * r, e, n)), o(s * r % n)
    for a, b, c, want in ((x(nonce), x(salt), r, f"{x(head, z)} {x(M)} {inv}"), ("fail", x(salt), r, "fail"),
                          (x(nonce), "fail", r, "fail"), (x(nonce), x(salt), p, "fail")):
        print(f"BlindRSA-request-{name} {n} {e} {x(challenge)} {a} {b} {c} => {want}")
    print(f"BlindRSA-respond {x(head, z)} {n} {other} 1 {n} {e} {d} {n} {twin} 1 => {x(blind_sig)}")
    print(f"BlindRSA-respond {x(head, z)} {n} {twin} {d} {n} {e} {d} => fail\nBlindRSA-respond {x(head, z)} {n} {other} {d} => fail")
    for X in b"\0\1" + head[2:] + z, head + z + b"\0", head + z[1:], head + o(n):
        print(f"BlindRSA-respond {x(X)} {n} {e} {d} => fail")
    for X, want in (blind_sig, x(M, sig)), (blind_sig + b"\0", "fail"), (z, "fail"):
        print(f"BlindRSA-finalize-{name} {n} {e} {x(M)} {inv} {x(X)} => {want}")
    for j in None, 2, 34, 66, 98, 353:
        token = bytearray(M + sig)
        if j:
            token[j] ^= 1
        print(f"BlindRSA-verify {n} {e} {x(token)} => {int(sLen == 48 and not j)}")
