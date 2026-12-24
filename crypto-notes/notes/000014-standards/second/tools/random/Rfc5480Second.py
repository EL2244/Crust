#!/usr/bin/env python3
"""Rfc5480Second.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome."""
import random, sys
from Crypto.PublicKey import ECC
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import ec, rsa
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
for _ in range(int(sys.argv[2])):
    i, curve, name = rng.choice([(0, ec.SECP192R1, "p192"), (3, ec.SECP224R1, "p224"), (6, ec.SECP256R1, "p256"),
                                 (9, ec.SECP384R1, "p384"), (12, ec.SECP521R1, "p521")])
    d = rng.randrange(1, 2**190)
    key = ec.derive_private_key(d, curve()).public_key()
    Q = key.public_numbers()
    for z, e in enumerate([key.public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo),
                           ECC.construct(curve=name, d=d).public_key().export_key(format="DER", compress=True)]):
        print(f"ofPoint 0 {i} {z} {Q.x} {Q.y} => {x(e)}\naccept {rng.randrange(2)} {x(e)} => 0 {i} {Q.x} {Q.y}")
    r, s = (rng.getrandbits(rng.choice([1, 255, 256, 521])) for _ in "rs")
    print(f"signature {r} {s} => {x(encode_dss_signature(r, s))}")
    n = rng.getrandbits(1024) | 1 << 1023 | 1
    print(f"rsa {n} 65537 => {x(rsa.RSAPublicNumbers(65537, n).public_key().public_bytes(Encoding.DER, PublicFormat.PKCS1))}")
    u = rng.getrandbits(9) | 16
    print(f"keyUsage {u} => {x(x509.KeyUsage(*(bool(u >> b & 1) for b in range(9))).public_bytes())}")
