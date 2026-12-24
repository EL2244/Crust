#!/usr/bin/env python3
"""Rfc5480.py SEED COUNT: keys and signature values from the package cryptography."""
import random, sys
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
private = lambda k: k.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
public = lambda k: k.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)

for _ in range(int(sys.argv[2])):
    curve = rng.choice([ec.SECP192R1, ec.SECP224R1, ec.SECP256R1, ec.SECP384R1, ec.SECP521R1])()
    key = ec.derive_private_key(rng.getrandbits(190) + 1, curve)
    Q = key.public_key().public_numbers()
    print(f"point x{public(key).hex()} => {curve.group_order} {Q.x} {Q.y}")
    r, s = rng.getrandbits(rng.randrange(1, 600)), rng.getrandbits(rng.randrange(1, 600))
    print(f"sig-value x{encode_dss_signature(r, s).hex()} => {r} {s}")
