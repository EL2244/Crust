#!/usr/bin/env python3
"""Rfc9935.py SEED COUNT: keys from the package cryptography."""
import random, sys
from cryptography.hazmat.primitives.asymmetric import mlkem
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
private = lambda k: k.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
public = lambda k: k.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)

for _ in range(int(sys.argv[2]) // 2):
    for kind in mlkem.MLKEM768PrivateKey, mlkem.MLKEM1024PrivateKey:
        key = kind.from_seed_bytes(rng.randbytes(64))
        print(f"key-pair x{private(key).hex()} => x{public(key).hex()}")
