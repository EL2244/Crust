#!/usr/bin/env python3
"""Rfc9935Second.py SEED COUNT: vectors on random inputs from the package cryptography."""
import hashlib, random, sys
from cryptography.hazmat.primitives.asymmetric import mlkem
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
digest = lambda s: x(hashlib.shake_256(s).digest(32))
spki = lambda key: key.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)
pkcs8 = lambda key: key.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
for _ in range(int(sys.argv[2]) // 2):
    i = rng.randrange(1, 3)
    seed = rng.randbytes(64)
    key = [None, mlkem.MLKEM768PrivateKey, mlkem.MLKEM1024PrivateKey][i].from_seed_bytes(seed)
    ek = key.public_key().public_bytes_raw()
    print(f"private {i} {x(seed)} fail fail => {x(pkcs8(key))}\naccept 1 {x(pkcs8(key))} {x(rng.randbytes(32))} => {i} {digest(ek)}")
    print(f"public {i} {x(ek)} => {x(spki(key))}")
