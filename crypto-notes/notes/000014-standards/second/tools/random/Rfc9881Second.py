#!/usr/bin/env python3
"""Rfc9881Second.py SEED COUNT: vectors on random inputs from the package cryptography."""
import datetime, hashlib, random, sys
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import mldsa
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
digest = lambda s: x(hashlib.shake_256(s).digest(32))

def certificate(key, subject):
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, rng.randbytes(rng.randrange(1, 30)).hex())])
    day = datetime.datetime(2030, 1, 1)
    return (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(subject).serial_number(rng.getrandbits(100) + 1)
            .not_valid_before(day).not_valid_after(day).sign(key, None))

spki = lambda key: key.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)
pkcs8 = lambda key: key.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
for _ in range(int(sys.argv[2]) // 4):
    i = rng.randrange(3)
    seed = rng.randbytes(32)
    key = [mldsa.MLDSA44PrivateKey, mldsa.MLDSA65PrivateKey, mldsa.MLDSA87PrivateKey][i].from_seed_bytes(seed)
    pk = key.public_key().public_bytes_raw()
    print(f"private {i} {x(seed)} fail fail => {x(pkcs8(key))}\naccept 1 {x(pkcs8(key))} => {i} {digest(pk)}")
    print(f"public {i} {x(pk)} => {x(spki(key))}")
    print(f"issuedBy {x(spki(key))} {x(certificate(key, key.public_key()).public_bytes(Encoding.DER))} => 1")
