#!/usr/bin/env python3
"""Rfc9881.py SEED COUNT: keys, certificates and values of mu from the package cryptography."""
import datetime, random, sys
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import mldsa
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
private = lambda k: k.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
public = lambda k: k.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)

def certificate(key, hash=None):
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, "a" * rng.randrange(1, 60))])
    day = datetime.datetime(rng.randrange(2000, 2090), 1, 1)
    return (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(key.public_key())
            .serial_number(rng.randrange(1, 2 ** 99)).not_valid_before(day).not_valid_after(day).sign(key, hash))

for _ in range(int(sys.argv[2]) // 4):
    for kind in mldsa.MLDSA44PrivateKey, mldsa.MLDSA65PrivateKey, mldsa.MLDSA87PrivateKey:
        key = kind.from_seed_bytes(rng.randbytes(32))
        print(f"key-pair x{private(key).hex()} => 1 x{public(key).hex()}")
        print(f"verify x{public(key).hex()} x{certificate(key).public_bytes(Encoding.DER).hex()} => 1")
        M, ctx = rng.randbytes(rng.randrange(200)), rng.randbytes(rng.choice([0, 1, 255, rng.randrange(256)]))
        for more in [], [ctx]:
            mu = mldsa.MLDSAMuHasher(key.public_key(), *more)
            mu.update(M)
            print(f"compute-mu x{public(key).hex()} x{M.hex()}", *("x" + c.hex() for c in more), f"=> x{mu.finalize().hex()}")
