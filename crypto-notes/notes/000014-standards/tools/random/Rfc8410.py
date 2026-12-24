#!/usr/bin/env python3
"""Rfc8410.py SEED COUNT: keys and certificates from the package cryptography."""
import datetime, random, sys
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import ed448, ed25519, x448, x25519
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
private = lambda k: k.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
public = lambda k: k.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)

def certificate(key, hash=None):
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, "a" * rng.randrange(1, 60))])
    day = datetime.datetime(rng.randrange(2000, 2090), 1, 1)
    return (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(key.public_key())
            .serial_number(rng.randrange(1, 2 ** 99)).not_valid_before(day).not_valid_after(day).sign(key, hash))

for _ in range(int(sys.argv[2])):
    for kind, size in ((x25519.X25519PrivateKey, 32), (x448.X448PrivateKey, 56), (ed25519.Ed25519PrivateKey, 32),
                       (ed448.Ed448PrivateKey, 57)):
        key = kind.from_private_bytes(rng.randbytes(size))
        print(f"key-pair x{private(key).hex()} => x{public(key).hex()} 1")
        if hasattr(key, "sign"):
            c = certificate(key)
            x = c.public_bytes(Encoding.DER).hex()
            print(f"sign x{private(key).hex()} x{c.tbs_certificate_bytes.hex()} => x{x}\nverify x{public(key).hex()} x{x} => 1 1")
