#!/usr/bin/env python3
"""Rfc8410Second.py SEED COUNT: vectors on random inputs from the package cryptography."""
import datetime, random, sys
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import ed448, ed25519, x448, x25519
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()

def certificate(key, subject):
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, rng.randbytes(rng.randrange(1, 30)).hex())])
    day = datetime.datetime(2030, 1, 1)
    return (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(subject).serial_number(rng.getrandbits(100) + 1)
            .not_valid_before(day).not_valid_after(day).sign(key, None))

spki = lambda key: key.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)
pkcs8 = lambda key: key.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
for _ in range(int(sys.argv[2])):
    i, kind, n = rng.choice([(0, x25519.X25519PrivateKey, 32), (1, x448.X448PrivateKey, 56), (2, ed25519.Ed25519PrivateKey, 32),
                             (3, ed448.Ed448PrivateKey, 57)])
    k = rng.randbytes(n)
    key = kind.from_private_bytes(k)
    print(f"private {i} {x(k)} fail fail => {x(pkcs8(key))}\nacceptPrivate 0 {x(pkcs8(key))} => {i} {x(k)} fail fail")
    print(f"acceptPublic {x(spki(key))} => {i} {x(key.public_key().public_bytes_raw())}")
    if i > 1:
        c = certificate(key, key.public_key())
        print(f"issue {i} {x(k)} {x(c.tbs_certificate_bytes)} => {x(c.public_bytes(Encoding.DER))}")
        print(f"issuedBy {x(spki(key))} {x(c.public_bytes(Encoding.DER))} => 1 1")
