#!/usr/bin/env python3
"""Pkix.py SEED COUNT: keys and certificates of several algorithms from the package cryptography, taken apart by PyCryptodome."""
import datetime, random, sys
from cryptography import x509
from Crypto.Util import asn1
from cryptography.hazmat.primitives.asymmetric import ec, ed448
from cryptography.hazmat.primitives.hashes import SHA256
from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat, PublicFormat
rng = random.Random(int(sys.argv[1]))
private = lambda k: k.private_bytes(Encoding.DER, PrivateFormat.PKCS8, NoEncryption())
public = lambda k: k.public_key().public_bytes(Encoding.DER, PublicFormat.SubjectPublicKeyInfo)

def certificate(key, hash=None):
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, "a" * rng.randrange(1, 60))])
    day = datetime.datetime(rng.randrange(2000, 2090), 1, 1)
    return (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(key.public_key())
            .serial_number(rng.randrange(1, 2 ** 99)).not_valid_before(day).not_valid_after(day).sign(key, hash))

bits = lambda x: "b" + "".join(f"{c:08b}" for c in x)
parts = lambda x: asn1.DerSequence().decode(x)
for _ in range(int(sys.argv[2])):
    curve = rng.choice([ec.SECP256R1, ec.SECP384R1, ec.SECP521R1, ec.SECP256K1])()
    for key, hash in ((ec.derive_private_key(rng.getrandbits(200) + 1, curve), SHA256()),
                      (ed448.Ed448PrivateKey.from_private_bytes(rng.randbytes(57)), None)):
        a, b = parts(public(key))
        print(f"spki x{public(key).hex()} => x{a.hex()} {bits(asn1.DerBitString().decode(b).value)}")
        _, a, b = parts(private(key))
        print(f"one-asymmetric-key x{private(key).hex()} => x{a.hex()} x{asn1.DerOctetString().decode(b).payload.hex()} 0 0")
        c = certificate(key, hash)
        x = c.public_bytes(Encoding.DER)
        print(f"signed x{x.hex()} => x{c.tbs_certificate_bytes.hex()} x{parts(x)[1].hex()} {bits(c.signature)}")
