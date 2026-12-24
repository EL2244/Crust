#!/usr/bin/env python3
"""Rfc10024Second.py SEED COUNT: the client's side on random inputs (Python's Mersenne Twister), with ML-KEM and ECDH
from the package cryptography, which draws the randomness of encapsulation itself."""
import random, sys
from tls_second import *
from cryptography.hazmat.primitives.asymmetric import mlkem
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
rng = random.Random(int(sys.argv[1]))

for _ in range(int(sys.argv[2]) // 4 + 1):
    for name, KEM, code in (("X25519MLKEM768", mlkem.MLKEM768PrivateKey, None),
                            ("SecP256r1MLKEM768", mlkem.MLKEM768PrivateKey, 0x17),
                            ("SecP384r1MLKEM1024", mlkem.MLKEM1024PrivateKey, 0x18)):
        seed, d, e = rng.randbytes(64), rng.randbytes(32), rng.randbytes(32)
        key = KEM.from_seed_bytes(seed)
        K, c = key.public_key().encapsulate()
        if code:
            u, v = (ec.derive_private_key(int.from_bytes(k[1:]), CURVES[code]) for k in (d, e))
            d, U, V, Z = d[1:], point(u.public_key()), point(v.public_key()), u.exchange(ec.ECDH(), v.public_key())
            join, bad = (lambda kem, dh: dh + kem), V[:-1] + bytes([V[-1] ^ 1])
        else:
            u, v = map(X25519PrivateKey.from_private_bytes, (d, e))
            U, V, Z = u.public_key().public_bytes_raw(), v.public_key().public_bytes_raw(), u.exchange(v.public_key())
            join, bad = (lambda kem, dh: kem + dh), bytes(32)
        ek = key.public_key().public_bytes_raw()
        for answer, result in (join(c, V), x(join(K, Z))), (join(c, bad), "fail 47"), (join(c, V)[1:], "fail 47"):
            out(name + ".client", x(seed), x(d), x(answer), "=>", x(join(ek, U)), result)
        out(name + ".answer", x(join(ek, bad)), x(e), x(d), "=> fail 47")
        out(name + ".answer", x(join(ek, V) + b"\0"), x(e), x(d), "=> fail 47")
        out(name + ".answer", x(join(ek, V)), "fail", x(d), "=> fail 80")
        out(name + ".offer fail", x(e), x(d), "=> fail")
        out(name + ".finish", x(bytes(2 * len(ek) + 32)), x(d), x(join(c, V)), "=> fail 80")
        out(name + ".finish", x(bytes(2 * len(ek) + 32)), x(d), x(join(c, bad)), "=> fail 47 80")
