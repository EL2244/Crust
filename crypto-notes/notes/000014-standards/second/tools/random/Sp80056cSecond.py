#!/usr/bin/env python3
"""Sp80056cSecond.py SEED COUNT: vectors on random inputs from the packages cryptography and PyCryptodome."""
import random, sys
from cryptography.hazmat.primitives import cmac, hashes, hmac
from cryptography.hazmat.primitives.ciphers import algorithms
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash, ConcatKDFHMAC
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives.kdf.kbkdf import KBKDFCMAC, KBKDFHMAC, CounterLocation, Mode
from Crypto.Hash import KMAC128, KMAC256
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
some = lambda lo, hi: rng.randbytes(rng.randint(lo, hi))
HASHES = {"SHA-1": hashes.SHA1, "SHA2-224": hashes.SHA224, "SHA2-256": hashes.SHA256, "SHA2-384": hashes.SHA384,
          "SHA2-512": hashes.SHA512, "SHA2-512/224": hashes.SHA512_224, "SHA2-512/256": hashes.SHA512_256,
          "SHA3-224": hashes.SHA3_224, "SHA3-256": hashes.SHA3_256, "SHA3-384": hashes.SHA3_384, "SHA3-512": hashes.SHA3_512}

def mac(m, data):
    m.update(data)
    return m.finalize()

def cut(K, L):
    """The leftmost L bits, with zeros up to a whole byte."""
    return (int.from_bytes(K) >> 8 * len(K) - L << -L % 8).to_bytes(-(-L // 8))

for _ in range(int(sys.argv[2])):
    Z, T, info, salt, other, L = some(1, 80), some(0, 20), some(0, 40), some(32, 200), some(32, 200), rng.randint(1, 1500)
    n, fits = -(-L // 8), 32 + 8 * len(Z + T + info)
    name = rng.choice(list(HASHES))
    H = HASHES[name]
    one = lambda op, c, d, most, s, L: f"one-step-{op} {c} {d} {most} {x(Z)} {x(T)} {s} {L} {x(info)} =>"
    print(one(name, -1, -1, fits, -1, L), x(cut(ConcatKDFHash(H(), n, info).derive(Z + T), L)))
    print(one(name, -1, -1, fits - 1, -1, L), "fail 3")
    print(one(name, -1, -1, fits, -1, 0), "fail 1")
    print(one(name, -1, -1, fits - 1, -1, 8 * H.digest_size * (2 ** 32 - 1)), "fail 3")
    print(one(name, -1, -1, fits - 1, -1, 8 * H.digest_size * (2 ** 32 - 1) + 1), "fail 2")
    for d, s, key in (-1, x(salt), salt), (-1, -1, b"\0"), (-1, "x", b"\0"), (x(other), -1, other), (x(other), "x", other), (x(other), x(salt), salt):
        K = ConcatKDFHMAC(H(), n, key, info).derive(Z + T) if H.block_size else \
            b"".join(mac(hmac.HMAC(key, H()), i.to_bytes(4) + Z + T + info) for i in range(1, 9))  # The class lacks SHA-3.
        print(one("HMAC-" + name, -1, d, fits, s, L), x(cut(K, L)))
    for size, kmac, zero in ("128", KMAC128, bytes(164)), ("256", KMAC256, bytes(132)):
        c = rng.choice([160, 224, 256, 384, 512])
        for d, s, key in (-1, x(salt), salt), (-1, -1, zero), (x(other), "x", other):
            block = lambda i, h: kmac.new(key=key, data=i.to_bytes(4) + Z + T + info, mac_len=h, custom=b"KDF").digest()
            print(one("KMAC-" + size, c, d, fits, s, L), x(cut(b"".join(block(i, c // 8) for i in range(1, 11)), L)))
            print(one("KMAC-" + size, -1, d, fits, s, 8 * (n + 7)), x(block(1, n + 7)))

    print(f"two-step-HMAC-{name} 2 8 x000401 0 {x(Z)} {x(T)} {x(salt)} {8 * n} x x {x(info)} =>", x(HKDF(H(), n, salt, info).derive(Z + T)))
    print(f"two-step-HMAC-{name} 2 8 x000401 0 {x(Z)} {x(T)} -1 {8 * n} x x {x(info)} =>", x(HKDF(H(), n, None, info).derive(Z + T)))
    size, asked = rng.choice([16, 24, 32]), [(rng.randint(1, 100), some(0, 9), some(0, 9) + bytes([i])) for i in range(rng.randint(1, 4))]
    text = lambda asked: " ".join(f"{8 * n} x {x(label)} {x(context)}" for n, label, context in asked)
    for op, s, K, kdf, prf in (
            ("HMAC-" + name, x(salt), mac(hmac.HMAC(salt, H()), Z + T), KBKDFHMAC, H()),
            (f"CMAC-AES{8 * size}", x(salt[:size]), mac(cmac.CMAC(algorithms.AES(salt[:size])), Z + T), KBKDFCMAC, algorithms.AES),
            (f"CMAC-AES{8 * size}", -1, mac(cmac.CMAC(algorithms.AES(bytes(size))), Z + T), KBKDFCMAC, algorithms.AES)):
        head = f"two-step-{op} 1 16 x000102030405 16 {x(Z)} {x(T)} {s}"
        print(head, text(asked), "=>", *(x(kdf(prf, Mode.CounterMode, n, 2, 2, CounterLocation.BeforeFixed, label, context, None)
                                           .derive(K)) for n, label, context in asked))
        print(head, text(asked + asked[:1]), "=> fail")
        print(head, text(asked + [(8192, b"", b"")]), "=> fail 13")
    print(f"two-step-CMAC-AES{8 * size} 1 16 x000102030405 16 {x(Z)} {x(T)} {x(salt[:size - 1])} {text(asked)} => fail 4")
    print(f"two-step-HMAC-{name} 1 1 x0001 0 {x(Z)} {x(T)} -1 {8 * H.digest_size + 1} x x x => fail 11")
    print(f"bits {x(Z)} => b{int.from_bytes(Z):0{8 * len(Z)}b}")
