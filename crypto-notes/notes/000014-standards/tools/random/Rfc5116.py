#!/usr/bin/env python3
"""Rfc5116.py SEED COUNT: vectors on random inputs from the package cryptography."""
import random, sys
from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))

for _ in range(int(sys.argv[2])):
    for id, size, mode in (1, 16, AESGCM), (2, 32, AESGCM), (3, 16, AESCCM), (4, 32, AESCCM):
        k, n = rng.randbytes(size), rng.randbytes(12)
        p, a = (rng.randbytes(rng.choice([0, 1, 15, 16, 17, rng.randrange(70)])) for _ in "pa")
        c = mode(k).encrypt(n, p, a)
        print(f"aead-encrypt {id} {x(k)} {x(n)} {x(p)} {x(a)} => {x(c)}\naead-decrypt {id} {x(k)} {x(n)} {x(a)} {x(c)} => {x(p)}")
        for N, A, C in (flip(n), a, c), (n, a + b"0", c), (n, a, flip(c)), (n, a, c[1:]), (n, a, c[:15]), (n, a, b""):
            print(f"aead-decrypt {id} {x(k)} {x(N)} {x(A)} {x(C)} => fail")
        # Both modes accept these nonces, and the algorithms do not.
        for n in n[1:], n + b"0":
            print(f"aead-encrypt {id} {x(k)} {x(n)} {x(p)} {x(a)} => fail")
            print(f"aead-decrypt {id} {x(k)} {x(n)} {x(a)} {x(mode(k).encrypt(n, p, a))} => fail")
        spi, number, salt, iv, *plain = (rng.randbytes(j) for j in (4, 4, 4, 8, rng.randrange(40), 3, 2, 1, 1))
        packet = spi + number + iv + mode(k).encrypt(salt + iv, b"".join(plain), spi + number)
        for s, result in (salt, x(packet)), (salt[1:], "fail"):
            print(f"aead-esp {id}", *map(x, (k, spi, number, s, iv, *plain)), "=>", result)
    k, n = rng.randbytes(24), rng.randbytes(13)
    print(f"aead-gcm-192 {x(k)} {x(n)} {x(p)} {x(a)} => fail\naead-ccm-192-8-2 {x(k)} {x(n[1:])} {x(p)} {x(a)} => fail")
    print(f"aead-gcm-192 {x(k)} {x(n[1:])} {x(p)} {x(a)} => {x(AESGCM(k).encrypt(n[1:], p, a))} {x(p)}")
    print(f"aead-ccm-192-8-2 {x(k)} {x(n)} {x(p)} {x(a)} => {x(AESCCM(k, 8).encrypt(n, p, a))} {x(p)}")
    C, f, g = rng.randrange(9), rng.randbytes(rng.randrange(5)), rng.randbytes(rng.randrange(5))
    i = rng.getrandbits(8 * C)
    print(f"aead-nonce {x(f)} {C} {i} => {x(f + i.to_bytes(C))}")
    print(f"aead-implicit {x(f)} {x(g)} {C} {i} => {x(g + i.to_bytes(C))} {x(f + g + i.to_bytes(C))}")
