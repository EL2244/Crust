#!/usr/bin/env python3
"""Rfc8439.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome."""
import random, sys
from Crypto.Cipher import ChaCha20 as Original
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.poly1305 import Poly1305
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
size = lambda b: rng.choice([0, 1, b - 1, b, b + 1, 2 * b, rng.randrange(5 * b)])
chacha = lambda k, c, n, p: Cipher(algorithms.ChaCha20(k, c.to_bytes(4, "little") + n), None).encryptor().update(p)

for _ in range(int(sys.argv[2])):
    k, n, p = rng.randbytes(32), rng.randbytes(12), rng.randbytes(size(64))
    # The last choice of the counter is the largest for which the message fits.
    blocks = -(-len(p) // 64)
    c = rng.choice([0, 1, rng.randrange(2**32 - 5), 2**32 - max(blocks, 1)])
    print(f"chacha-block {x(k)} {c} {x(n)} => {x(chacha(k, c, n, bytes(64)))}")
    print(f"chacha-keystream {x(k)} {c} {x(n)} {blocks} => {x(chacha(k, c, n, bytes(64 * blocks)))}")
    print(f"chacha20 {x(k)} {c} {x(n)} {x(p)} => {x(chacha(k, c, n, p))}")
    print(f"poly1305-key-gen {x(k)} {x(n)} => {x(chacha(k, 0, n, bytes(32)))}")
    m = rng.choice([rng.randbytes(size(16)), b"\xff" * size(16)])
    for key in k, b"\xff" * 32:
        print(f"poly1305 {x(key)} {x(m)} => {x(Poly1305.generate_tag(key, m))}")
    a = rng.randbytes(size(16))
    C, i = ChaCha20Poly1305(k).encrypt(n, p, a), rng.randrange(13)
    print(f"aead-encrypt 29 {x(k)} {x(n)} {x(p)} {x(a)} => {x(C)}\naead-decrypt 29 {x(k)} {x(n)} {x(a)} {x(C)} => {x(p)}")
    print(f"chacha20-aead-encrypt {x(a)} {x(k)} {x(n[i:])} {x(n[:i])} {x(p)} => {x(C[:-16])} {x(C[-16:])}")
    for N, A, D in (flip(n), a, C), (n, a + b"\0", C), (n, a, flip(C)), (n, a, C[1:]), (n, a, C[:15]), (n, a, b""):
        print(f"aead-decrypt 29 {x(k)} {x(N)} {x(A)} {x(D)} => fail")
    c, original = rng.getrandbits(64), Original.new(key=k, nonce=n[:8])
    original.seek(64 * c)
    print(f"chacha-original {x(k)} {c} {x(n[:8])} => {x(original.encrypt(bytes(64)))}")
