#!/usr/bin/env python3
"""Rfc8439Second.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome."""
import random, sys
from Crypto.Cipher import ChaCha20
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.poly1305 import Poly1305
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))

def stream(key, counter, nonce, text):
    cipher = ChaCha20.new(key=key, nonce=nonce)
    cipher.seek(64 * counter)
    return cipher.encrypt(text)

for _ in range(int(sys.argv[2])):
    key, N, c = rng.randbytes(32), rng.randbytes(12), rng.choice([0, 1, rng.getrandbits(31), 2**32 - 5])
    P, A = (rng.randbytes(rng.choice([0, 1, 15, 16, 17, 63, 64, 65, 128, rng.randrange(200)])) for _ in "PA")
    print(f"block {x(key)} {c} {x(N)} => {x(stream(key, c, N, bytes(64)))}")
    print(f"chacha20 {x(key)} {c} {x(N)} {x(P)} => {x(stream(key, c, N, P))}")
    wide = rng.getrandbits(57)
    print(f"original {x(key)} {wide} {x(N[:8])} => {x(stream(key, wide, N[:8], bytes(64)))}")
    print(f"poly1305 {x(key)} {x(P)} => {x(Poly1305.generate_tag(key, P))}")
    C = ChaCha20Poly1305(key).encrypt(N, P, A)
    print(f"seal {x(key)} {x(N)} {x(P)} {x(A)} => {x(C)}")
    print(f"unseal {x(key)} {x(N)} {x(A)} {x(C)} => {x(P)}")
    for k, n, a, s in (flip(key), N, A, C), (key, flip(N), A, C), (key, N, A + b"\0", C), (key, N, A, flip(C)), (key, N, A, C[:-1]):
        print(f"unseal {x(k)} {x(n)} {x(a)} {x(s)} => fail")
