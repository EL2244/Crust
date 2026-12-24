#!/usr/bin/env python3
"""Rfc8452.py SEED COUNT: vectors on random inputs from the package cryptography and, for the parts of AES-GCM-SIV,
from its AES and GCM with polynomials written as Python's integers."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, AESGCMSIV
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
xor = lambda s, t: bytes(c ^ d for c, d in zip(s, t))
number, string = lambda s: int.from_bytes(s, "little"), lambda v: v.to_bytes(16, "little")
F = sum(1 << i for i in (128, 127, 126, 121, 0))

def product(a, b):
    p = 0
    for i in range(128):
        p ^= (a << i) * (b >> i & 1)
    return p

def mul(a, b):
    p = product(a, b)
    while p >> 128:
        p ^= F << p.bit_length() - 129
    return p

def dot(a, b):
    """Divides by x 128 times."""
    p = product(a, b)
    for _ in range(128):
        p = (p ^ F * (p & 1)) >> 1
    return p

for _ in range(int(sys.argv[2])):
    a, b = rng.randbytes(16), rng.randbytes(16)
    A, B = number(a), number(b)
    print(f"polyval-element {x(a)} => {A}")
    print(f"polyval-field {x(a)} {x(b)} => {x(xor(a, b))} {x(string(mul(A, B)))} {x(string(dot(A, B)))}")
    v = int.from_bytes(a)
    print(f"mulX {x(a)} => {x((v >> 1 ^ (0xe1 << 120) * (v & 1)).to_bytes(16))} {x(string(mul(A, 2)))} {x(a[::-1])}")
    X, S = [rng.randbytes(16) for _ in range(rng.randrange(5))], 0
    for s in X:
        S = dot(S ^ number(s), A)
    print(f"POLYVAL {x(a)} {x(b''.join(X))} => {x(string(S))}\nPOLYVAL-strings", *map(x, [a] + X), "=>", x(string(S)))
    for i in rng.getrandbits(32), rng.getrandbits(64), 2**32 - 1, 2**64 - 1:
        print(f"little-endian {i} =>", f"{x(i.to_bytes(4, 'little'))} {i}" if i < 2**32 else "", x(i.to_bytes(8, "little")))
    print(f"little-endian {2**64} => fail")

    k, n = rng.randbytes(rng.choice([16, 32])), rng.randbytes(12)
    p, ad = (rng.randbytes(rng.choice([0, 1, 15, 16, 17, 32, 100, rng.randrange(70)])) for _ in "pa")
    aes = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update
    lengths = (128 * len(X)).to_bytes(8) + bytes(8)
    print("GHASH-strings", *map(x, [aes(bytes(16))] + X + [lengths]), "=>",
          x(xor(AESGCM(k).encrypt(n, b"", b"".join(X)), aes(n + bytes([0, 0, 0, 1])))))
    keys = b"".join(aes(bytes([i, 0, 0, 0]) + n)[:8] for i in range(2 + len(k) // 8))
    print(f"gcm-siv-AES {x(k)} {x(a)} => {x(aes(a))}\nderive-keys {x(k)} {x(n)} => {x(keys[:16])} {x(keys[16:])}")
    print(f"right-pad {x(p)} => {x(p + bytes(-len(p) % 16))}")
    # The counter carries or wraps in most cases.
    first = rng.choice([rng.getrandbits(32), 2**8 - 1, 2**24 - 2, 2**31 - 1, 2**32 - 2])
    stream = b"".join(aes(((first + i) % 2**32).to_bytes(4, "little") + n) for i in range(7))
    print(f"gcm-siv-CTR {x(k)} {x(first.to_bytes(4, 'little') + n)} {x(p)} => {x(xor(p, stream))}")
    c, id = AESGCMSIV(k).encrypt(n, p, ad), 29 + len(k) // 16
    print(f"gcm-siv-encrypt {x(k)} {x(n)} {x(p)} {x(ad)} => {x(c)}\ngcm-siv-decrypt {x(k)} {x(n)} {x(c)} {x(ad)} => {x(p)}")
    print(f"aead-encrypt {id} {x(k)} {x(n)} {x(p)} {x(ad)} => {x(c)}\naead-decrypt {id} {x(k)} {x(n)} {x(ad)} {x(c)} => {x(p)}")
    # The top bit of the tag is not in the counter block, so that only the last byte of the tags differs.
    top = c[:-1] + bytes([c[-1] ^ 0x80])
    for N, D, C in (flip(n), ad, c), (n, ad + b"\0", c), *((n, ad, C) for C in (flip(c), top, c[1:], c[:15], b"")):
        print(f"aead-decrypt {id} {x(k)} {x(N)} {x(D)} {x(C)} => fail\ngcm-siv-decrypt {x(k)} {x(N)} {x(C)} {x(D)} => fail")
    for N in n[1:], n + b"0":
        print(f"aead-encrypt {id} {x(k)} {x(N)} {x(p)} {x(ad)} => fail\naead-decrypt {id} {x(k)} {x(N)} {x(ad)} {x(c)} => fail")
