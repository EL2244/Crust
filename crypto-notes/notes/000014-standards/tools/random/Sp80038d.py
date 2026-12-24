#!/usr/bin/env python3
"""Sp80038d.py SEED COUNT: vectors on random inputs from the package cryptography and, for the parts of GCM and
for strings that end within a byte, from its AES with polynomials and strings written as Python's integers."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x, b = lambda s: "x" + s.hex(), lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
poly = lambda s: int(format(int.from_bytes(s), "0128b")[::-1], 2)
unpoly = lambda p: int(format(p, "0128b")[::-1], 2).to_bytes(16)
xor = lambda s, t: bytes(c ^ d for c, d in zip(s, t))
pad = lambda s: s + bytes(-len(s) % 16)

def mul(s, t):
    p = 0
    for i in range(128):
        p ^= (poly(s) << i) * (poly(t) >> i & 1)
    while p >> 128:
        p ^= (1 << 128 | 0x87) << p.bit_length() - 129
    return unpoly(p)

for _ in range(int(sys.argv[2])):
    n = rng.randrange(1, 40)
    s, v = rng.randrange(1, n + 1), rng.getrandbits(n)
    v |= rng.choice([0, 2**s - 1])
    print(f"LSB {s} {b(v, n)} => {b(v % 2**s, s)}\nMSB {s} {b(v, n)} => {b(v >> n - s, s)}")
    print(f"gcm-shift {b(v, n)} => {b(v >> 1, n)}\nbinary {v} {n} => {b(v, n)}\nint {b(v, n)} => {v}")
    print(f"inc {s} {b(v, n)} => {b(v - v % 2**s + (v + 1) % 2**s, n)}")
    print(f"gcm-successor {b(v, n)} => {b((v + 1) % 2**n, n)}")
    X, Y = rng.randbytes(16), rng.randbytes(16)
    print(f"gcm-mul {x(X)} {x(Y)} => {x(mul(X, Y))}")
    print(f"gcm-pow {x(X)} 1 => {x(X)}\ngcm-pow {x(X)} 4 => {x(mul(mul(X, X), mul(X, X)))}")

    key, t = rng.randbytes(rng.choice([16, 24, 32])), rng.choice([128, 120, 112, 104, 96, 64, 32])
    iv = rng.randbytes(rng.choice([12, 12, 11, 13, 16, rng.randrange(8, 50)]))
    p, a = (rng.randbytes(rng.choice([0, 15, 16, 17, 32, rng.randrange(70)])) for _ in "pa")
    e = Cipher(algorithms.AES(key), modes.GCM(iv)).encryptor()
    e.authenticate_additional_data(a)
    c = e.update(p) + e.finalize()
    tag, head = e.tag[:t // 8], f"{x(key)} {t} {x(iv)}"
    print(f"GCM-AE {head} {x(p)} {x(a)} => {x(c)} {x(tag)}\nGCM-AD {head} {x(c)} {x(a)} {x(tag)} => {x(p)}")
    for wrong in (xor(tag, (1 << rng.randrange(t)).to_bytes(t // 8)), tag[:-1], tag + e.tag[t // 8:][:1].ljust(1, b"\0")):
        print(f"GCM-AD {head} {x(c)} {x(a)} {x(wrong)} => fail")
    # The longest supported lengths are those of this message, and then one of them is less.
    for less in range(4):
        most = [8 * len(s) - (i == less) for i, s in enumerate((p, a, iv))]
        if min(most) >= 0:
            print("GCM-AE", *most, f"{head} {x(p)} {x(a)} =>", f"{x(c)} {x(tag)}" if less == 3 else "fail")
            print("GCM-AD", *most, f"{head} {x(c)} {x(a)} {x(tag)} =>", x(p) if less == 3 else "fail")
    if not p:
        print(f"GMAC {head} {x(a)} => {x(tag)}\nGMAC-verify {head} {x(a)} {x(tag)} => b1")
        print(f"GMAC-verify {head} {x(a + b'0')} {x(tag)} => b0")
    aes = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update
    if len(iv) == 12:
        S = pad(a) + pad(c) + (8 * len(a)).to_bytes(8) + (8 * len(c)).to_bytes(8)
        print(f"GHASH {x(aes(bytes(16)))} {x(S)} => {x(xor(e.tag, aes(iv + bytes([0, 0, 0, 1]))))}")
    # The counter wraps in half of the cases.
    n, first = rng.choice([0, 1, 127, 128, 129, 256, rng.randrange(600)]), rng.choice([rng.getrandbits(32), 2**32 - 2])
    stream = b"".join(aes(X[:12] + ((first + i) % 2**32).to_bytes(4)) for i in range(5))
    v = rng.getrandbits(n)
    print(f"GCTR {x(key)} {x(X[:12] + first.to_bytes(4))} {b(v, n)} => {b(v ^ int.from_bytes(stream) >> 640 - n, n)}")
