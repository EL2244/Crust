#!/usr/bin/env python3
"""Sp80038b.py SEED COUNT: vectors on random inputs from the packages cryptography (AES) and pycryptodome (Blowfish,
for blocks of 64 bits). For messages that end within a byte, the last block is formed with Python's integers and
an outside CBC chains the blocks."""
import os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Sp80038a import bits, book
from Sp80038b import inputs
from Crypto.Cipher import Blowfish
from Crypto.Hash import CMAC
from cryptography.hazmat.primitives import cmac
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x, b = lambda s: "x" + s.hex(), lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
double = lambda v, n, R: (v << 1) % 2**n ^ (R if v >> n - 1 else 0)

def show(cipher, m, tag, size):
    """m and tag are strings of bits, and the tag is a whole block."""
    t = rng.choice([size, size - 1, 32, rng.randrange(1, size)])
    i = rng.randrange(t)
    print(f"CMAC {cipher} b{m} {t} => b{tag[:t]}\nVER {cipher} {t} b{m} b{tag[:t]} => b1")
    print(f"CMAC {cipher} b{m} {size + 1} => fail\nVER {cipher} {size + 1} b{m} b{tag}0 => fail")
    for wrong in tag[:i] + "10"[int(tag[i])] + tag[i + 1:t], tag[:t - 1], (tag + "0")[:t + 1]:
        print(f"VER {cipher} {t} b{m} b{wrong} => b0")

for _ in range(int(sys.argv[2])):
    whole = lambda s: bits(s.hex(), 8 * len(s))[1:]
    n = rng.randrange(1, 20)
    v = rng.getrandbits(n)
    print(f"cmac-shift {b(v, n)} => {b(2 * v % 2**n, n)}")
    key, m = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(rng.choice([0, 15, 16, 17, 32, rng.randrange(70)]))
    c = cmac.CMAC(algorithms.AES(key))
    c.update(m)
    show(x(key), whole(m), whole(c.finalize()), 128)
    cipher = lambda v: int.from_bytes(Blowfish.new(key, Blowfish.MODE_ECB).encrypt(v.to_bytes(8)))
    show(book(64, cipher, inputs(64, 0x1b, cipher, m)), whole(m), whole(CMAC.new(key, m, Blowfish).digest()), 64)
    K1 = double(cipher(0), 64, 0x1b)
    print(f"SUBK {book(64, cipher, [0])} => x{K1:016x} x{double(K1, 64, 0x1b):016x}")

    cbc = lambda p: Cipher(algorithms.AES(key), modes.CBC(bytes(16))).encryptor().update(p)[-16:]
    K2 = double(double(int.from_bytes(cbc(bytes(16))), 128, 0x87), 128, 0x87)
    n = rng.choice([1, 127, 129, 255, rng.randrange(300) | 1])
    v, pad = rng.getrandbits(n), -n % 128
    show(x(key), b(v, n)[1:], whole(cbc(((2 * v + 1 << pad - 1) ^ K2).to_bytes((n + pad) // 8))), 128)
