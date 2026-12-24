#!/usr/bin/env python3
"""Rfc4493.py SEED COUNT: vectors on random inputs from the package cryptography and, for the parts, from strings
written as Python's integers."""
import random, sys
from cryptography.hazmat.primitives import cmac
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
double = lambda v: (v << 1) % 2**128 ^ (0x87 if v >> 127 else 0)

for _ in range(int(sys.argv[2])):
    s = rng.randbytes(rng.randrange(1, 18))
    print(f"rfc4493-shift {x(s)} => {x((2 * int.from_bytes(s) % 256**len(s)).to_bytes(len(s)))}")
    print(f"rfc4493-MSB {x(s)} => b{s[0] >> 7}")
    print(f"rfc4493-padding {x(s[1:])} =>", x((s[1:] + b"\x80").ljust(16, b"\0")) if len(s) <= 16 else "fail")
    key, m = rng.randbytes(16), rng.randbytes(rng.choice([0, 1, 15, 16, 17, 31, 32, 33, rng.randrange(70)]))
    K1 = double(int.from_bytes(Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(bytes(16))))
    print(f"Generate_Subkey {x(key)} => x{K1:032x} x{double(K1):032x}")
    c = cmac.CMAC(algorithms.AES(key))
    c.update(m)
    tag, t = c.finalize(), rng.randrange(128) | 1
    print(f"AES-CMAC {x(key)} {x(m)} 128 => {x(tag)}\nAES-CMAC {x(key)} {x(m)} 129 => fail")
    print(f"AES-CMAC {x(key)} {x(m)} {t} => b{int.from_bytes(tag) >> 128 - t:0{t}b}")
    print(f"Verify_MAC {x(key)} {x(m)} {x(tag)} => b1\nVerify_MAC {x(key)} 129 {x(m)} {x(tag)} => fail")
    cut = f"{int.from_bytes(tag):0128b}0"
    for other in cut[:t], cut[:t - 1], cut[:t + 1], cut[:t - 1] + "10"[int(cut[t - 1])]:
        print(f"Verify_MAC {x(key)} {t} {x(m)} b{other} => b{int(other == cut[:t])}")
    for wrong in (int.from_bytes(tag) ^ 1 << rng.randrange(128)).to_bytes(16), tag[:-1], tag + b"\0":
        print(f"Verify_MAC {x(key)} {x(m)} {x(wrong)} => b0")
