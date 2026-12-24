#!/usr/bin/env python3
"""Fips197.py SEED COUNT: vectors on random inputs from the package cryptography, from the key schedules and
ciphers of OpenSSL's libcrypto, which take any schedule, and from polynomials written as Python's integers."""
import ctypes, ctypes.util, random, struct, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
lib = ctypes.CDLL(ctypes.util.find_library("crypto"))
x = lambda s: "x" + bytes(s).hex()

def mul(b, c):
    p = 0
    for i in range(8):
        p ^= (b << i) * (c >> i & 1)
    while p > 255:
        p ^= 0x11b << p.bit_length() - 9
    return p

def schedule(setter, key):
    """The words of an AES_KEY as bytes, and the value in its field for the number of rounds."""
    buf = ctypes.create_string_buffer(256)
    assert setter(key, 8 * len(key), buf) == 0
    return buf.raw[:16 * (len(key) // 4 + 7)], buf.raw[240:244]

# The portable code keeps each word as an integer, and the assembly for some processors keeps it as bytes.
swapped = schedule(lib.AES_set_encrypt_key, bytes(range(16)))[0][0] != 0
order = lambda w: b"".join(w[i:i + 4][::-1] if swapped else w[i:i + 4] for i in range(0, len(w), 4))
backwards = lambda w: b"".join(w[i:i + 16] for i in range(len(w) - 16, -1, -16))

def block(f, data, w, rounds):
    out = ctypes.create_string_buffer(16)
    f(data, out, order(w).ljust(240, b"\0") + rounds + bytes(12))
    return out.raw

for _ in range(int(sys.argv[2])):
    b, c, n, a, v = rng.randrange(1, 256), rng.randrange(256), rng.randrange(9), rng.randbytes(4), rng.randbytes(4)
    power = 1
    for _ in range(n):
        power = mul(power, c)
    print(f"aes-mul {x([b])} {x([c])} => {x([mul(b, c)])}\nXTIMES {x([c])} => {x([mul(c, 2)])}")
    print(f"aes-pow {x([c])} {n} => {x([power])}")
    print(f"aes-inverse {x([b])} => {x(d for d in range(256) if mul(b, d) == 1)}")
    print(f"aes-mulWord {x(a)} {x(v)} =>", x(mul(a[r % 4], v[0]) ^ mul(a[(r - 1) % 4], v[1]) ^ mul(a[(r - 2) % 4], v[2])
                                            ^ mul(a[(r - 3) % 4], v[3]) for r in range(4)))
    key, p = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16)
    c = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(p)
    print(f"AES-{8 * len(key)} {x(key)} {x(p)} => {x(c)}\nINVAES-{8 * len(key)} {x(key)} {x(c)} => {x(p)}")
    w, rounds = schedule(lib.AES_set_encrypt_key, key)
    dw, _ = schedule(lib.AES_set_decrypt_key, key)
    print(f"KEYEXPANSION {x(key)} => {x(order(w))}\nKEYEXPANSIONEIC {x(key)} => {x(backwards(order(dw)))}")
    w, nr = rng.randbytes(len(w)), len(key) // 4 + 6
    c = block(lib.AES_encrypt, p, w, rounds)
    print(f"CIPHER {x(p)} {nr} {x(w)} => {x(c)}\nINVCIPHER {x(c)} {nr} {x(w)} => {x(p)}")
    print(f"EQINVCIPHER {x(p)} {nr} {x(w)} => {x(block(lib.AES_decrypt, p, backwards(w), rounds))}")
