#!/usr/bin/env python3
"""Rfc5297.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome and, for the parts
of SIV and for strings that end within a byte, from an outside AES with strings written as Python's text."""
import random, sys
from Crypto.Cipher import AES
from cryptography.hazmat.primitives.ciphers.aead import AESSIV
rng = random.Random(int(sys.argv[1]))
x, b = lambda s: "x" + s.hex(), lambda s: "b" + s
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
binary = lambda v, n: format(v, f"0{n}b") if n else ""
bits = lambda s: binary(int.from_bytes(s), 8 * len(s))
some = lambda n: binary(rng.getrandbits(n), n)
xor = lambda s, t: "".join(str(int(c != d)) for c, d in zip(s, t, strict=True))
E = lambda k, s: bits(AES.new(k, AES.MODE_ECB).encrypt(int(s, 2).to_bytes(16)))
pad = lambda s: (s + "1").ljust(128, "0")

def dbl(s):
    v = 2 * int(s, 2)
    return binary(min(v, v ^ (1 << 128 | 0x87)), 128)

def cmac(k, m):
    k1 = dbl(E(k, "0"))
    n = max(len(m) - 1, 0) // 128 * 128
    m = m[:n] + (xor(m[n:], k1) if len(m) == n + 128 else xor(pad(m[n:]), dbl(k1)))
    c = "0" * 128
    for i in range(0, n + 1, 128):
        c = E(k, xor(c, m[i:i + 128]))
    return c

def siv(k, p, ad):
    k1, k2 = k[:len(k) // 2], k[len(k) // 2:]
    d = cmac(k1, "0" * 128)
    for a in ad:
        d = xor(dbl(d), cmac(k1, a))
    v = cmac(k1, xor(p, d.rjust(len(p), "0")) if len(p) >= 128 else xor(dbl(d), pad(p)))
    q = int(v, 2) & ~(1 << 31 | 1 << 63)
    return v + xor(p, "".join(E(k2, bin(q + i)[2:]) for i in range(len(p) // 128 + 1))[:len(p)])

for _ in range(int(sys.argv[2])):
    n = rng.randrange(1, 128)
    s, t, i = some(n), some(n), rng.randrange(n + 1)
    print(f"siv-pad {b(s[:i])} => {b(pad(s[:i]))}\nsiv-pad {b(s.ljust(127, '0'))} => {b(s.ljust(127, '0'))}1")
    print(f"leftmost {b(s)} {i} => {b(s[:i])}\nrightmost {b(s)} {i} => {b(s[n - i:])}\nleftmost {b(s)} {n + 1} => fail")
    print(f"rightmost {b(s)} {n + 1} => fail\nleftmost {b(s)} {n} => {b(s)}\nrightmost {b(s)} {n} => {b(s)}")
    print(f"xorend {b(s)} {b(t[:i])} => {b(s[:n - i] + xor(s[n - i:], t[:i]))}\nxorend {b(s)} {b(t)}0 => fail")
    print(f"xorend {b(s)} {b(t)} => {b(xor(s, t))}\nbitand {b(s)} {b(t)} => {b(binary(int(s, 2) & int(t, 2), n))}")
    # The low bits of the counter are ones, so that the sums carry.
    X, i = rng.getrandbits(128) | 2 ** rng.choice([0, 31, 32, 33, 63, 64, 65, 127, 128]) - 1, rng.randrange(2 ** rng.randrange(70))
    print(f"siv-add {b(binary(X, 128))} {i} =>", *(b(binary(X - X % 2**w + (X + i) % 2**w, 128)) for w in (128, 32, 64)))
    print(f"siv-clear {b(binary(X, 128))} => {b(binary(X & ~(1 << 31 | 1 << 63), 128))}")

    k = rng.randbytes(rng.choice([32, 48, 64]))
    length = lambda: rng.choice([0, 1, 15, 16, 17, 32, rng.randrange(70)])
    p, ad = rng.randbytes(length()), [rng.randbytes(length()) for _ in range(rng.choice([0, 1, 2, 3, 5]))]
    z, tail = AESSIV(k).encrypt(p, ad), "".join(" " + x(a) for a in ad)
    assert siv(k, bits(p), list(map(bits, ad))) == bits(z)
    print(f"SIV-ENCRYPT {x(k)} {x(p)}{tail} => {x(z)}\nSIV-DECRYPT {x(k)} {x(z)}{tail} => {x(p)}")
    print(f"SIV-DECRYPT {x(k)} {x(flip(z))}{tail} => fail\nSIV-DECRYPT {x(k)} {x(z)}{tail} x => fail")
    k1, k2 = k[:len(k) // 2], k[len(k) // 2:]
    print(f"S2V {x(k1)}{tail} {x(p)} => {x(z[:16])}\nsiv-CTR {x(p)} {x(k2)} {x(z[:16])} => {x(z[16:])}")
    print(f"siv-CTR-narrow {x(p)} {x(k2)} {x(z[:16])} => {x(z[16:])} {x(z[16:])}")
    if ad:
        nonce = "".join(" " + x(a) for a in ad[-1:] + ad[:-1])
        print(f"siv-nonceEncrypt {x(k)} {x(p)}{nonce} => {x(z)}\nsiv-nonceDecrypt {x(k)} {x(z)}{nonce} => {x(p)}")
        print(f"siv-nonceDecrypt {x(k)} {x(z)}{nonce} x => fail")
    for figure, fits in ("long", len(p) >= 16), ("short", len(p) < 16):
        print(f"S2V-{figure} {x(k1)} {x(p)}{tail} => {x(z[:16]) if fits else 'fail'}")
    print(f"S2V {x(k1)} => {x(int(cmac(k1, binary(1, 128)), 2).to_bytes(16))}")
    P, AD = some(rng.choice([1, 127, 129, 255, rng.randrange(400)])), [some(rng.randrange(300)) for _ in ad]
    Z, tail = siv(k, P, AD), "".join(" " + b(a) for a in AD)
    print(f"SIV-ENCRYPT {x(k)} {b(P)}{tail} => {b(Z)}\nSIV-DECRYPT {x(k)} {b(Z)}{tail} => {b(P)}")
    print(f"S2V-{'long' if len(P) >= 128 else 'short'} {x(k1)} {b(P)}{tail} => {x(int(Z[:128], 2).to_bytes(16))}")

    id, n, a = 13 + len(k) // 16, rng.randbytes(rng.choice([1, 12, 16, 33])), rng.randbytes(length() + 1)
    c, v = AES.new(k, AES.MODE_SIV, nonce=n).update(a).encrypt_and_digest(p) if p else (b"", AESSIV(k).encrypt(p, [a, n]))
    print(f"aead-encrypt {id} {x(k)} {x(n)} {x(p)} {x(a)} => {x(v + c)}\naead-decrypt {id} {x(k)} {x(n)} {x(a)} {x(v + c)} => {x(p)}")
    for N, A, C in (flip(n), a, v + c), (n, flip(a), v + c), (n, a, (v + c)[:-1]), (n, a, v[:15]), (n, a, b""):
        print(f"aead-decrypt {id} {x(k)} {x(N)} {x(A)} {x(C)} => fail")
    print(f"aead-encrypt {id} {x(k)} x {x(p)} {x(a)} => fail")

# The greatest numbers of components.
z, tail = AESSIV(k).encrypt(p, [b"1"] * 126), " x31" * 126
print(f"SIV-ENCRYPT {x(k)} {x(p)}{tail} => {x(z)}\nSIV-DECRYPT {x(k)} {x(z)}{tail} => {x(p)}\nS2V {x(k1)}{tail} {x(p)} => {x(z[:16])}")
print(f"siv-nonceEncrypt {x(k)} {x(p)}{tail} => {x(z)}\nsiv-nonceDecrypt {x(k)} {x(z)}{tail} => {x(p)}")
