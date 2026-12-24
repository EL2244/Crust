#!/usr/bin/env python3
"""Sp80038c.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome. The formatted
blocks and the counter blocks, written here, are checked against them with the modes CBC and ECB."""
import random, sys
from Crypto.Cipher import AES
from cryptography.hazmat.primitives.ciphers.aead import AESCCM
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
b = lambda s, n: "b" + "".join(format(c, "08b") for c in s)[:n]
xor = lambda s, t: bytes(c ^ d for c, d in zip(s, t))
pad = lambda s: s + bytes(-len(s) % 16)

for _ in range(int(sys.argv[2])):
    p, a = (rng.randbytes(rng.choice([0, 1, 14, 15, 16, 17, 30, 32, rng.randrange(70)])) for _ in "pa")
    q = rng.randrange(2, 9)
    key, t, n = rng.randbytes(rng.choice([16, 24, 32])), rng.randrange(4, 17, 2), rng.randbytes(15 - q)
    c = AESCCM(key, t).encrypt(n, p, a)
    assert c == b"".join(AES.new(key, AES.MODE_CCM, nonce=n, mac_len=t).update(a).encrypt_and_digest(p))
    head = f"{x(key)} {t} {q} {x(n)}"
    print(f"CCM-GE {head} {x(p)} {x(a)} => {x(c)}\nCCM-DV {head} {x(a)} {x(c)} => {x(p)}")
    flip = lambda s: xor(s, (1 << rng.randrange(8 * len(s))).to_bytes(len(s)))
    for wrong in flip(c), c[:-1], c[1:], c + b"\0", c[:t - 1], b"":
        print(f"CCM-DV {head} {x(a)} {x(wrong)} => fail")
    print(f"CCM-DV {head} {x(a + bytes(1))} {x(c)} => fail\nCCM-DV {x(key)} {t} {q} {x(flip(n))} {x(a)} {x(c)} => fail")
    # One of the strings ends within an octet.
    for less in range(4):
        N, A, C = (b(s, 8 * len(s) - (j == less)) for j, s in enumerate((n, a, c)))
        if a or less != 1:
            print(f"CCM-DV {x(key)} {t} {q} {N} {A} {C} =>", b(p, 8 * len(p)) if less == 3 else "fail")
    A = pad(len(a).to_bytes(2) + a) if a else b""
    B = bytes([64 * bool(a) + 4 * (t - 2) + q - 1]) + n + len(p).to_bytes(q) + A + pad(p)
    m = len(pad(p)) // 16
    ctr = [bytes([q - 1]) + n + j.to_bytes(q) for j in range(m + 1)]
    S = AES.new(key, AES.MODE_ECB).encrypt(b"".join(ctr))
    assert c == xor(p, S[16:]) + xor(AES.new(key, AES.MODE_CBC, bytes(16)).encrypt(B)[-16:][:t], S)
    print(f"ccm-format {t} {q} {x(n)} {x(a)} {x(p)} => {len(B) // 16 - 1} {x(B)}\nccm-blocksA {x(a)} => {len(A) // 16} {x(A)}")
    print(f"ccm-B0 {t} {q} {x(n)} {len(a)} {len(p)} => {x(B[:16])}\nccm-flagsB {t} {q} {len(a)} => {b(B, 8)}")
    print(f"ccm-counters {q} {x(n)} {m} => {x(ctr[0])} {x(ctr[m])}")
    T = AES.new(key, AES.MODE_CBC, bytes(16)).encrypt(B)[-16:][:t]
    print(f"ccm-steps {head} {x(c)} {m} => {x(T)}", *(x(S[j:j + 16]) for j in range(0, len(S), 16)))
    k = rng.choice([1, 127, 128, 129, rng.randrange(1, 300)])
    s = b(rng.randbytes(40), k)[1:]
    print(f"ccm-padded b{s} =>", *("b" + s[j:j + 128].ljust(128, "0") for j in range(0, k, 128)))
