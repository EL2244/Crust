#!/usr/bin/env python3
"""Rfc7253.py SEED COUNT: vectors on random inputs from the packages cryptography and pycryptodome and, for the parts
of OCB and for strings that end within a byte, from an outside AES with strings written as Python's text."""
import random, sys
from Crypto.Cipher import AES
from cryptography.hazmat.primitives.ciphers.aead import AESOCB3
rng = random.Random(int(sys.argv[1]))
x, b = lambda s: "x" + s.hex(), lambda s: "b" + s
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
binary = lambda v, n: format(v, f"0{n}b") if n else ""
bits = lambda s: binary(int.from_bytes(s), 8 * len(s))
some = lambda n: binary(rng.getrandbits(n), n)
double = lambda v: min(2 * v, 2 * v ^ (1 << 128 | 0x87))
pad = lambda s: int((s + "1").ljust(128, "0"), 2)

def ocb(k, t, n, a, p):
    """The offset of block i is the first one plus L_j for each bit j of the Gray code of i."""
    E = lambda v: int.from_bytes(AES.new(k, AES.MODE_ECB).encrypt(v.to_bytes(16)))
    L = [E(0)]
    for _ in range(12):
        L.append(double(L[-1]))
    def offset(i):
        v = 0
        for j in range(10):
            v ^= L[j + 2] * ((i ^ i >> 1) >> j & 1)
        return v
    nonce = t % 128 << 121 | int("1" + n, 2)
    top = E(nonce & ~63)
    first = (top << 64 | (top >> 64 ^ top >> 56) % 2**64) >> 64 - nonce % 64 & 2**128 - 1
    tag, c, checksum, m = 0, "", 0, len(p) // 128
    for i in range(len(a) // 128):
        tag ^= E(int(a[128 * i:][:128], 2) ^ offset(i + 1))
    if len(a) % 128:
        tag ^= E(pad(a[len(a) // 128 * 128:]) ^ offset(len(a) // 128) ^ L[0])
    hash = tag
    for i in range(m):
        block, o = int(p[128 * i:][:128], 2), first ^ offset(i + 1)
        c, checksum = c + binary(o ^ E(block ^ o), 128), checksum ^ block
    o = first ^ offset(m)
    if rest := p[128 * m:]:
        o ^= L[0]
        c, checksum = c + binary(int(rest, 2) ^ E(o) >> 128 - len(rest), len(rest)), checksum ^ pad(rest)
    return c + binary(tag ^ E(checksum ^ o ^ L[1]), 128)[:t], binary(hash, 128)

print("ntz 0 => fail")
for _ in range(int(sys.argv[2])):
    n, i = rng.randrange(1, 40), rng.randrange(70)
    s, lo = some(n), rng.randrange(1, n + 2)
    hi = rng.randrange(lo - 1, n + 1)
    print(f"ntz {(2 * n - 1) << i} => {i}\nsubstring {b(s)} {lo} {hi} {hi + 1 - lo} => {b(s[lo - 1:hi])}")
    print(f"substring {b(s)} 0 {n - 1} {n} => fail\nsubstring {b(s)} 2 {n + 1} {n} => fail\nsubstring {b(s)} 1 {n} {n - 1} => fail")
    print(f"str2num {b(s)} => {int(s, 2)}\nnum2str {int(s, 2)} {n} => {b(s)}\nnum2str {2**n} {n} => fail")
    v = rng.getrandbits(128)
    print(f"double {b(binary(v, 128))} => {b(binary(double(v), 128))}")

    id = rng.randrange(9)
    k, t = rng.randbytes(16 + 8 * (id // 3)), 16 - 4 * (id % 3)
    n = rng.randbytes(rng.choice([1, 12, 15, rng.randrange(1, 16)]))
    p, a = (rng.randbytes(rng.choice([0, 1, 15, 16, 17, 32, 64, rng.randrange(150)])) for _ in "pa")
    c = b"".join(AES.new(k, AES.MODE_OCB, nonce=n, mac_len=t).update(a).encrypt_and_digest(p))
    assert ocb(k, 8 * t, bits(n), bits(a), bits(p))[0] == bits(c)
    assert t < 16 or len(n) < 12 or AESOCB3(k).encrypt(n, p, a) == c
    head = f"{20 + id} {x(k)}"
    print(f"aead-encrypt {head} {x(n)} {x(p)} {x(a)} => {x(c)}\naead-decrypt {head} {x(n)} {x(a)} {x(c)} => {x(p)}")
    for N, A, C in (flip(n), a, c), (n, a + b"0", c), (n, a, flip(c)), (n, a, c[1:]), (n, a, c[:t - 1]), (n, a, b""):
        print(f"aead-decrypt {head} {x(N)} {x(A)} {x(C)} => fail")
    print(f"aead-encrypt {head} x {x(p)} {x(a)} => fail\naead-encrypt {head} {x(bytes(16))} {x(p)} {x(a)} => fail")

    t, N = rng.choice([0, 1, 127, 128, rng.randrange(129)]), some(rng.choice([0, 1, 119, 120, rng.randrange(121)]))
    P, A = (some(rng.choice([1, 127, 129, 255, rng.randrange(700)])) for _ in "pa")
    C, hash = ocb(k, t, N, A, P)
    print(f"OCB-ENCRYPT {x(k)} {t} {b(N)} {b(A)} {b(P)} => {b(C)}\nOCB-DECRYPT {x(k)} {t} {b(N)} {b(A)} {b(C)} => {b(P)}")
    print(f"ocb-HASH {x(k)} {b(A)} => {b(hash)}")
    if t:
        print(f"OCB-DECRYPT {x(k)} {t} {b(N)} {b(A)} {b(C[:-1])}{1 - int(C[-1])} => fail")
