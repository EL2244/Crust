#!/usr/bin/env python3
"""Sp80038cSecond.py SEED COUNT: vectors on random inputs from the package cryptography and, for the formatting and
for strings that end within a byte, from its AES with strings written as Python's integers."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESCCM
rng = random.Random(int(sys.argv[1]))
x, b = lambda s: "x" + s.hex(), lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
bits = lambda s: b(int.from_bytes(s), 8 * len(s))
pad = lambda s: s + bytes(-len(s) % 16)
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))

for _ in range(int(sys.argv[2])):
    key, t, q = rng.randbytes(rng.choice([16, 24, 32])), rng.randrange(4, 17, 2), rng.randrange(2, 9)
    N, (P, A) = rng.randbytes(15 - q), (rng.randbytes(rng.choice([0, 1, 14, 15, 16, 17, 32, rng.randrange(70)])) for _ in "PA")
    C, head = AESCCM(key, t).encrypt(N, P, A), f"{t} {q} {15 - q}"
    print(f"CCM-encrypt {head} {x(key)} {x(N)} {x(P)} {x(A)} => {x(C)}")
    print(f"CCM-decrypt {head} {x(key)} {x(N)} {x(A)} {x(C)} => {x(P)}")
    for n, a, c in ((flip(N), A, C), (N, A + b"\0", C), (N, A, flip(C)), (N, A, C[:t - 1]), (N + b"\0", A, C), (N[1:], A, C)):
        print(f"CCM-decrypt {head} {x(key)} {x(n)} {x(a)} {x(c)} => fail")
    for n, a, p in ((bits(N) + "0", bits(A), bits(P)), (bits(N), bits(A) + "0", bits(P)), (bits(N), bits(A), bits(P) + "0")):
        print(f"CCM-encrypt {head} {x(key)} {n} {p} {a} => fail")
    flags, i = 64 * bool(A) + 8 * (t - 2) // 2 + q - 1, rng.getrandbits(8 * q)
    B = bytes([flags]) + N + len(P).to_bytes(q) + (pad(len(A).to_bytes(2) + A) if A else b"") + pad(P)
    print(f"ccm-format {head} {x(N)} {x(A)} {x(P)} => {len(B) // 16 - 1} {x(B)}")
    print(f"ccm-B0 {head} {x(N)} {len(A)} {i} => {b(flags, 8)} {x(B[:16 - q] + i.to_bytes(q))}")
    print(f"ccm-Ctr {head} {x(N)} {i} => {b(q - 1, 8)} {x(bytes([q - 1]) + N + i.to_bytes(q))}")
    n = rng.choice([0, 1, 127, 128, 129, rng.randrange(400)])
    v = rng.getrandbits(n)
    print(f"ccm-partition {b(v, n)} => {x((v << -n % 128).to_bytes(-(-n // 128) * 16))}")

    # The functions of the runner that take strings of any bit length.
    aes = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update
    E = lambda v: int.from_bytes(aes(v.to_bytes(16)))
    Tlen, Plen = rng.choice([32, 33, 127, 128, rng.randrange(32, 129)]), rng.choice([0, 1, 127, 128, 129, rng.randrange(300)])
    for nlen, alen, lead in (3, 2, 0), (2, 3, 0), (4, 2, 0), (2, 4, 0), (2, 2, 1):
        N, A, P = b(rng.getrandbits(nlen), nlen), b(rng.getrandbits(alen), alen), rng.getrandbits(Plen) >> 1 | lead << Plen >> 1
        Y = E(0)
        for bit in N[1:] + A[1:] + b(P, Plen)[1:]:
            Y = E(Y ^ (2**128 - 1) * int(bit))
        S = int.from_bytes(b"".join(aes(j.to_bytes(16)) for j in (2, 3, 4)))
        C = b((P ^ S >> 384 - Plen) << Tlen | (Y ^ E(1)) >> 128 - Tlen, Plen + Tlen)
        valid = nlen < 4 and alen < 4 and not (lead and Plen)
        print(f"bitwise-encrypt {Tlen} {x(key)} {N} {b(P, Plen)} {A} =>", C if valid else "fail")
        print(f"bitwise-decrypt {Tlen} {x(key)} {N} {A} {C} =>", b(P, Plen) if valid else "fail")
