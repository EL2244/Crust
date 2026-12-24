#!/usr/bin/env python3
"""Rfc5116Second.py SEED COUNT: vectors on random inputs from the package cryptography."""
import random, sys
from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))

for _ in range(int(sys.argv[2])):
    for id, mode, k in (1, AESGCM, 16), (2, AESGCM, 32), (3, AESCCM, 16), (4, AESCCM, 32):
        K, (P, A) = rng.randbytes(k), (rng.randbytes(rng.choice([0, 1, 15, 16, 17, 32, rng.randrange(70)])) for _ in "PA")
        for N in rng.randbytes(11), rng.randbytes(13), rng.randbytes(12):
            C = mode(K).encrypt(N, P, A)
            print(f"aead-encrypt {id} {x(K)} {x(N)} {x(P)} {x(A)} =>", x(C) if len(N) == 12 else "fail")
            print(f"aead-decrypt {id} {x(K)} {x(N)} {x(A)} {x(C)} =>", x(P) if len(N) == 12 else "fail")
        for key, n, a, c in ((flip(K), N, A, C), (K, flip(N), A, C), (K, N, A + b"\0", C), (K, N, A, flip(C)),
                             (K, N, A, C[:15]), (K, N, A, C[:-1]), (K[1:], N, A, C), (K + K, N, A, C)):
            print(f"aead-decrypt {id} {x(key)} {x(n)} {x(a)} {x(c)} => fail")
    common, distinct, c = rng.randbytes(rng.randrange(5)), rng.randbytes(rng.randrange(5)), rng.randrange(9)
    i = rng.getrandbits(8 * c)
    print(f"nonce {x(distinct)} {c} {i} => {x(distinct + i.to_bytes(c))}")
    print(f"implicit-nonce {x(common)} {x(distinct)} {c} {i} => {x(distinct + i.to_bytes(c))} {x(common + distinct + i.to_bytes(c))}")
