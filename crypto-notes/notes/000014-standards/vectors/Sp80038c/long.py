#!/usr/bin/env python3
"""Usage: ./long.py > long.txt (cryptography 51.0.1 and PyCryptodome 4.6.0)
The last 16 octets of ciphertexts whose payload or associated data has a length at a limit of A.1 or A.2.2."""
from Crypto.Cipher import AES
from cryptography.hazmat.primitives.ciphers.aead import AESCCM
K = bytes(range(16))
for t, q, p, a in (8, 4, 5, 2 ** 16 - 2 ** 8 - 1), (10, 5, 5, 2 ** 16 - 2 ** 8), (16, 2, 2 ** 16 - 1, 0), (4, 3, 2 ** 16, 1):
    N, P, A = bytes(range(16, 31 - q)), b"\xa5" * p, b"\xc3" * a
    C = AESCCM(K, t).encrypt(N, P, A)
    assert C == b"".join(AES.new(K, AES.MODE_CCM, nonce=N, mac_len=t).update(A).encrypt_and_digest(P))
    print(f"CCM-end x{K.hex()} {t} {q} x{N.hex()} x(a5*{p}) x(c3*{a}) => x{C[-16:].hex()} b1")
