#!/usr/bin/env python3
"""Usage: ./recommended.py > recommended.txt (cryptography 51.0.1)
Tags under the two recommended options of section 4."""
from cryptography.hazmat.primitives.kdf.argon2 import Argon2id
P, S = b"password", bytes(range(16))
for name, t, m in ("second", 3, 2 ** 16), ("first", 1, 2 ** 21):
    tag = Argon2id(salt=S, length=32, iterations=t, lanes=4, memory_cost=m).derive(P)
    print(f"{name} x{P.hex()} x{S.hex()} x x b1 => x{tag.hex()}")
