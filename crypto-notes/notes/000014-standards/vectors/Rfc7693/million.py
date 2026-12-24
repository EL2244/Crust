#!/usr/bin/env python3
"""Usage: ./million.py > million.txt (Python 3.13)
Digests of a million times "a" from hashlib, without a key and with one."""
import hashlib
for name, f in ("BLAKE2b", hashlib.blake2b), ("BLAKE2s", hashlib.blake2s):
    for key in b"", b"k":
        print(f"{name} {f.MAX_DIGEST_SIZE} x{key.hex()} x61 1000000 => x{f(b'a' * 10 ** 6, key=key).hexdigest()}")
