#!/usr/bin/env python3
"""Rfc2104.py SEED COUNT: vectors on random inputs from Python's hmac."""
import hashlib, hmac, random, sys
rng = random.Random(int(sys.argv[1]))
NAMES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
         "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-224": "sha3_224", "SHA3-256": "sha3_256",
         "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}
for _ in range(int(sys.argv[2])):
    for op, name in NAMES.items():
        B, L = hashlib.new(name).block_size, hashlib.new(name).digest_size
        K, text = rng.randbytes(rng.choice([0, B - 1, B, B + 1, rng.randrange(2 * B)])), rng.randbytes(rng.randrange(200))
        mac, t = hmac.digest(K, text, name), rng.choice([8 * L, 8 * L + 1, rng.randrange(8 * L)])
        cut = (int.from_bytes(mac, "big") >> max(8 * L - t, 0) << -t % 8).to_bytes((t + 7) // 8, "big")
        print(f"HMAC-{op} x{K.hex()} x{text.hex()} => x{mac.hex()}")
        print(f"HMAC-{op} x{K.hex()} x{text.hex()} {t} =>", "x" + cut.hex() if t <= 8 * L else "fail")
        print(f"HMAC-short-{op} x{K.hex()} x{text.hex()} =>", "x" + mac.hex() if len(K) <= B else "fail")
