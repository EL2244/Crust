#!/usr/bin/env python3
"""Rfc7693.py SEED COUNT: vectors on random inputs from hashlib, and the identifiers that PyCryptodome has, if it is
installed."""
import hashlib, random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash import BLAKE2b, BLAKE2s
    for module, sizes in (BLAKE2b, (20, 32, 48, 64)), (BLAKE2s, (16, 20, 28, 32)):
        for h in (module.new(digest_bytes=nn) for nn in sizes):
            name = f"id-{module.__name__[-7:].lower()}{8 * h.digest_size}"
            bb = hashlib.new(name[3:10]).block_size
            print(name, "=>", *h.oid.split("."), bb, h.digest_size, 2 ** bb)
except ImportError:
    pass

def blake2(f, nn, key, data):
    try:
        return "x" + f(data, key=key, digest_size=nn).hexdigest()
    except ValueError:
        return "fail"

for op, f in ("BLAKE2b", hashlib.blake2b), ("BLAKE2s", hashlib.blake2s):
    for nn in range(f.MAX_DIGEST_SIZE + 2):
        print(f"{op}-unkeyed {nn} x61 => {blake2(f, nn, b'', b'a')}")

for _ in range(int(sys.argv[2])):
    for op, f, sizes in ("BLAKE2b", hashlib.blake2b, (20, 32, 48, 64)), ("BLAKE2s", hashlib.blake2s, (16, 20, 28, 32)):
        bb, top = f().block_size, f.MAX_DIGEST_SIZE
        data = rng.randbytes(rng.choice([0, rng.randrange(5 * bb), bb * rng.randrange(1, 4) + rng.randrange(-1, 2)]))
        key = rng.randbytes(rng.choice([0, 1, top, top + 1, rng.randrange(top)]))
        nn = rng.choice([0, 1, top, top + 1] + 4 * [rng.randrange(1, top)])
        print(f"{op} {nn} x{key.hex()} x{data.hex()} => {blake2(f, nn, key, data)}")
        nn = rng.choice(sizes)
        print(f"id-{op.lower()}{8 * nn} x{data.hex()} => {blake2(f, nn, b'', data)}")
