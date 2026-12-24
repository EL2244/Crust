#!/usr/bin/env python3
"""Sp800185Second.py SEED COUNT: vectors on random inputs from Python's integers, hashlib, the KMAC of the openssl
command and, if it is installed, PyCryptodome, which has cSHAKE and TupleHash."""
import hashlib, random, subprocess, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash import TupleHash128, TupleHash256, cSHAKE128, cSHAKE256
except ImportError:
    cSHAKE128 = None
bits = lambda s: "".join(f"{c:08b}"[::-1] for c in s)
x = lambda s: f"x{s.hex()} {8 * len(s)}"
some = lambda n: "".join(rng.choices("01", k=n))

def digits(v):
    return v.to_bytes(max(1, (v.bit_length() + 7) // 8), "big")

def left(v):
    return bits(bytes([len(digits(v))]) + digits(v))

for _ in range(int(sys.argv[2])):
    n = rng.choice([rng.randrange(9), rng.randrange(256)])
    v = rng.choice([rng.randrange(256**n), 256**n - 1, 256**min(n, 254)])
    print(f"second.left_encode {v} => b{left(v)}")
    print(f"second.right_encode {v} => b{bits(digits(v) + bytes([len(digits(v))]))}")
    s, w = some(rng.randrange(300)), rng.choice([rng.randrange(1, 9), rng.randrange(1, 300)])
    z = left(w) + s
    print(f"second.encode_string b{s} => b{left(len(s))}{s}")
    print(f"second.bytepad {w} b{s} => b{z}{'0' * (-len(z) % (8 * w))}")
    s, a, b = s[:12], rng.randrange(15), rng.randrange(15)
    print(f"second.substring {a} {b} b{s} => b{s[a:b]}")
    print(f"second.bits_to_integer b{s} => {int('0' + s, 2)}")
    r, m = rng.choice([rng.randrange(1, 20), 2**rng.randrange(200) + rng.randrange(2)]), rng.randbytes(9)
    k = (r - 1).bit_length() + 128
    d = k + rng.randrange(3)
    print(f"second.k {r} => {k}\nsecond.intoRange {r} {k - 1} x{m.hex()} => fail")
    print(f"second.intoRange {r} {d} x{m.hex()} => {int(bits(hashlib.shake_128(m).digest(60))[:d], 2) % r}")
    for size, rate in (128, 168), (256, 136):
        near = lambda top: rng.choice([rng.randrange(top), rate + rng.randrange(-9, 2)])
        m, length = rng.randbytes(near(400)), near(400)
        print(f"second.cSHAKE{size} {8 * length} {x(m)} b b => x{hashlib.new(f'shake_{size}', m).hexdigest(length)}")
        key, custom, xof = rng.randbytes(4 + near(300)), rng.randbytes(rng.choice([0, near(200)])), rng.randrange(2)
        options = [f"hexkey:{key.hex()}", f"hexcustom:{custom.hex()}", f"size:{length + 1}", f"xof:{xof}"]
        tag = subprocess.run(["openssl", "mac", "-binary", *(y for o in options for y in ("-macopt", o)), f"KMAC{size}"],
                             input=m, capture_output=True, check=True).stdout
        print(f"second.KMAC{'XOF' * xof}{size} {8 * len(tag)} {x(key)} {x(m)} {x(custom)} => x{tag.hex()}")
        if cSHAKE128:
            c, t = {128: (cSHAKE128, TupleHash128), 256: (cSHAKE256, TupleHash256)}[size]
            name = rng.randbytes(rng.choice([0, near(200)]))
            print(f"second.cSHAKE{size} {8 * length} {x(m)} {x(name)} {x(custom)} => x{c._new(m, custom, name).read(length).hex()}")
            parts = [rng.randbytes(rng.choice([0, rng.randrange(80)])) for _ in range(rng.randrange(5))]
            out = t.new(digest_bytes=length + 8, custom=custom).update(*parts).digest()
            print(f"second.TupleHash{size} {8 * len(out)} {x(custom)} {' '.join(map(x, parts))} => x{out.hex()}")
