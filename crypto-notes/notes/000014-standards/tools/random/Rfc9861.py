#!/usr/bin/env python3
"""Rfc9861.py SEED COUNT: vectors on random inputs from Python's own operations on bytes and, if it is installed,
PyCryptodome, which has TurboSHAKE128, TurboSHAKE256, KT128 and the sponge on 12 rounds at any rate."""
import random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash import KangarooTwelve, TurboSHAKE128, TurboSHAKE256
    from Crypto.Hash.TurboSHAKE128 import TurboSHAKE
except ImportError:
    TurboSHAKE = None

def show(v):
    return "x" + v.hex() if isinstance(v, bytes) else str(v)

def line(op, args, *out, both=False):
    for p in ("", "A.")[:1 + both]:
        print(p + op, *map(show, args), "=>", *map(show, out))

def encode(x):
    n = (x.bit_length() + 7) // 8
    return x.to_bytes(n, "big") + bytes([n]) if n < 256 else "fail"

def encodings(x):
    for p in "", "Pseudocode.":
        line(p + "length_encode", [x], encode(x))

for x in (1, 255, 256, 256 ** 254, 256 ** 255 - 1, 256 ** 255):
    encodings(x)
for n in (0, 1, 8191, 8192, 8193, 16384, 16385):
    s = bytes(i % 251 for i in range(n))
    line("chunks", [n], *(s[i:i + 8192] for i in range(0, n, 8192)))
for _ in range(int(sys.argv[2])):
    x, s, t = rng.getrandbits(rng.randrange(2040)), rng.randbytes(9), rng.randbytes(9)
    n, m = rng.randrange(11), rng.randrange(11)
    encodings(x)
    line("smallest", [x >> 1990, n], max(n, ((x >> 1990).bit_length() + 7) // 8))
    line("digits", [x, s], encode(x)[:-1] + s)
    line("merge", [s[:n], t[:m]], s[:n] + t[:m] + encode(len(t[:m])))
    line("slice", [s, n, m], s[n:m] if n <= m <= 9 else "fail")
    line("slice", [s, n], s[n:] if n <= 9 else "fail")
    line("and", [s, t], bytes(a & b for a, b in zip(s, t)))
    line("not", [s], bytes(255 - a for a in s))
    y, w = rng.randrange(301), int.from_bytes(s[:8], "little")
    line("ROL64", [s[:8], y], ((w << y % 64 | w >> 64 - y % 64) % 2 ** 64).to_bytes(8, "little"))
    p = bytearray(s[:n] + t[:1]); p += bytes(-len(p) % (m + 1)); p[-1] ^= 0x80
    line("pad", [m + 1, s[:n], t[:1]], bytes(p))
    if TurboSHAKE:
        r, D = 8 * rng.randrange(1, 25), rng.randrange(1, 128)
        size = lambda r: rng.choice([rng.randrange(400), r * rng.randrange(1, 3) + rng.randrange(-2, 2)])
        M, L = rng.randbytes(size(r)), size(r)
        line("TurboSHAKE", [r, M, bytes([D]), L], TurboSHAKE(200 - r, D, M).read(L), both=True)
        for k, r, f in (128, 168, TurboSHAKE128), (256, 136, TurboSHAKE256):
            M, L = rng.randbytes(size(r)), size(r)
            line(f"TurboSHAKE{k}", [M, bytes([D]), L], f.new(data=M, domain=D).read(L), both=True)
        M, C = rng.randbytes(rng.choice([size(168), size(8192)])), rng.randbytes(size(256))
        line("KT128", [M, C, L], KangarooTwelve.new(data=M, custom=C).read(L), both=True)
