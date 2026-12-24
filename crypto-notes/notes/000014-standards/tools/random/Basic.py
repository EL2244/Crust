#!/usr/bin/env python3
"""Basic.py SEED COUNT: vectors for Standards.Basic from Python's integers."""
import random, sys
rng = random.Random(int(sys.argv[1]))
x, b = lambda s: "x" + s.hex(), lambda v, n: format(v, f"0{n}b") if n else ""
for _ in range(int(sys.argv[2])):
    m, n, k = rng.randrange(-99, 99), rng.randrange(1, 12), rng.randrange(9)
    s, t, v = rng.randbytes(k), rng.randbytes(k), rng.getrandbits(80)
    msb, lsb = "".join(b(c, 8) for c in s), "".join(b(c, 8)[::-1] for c in s)
    print(f"mod {m} {n} => {m % n}\nceilDiv {abs(m)} {n} => {-(-abs(m) // n)}")
    print(f"bits {k} => b01 b{'0' * k}")
    print(f"fromTo {m} {m + k - 2} =>", *range(m, m + k - 1))
    print(f"between {n} {max(0, n + k - 3)} =>", *range(n, max(0, n + k - 3) + 1))
    print(f"blocks {n} {x(s + t)} =>", *(x((s + t)[n * i:n * i + n]) for i in range(2 * k // n)))
    print(f"xor {x(s)} {x(t)} => {x(bytes(c ^ d for c, d in zip(s, t)))}")
    print(f"xor b{b(v, 80)[:k]} b{msb[:k]} => b{''.join('01'[c != d] for c, d in zip(b(v, 80), msb[:k]))}")
    print(f"natOf {x(s)} => {int.from_bytes(s, 'little')} {int.from_bytes(s, 'big')}")
    print(f"natOf b{b(v, 80)[:n]} => {int(b(v, 80)[:n][::-1], 2)} {int(b(v, 80)[:n], 2)}")
    print(f"bitsOfNat {n} {v} => b{b(v % 2**n, n)[::-1]} b{b(v % 2**n, n)}")
    print(f"bytesOfNat {k} {v} => {x((v % 256**k).to_bytes(k, 'little'))} {x((v % 256**k).to_bytes(k, 'big'))}")
    print(f"ofBits {x(s)} => x{(2 * (s + bytes(1))[0] + 1) % 256:02x} x{128 + (s + bytes(1))[0] // 2:02x}")
    print(f"bitsOfBytes {x(s)} => b{lsb} b{msb}")
    print(f"bytesOfBits b{msb} => {x(bytes(int(b(c, 8)[::-1], 2) for c in s))} {x(s)}")
