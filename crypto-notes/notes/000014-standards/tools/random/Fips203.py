#!/usr/bin/env python3
"""Fips203.py SEED COUNT: vectors on random inputs. ML-KEM-768 and ML-KEM-1024 are compared with the package
cryptography, if it is installed, and the hash functions with hashlib. No outside implementation exposes the
other functions, so they are computed here from the mathematics that the text gives for them."""
import hashlib, math, random, sys
from fractions import Fraction
rng = random.Random(int(sys.argv[1]))
try:
    from cryptography.hazmat.primitives.asymmetric import mlkem
except ImportError:
    mlkem = None

q = 3329
x = lambda s: "x" + s.hex()
a = lambda *fs: x(b"".join(c.to_bytes(2, "little") for f in fs for c in f))
poly = lambda m=q: [rng.choice([rng.randrange(m), rng.randrange(m), 0, m - 1]) for _ in range(256)]
nearest = lambda r: math.floor(r + Fraction(1, 2))
rev = lambda i: int(format(i, "07b")[::-1], 2)
gamma = [pow(17, 2 * rev(i) + 1, q) for i in range(128)]
pack = lambda d, f: sum(c << d * i for i, c in enumerate(f)).to_bytes(32 * d, "little")
unpack = lambda d, s: [int.from_bytes(s, "little") >> d * i & (1 << d) - 1 for i in range(8 * len(s) // d)]
ntt = lambda f: [sum(c * pow(g, j, q) for j, c in enumerate(f[e::2])) % q for g in gamma for e in (0, 1)]
add = lambda *fs: [sum(c) % q for c in zip(*fs)]

def product(f, g):
    """The product in R_q."""
    h = [0] * 512
    for i, c in enumerate(f):
        for j, d in enumerate(g):
            h[i + j] += c * d
    return [(h[i] - h[i + 256]) % q for i in range(256)]

for _ in range(int(sys.argv[2])):
    s, t, m = rng.randbytes(32), rng.randbytes(rng.randrange(200)), rng.randrange(200)
    i, j = sorted(rng.randrange(len(t) + 1) for _ in "ij")
    print(f"slice {x(t)} {i} {j} => {x(t[i:j])}")
    print(f"round {m - 100} {i % 7 + 1} => {nearest(Fraction(m - 100, i % 7 + 1))}\nBitRev7 {m % 128} => {rev(m % 128)}")
    eta, g = rng.choice([2, 3]), hashlib.sha3_512(t).digest()
    print(f"PRF {eta} {x(s)} {x(bytes([m]))} => {x(hashlib.shake_256(s + bytes([m])).digest(64 * eta))}")
    print(f"H {x(t)} => {x(hashlib.sha3_256(t).digest())}\nJ {x(t)} => {x(hashlib.shake_256(t).digest(32))}")
    print(f"G {x(t)} => {x(g[:32])} {x(g[32:])}")
    print(f"SHAKE128example {x(t[:i])} {x(t[i:])} {x(s)} {m + 1} {j + 1} 3 => {x(hashlib.shake_128(t + s).digest(m + j + 5))}")
    bits = "b" + "".join(map(str, unpack(1, s[:m % 9])))
    print(f"BitsToBytes {bits} => {x(s[:m % 9])}\nBytesToBits {x(s[:m % 9])} => {bits}")
    for d in range(12):
        c, y = rng.randrange(q), rng.randrange(2**d)
        print(f"Compress {d} {c} => {nearest(Fraction(2**d * c, q)) % 2**d}")
        print(f"Decompress {d} {y} => {nearest(Fraction(q * y, 2**d))}")
    d, k = rng.randrange(1, 13), rng.randrange(1, 4)
    mod = q if d == 12 else 2**d
    F, B = [poly(mod) for _ in range(k)], rng.randbytes(32 * d * k)
    print(f"ByteEncode {d} {a(F[0])} => {x(pack(d, F[0]))}")
    print(f"ByteEncode {d} {k} {a(*F)} => {x(b''.join(pack(d, f) for f in F))}")
    print(f"ByteDecode {d} {x(B[:32 * d])} => {a([c % mod for c in unpack(d, B[:32 * d])])}")
    print(f"ByteDecode {d} {k} {x(B)} => {a([c % mod for c in unpack(d, B)])}")
    B = rng.randbytes(34)
    for op, j in ((".while", 255), (".while", 254), ("", 0)):
        below = [c for c in unpack(12, hashlib.shake_128(B).digest(840)) if c < q]
        print(f"SampleNTT{op} {x(B)} {j or ''} => {a([0] * j + below[:256 - j])}")
    B = rng.randbytes(64 * eta)
    w = [bin(c).count("1") for c in unpack(eta, B)]
    print(f"SamplePolyCBD {eta} {x(B)} => {a([(u - v) % q for u, v in zip(w[::2], w[1::2])])}")
    f, g = poly(), poly()
    print(f"NTT {a(f)} => {a(ntt(f))}\nNTTinv {a(ntt(f))} => {a(f)}")
    print(f"MultiplyNTTs {a(ntt(f))} {a(ntt(g))} => {a(ntt(product(f, g)))}")
    a0, a1, b0, b1, c = (rng.randrange(q) for _ in range(5))
    print(f"BaseCaseMultiply {a0} {a1} {b0} {b1} {c} => {(a0 * b0 + a1 * b1 * c) % q} {(a0 * b1 + a1 * b0) % q}")
    if _ % 10 == 0:
        # Random strings fail the modulus check and the hash check.
        print(f"ML-KEM-512.Encaps {x(rng.randbytes(800))} {x(s)} => fail")
        print(f"ML-KEM-512.Decaps {x(rng.randbytes(1632))} {x(rng.randbytes(768))} => fail")
        A, u, v = [[poly(), poly()], [poly(), poly()]], [poly(), poly()], [poly(), poly()]
        dot = lambda r, c: ntt(add(*map(product, r, c)))
        print(f"scale 2 {a(ntt(f))} {a(*map(ntt, u))} => {a(*(ntt(product(f, e)) for e in u))}")
        print(f"products 2 {a(*map(ntt, A[0] + A[1]))} {a(*map(ntt, u))} {a(*map(ntt, v))} =>",
              a(*(dot(r, u) for r in A)), a(*(dot(r, u) for r in zip(*A))), a(dot(u, v)))
    if mlkem and _ % 5 == 0:
        for p in (768, 1024):
            seed = rng.randbytes(64)
            key = getattr(mlkem, f"MLKEM{p}PrivateKey").from_seed_bytes(seed)
            K, c = key.public_key().encapsulate()
            bad = bytearray(c)
            bad[rng.randrange(len(c))] ^= 1 << rng.randrange(8)
            for c, K in ((c, K), (bytes(bad), key.decapsulate(bytes(bad)))):
                print(f"ML-KEM-{p}.Decaps-seed {x(seed)} {x(c)} => {x(key.public_key().public_bytes_raw())} {x(K)}")
