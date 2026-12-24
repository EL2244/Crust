#!/usr/bin/env python3
"""Fips205Second.py SEED COUNT: vectors on random inputs from Python's integers, hashlib and hmac."""
import hashlib, hmac, random, sys
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
x = lambda *s: " ".join(str(b) if isinstance(b, int) else "x" + b.hex() for b in s)
sha = lambda name, s: hashlib.new(name, s).digest()
mgf = lambda name, s, l: b"".join(sha(name, s + c.to_bytes(4, "big")) for c in range(l // 32 + 1))[:l]
fields = {"": dict(LayerAddress=(0, 4), TreeAddress=(4, 16), TypeAndClear=(16, 20), KeyPairAddress=(20, 24),
                   ChainAddress=(24, 28), TreeHeight=(24, 28), HashAddress=(28, 32), TreeIndex=(28, 32)),
          "c.": dict(LayerAddress=(0, 1), TreeAddress=(1, 9), TypeAndClear=(9, 10), KeyPairAddress=(10, 14),
                     ChainAddress=(14, 18), TreeHeight=(14, 18), HashAddress=(18, 22), TreeIndex=(18, 22))}
hashes = "sha256 sha384 sha512 sha224 sha512_224 sha512_256 sha3_224 sha3_256 sha3_384 sha3_512".split()

for _ in range(int(sys.argv[2])):
    n, s = rng.randrange(40), rng.randbytes(rng.randrange(40))
    v = int.from_bytes(s, "big")
    i, j = sorted(rng.randrange(len(s) + 1) for _ in "ij")
    print(f"slice {x(s, i, j)} => {x(s[i:j])}\ntoInt {x(s)} => {v}\ntoByte {v} {n} => {x((v % 256**n).to_bytes(n, 'big'))}")
    b = rng.randrange(1, 27)
    count = rng.choice([8 * len(s) // b, rng.randrange(8 * len(s) // b + 1)])
    print(f"base_2b {x(s, b, count)} =>", *((v >> 8 * len(s) - b * (t + 1)) % 2**b for t in range(count)))
    n, lgw = rng.randrange(1, 70), rng.randrange(1, 17)
    print(f"gen_len2 {n} {lgw} => {((-(-8 * n // lgw) * (2**lgw - 1)).bit_length() - 1) // lgw + 1}")
    m, n = rng.randrange(5), rng.randrange(1, 5)
    s = rng.randbytes(m * n)
    print(f"strings {x(s, m, n)} =>", x(*(s[t:t + n] for t in range(0, m * n, n))))
    for c, size in ("", 32), ("c.", 22):
        A = rng.randbytes(size)
        for name, (i, j) in fields[c].items():
            v = rng.randbytes(j - i)
            rest = bytes(12) if name == "TypeAndClear" else A[j:]
            print(f"{c}set{name} {x(A, int.from_bytes(v, 'big'))} => {x(A[:i] + v + rest)}")
        print(f"{c}getKeyPairAddress {x(A)} => {int.from_bytes(A[-12:-8], 'big')}")
        print(f"{c}getTreeIndex {x(A)} => {int.from_bytes(A[-4:], 'big')}")
    A, M, K, l = rng.randbytes(32), rng.randbytes(rng.randrange(300)), rng.randbytes(rng.randrange(200)), rng.randrange(200)
    Ac = A[3:4] + A[8:16] + A[19:20] + A[20:32]
    print(f"compress {x(A)} => {x(Ac)}")
    for bits in "256", "512":
        print(f"MGF1-SHA-{bits} {x(M, l)} => {x(mgf('sha' + bits, M, l))}")
        print(f"HMAC-SHA-{bits} {x(K, M)} => {x(hmac.digest(K, M, 'sha' + bits))}")
    digests = [sha(h, M) for h in hashes] + [hashlib.shake_128(M).digest(32), hashlib.shake_256(M).digest(64)]
    for arc, digest in enumerate(digests, 1):
        print(f"PH {x(arc, M)} => {x(bytes.fromhex('06096086480165030402') + bytes([arc]), digest)}")
    name, n, m = rng.choice([("128s", 16, 30), ("128f", 16, 34), ("192s", 24, 39), ("192f", 24, 42), ("256s", 32, 47), ("256f", 32, 49)])
    a, b, c, l = rng.randbytes(n), rng.randbytes(n), rng.randbytes(n), rng.randrange(70)
    big, block = ("sha256", 64) if n == 16 else ("sha512", 128)
    shake, long = lambda s, size=n: hashlib.shake_256(s).digest(size), rng.randbytes(l * n)
    for op, args, one, two in (
            ("H_msg", (a, b, c, M), shake(a + b + c + M, m), mgf(big, a + b + sha(big, a + b + c + M), m)),
            ("PRF", (a, b, A), shake(a + A + b), sha("sha256", a + bytes(64 - n) + Ac + b)[:n]),
            ("PRF_msg", (a, b, M), shake(a + b + M), hmac.digest(a, b + M, big)[:n]),
            ("F", (a, A, b), shake(a + A + b), sha("sha256", a + bytes(64 - n) + Ac + b)[:n]),
            ("H", (a, A, b + c), shake(a + A + b + c), sha(big, a + bytes(block - n) + Ac + b + c)[:n]),
            ("T", (l, a, A, long), shake(a + A + long), sha(big, a + bytes(block - n) + Ac + long)[:n])):
        print(f"SLH-DSA-SHAKE-{name}.{op} {x(*args)} => {x(one)}\nSLH-DSA-SHA2-{name}.{op} {x(*args)} => {x(two)}")
