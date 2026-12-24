#!/usr/bin/env python3
"""Sp800133.py SEED COUNT: vectors on random inputs from Python's integers, hashlib and hmac."""
import functools, hashlib, hmac, operator, random, sys
rng = random.Random(int(sys.argv[1]))
NAMES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
         "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-224": "sha3_224", "SHA3-256": "sha3_256",
         "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}
x = lambda s: "x" + s.hex()
b = lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
xor = lambda X: functools.reduce(operator.xor, X, 0)

def cut(name, s, n):
    """The first n bits, in the order of the hash function's standard, with zeros up to a whole byte."""
    last = s[n // 8:n // 8 + 1][:n % 8]
    keep = (1 << n % 8) - 1 if name.startswith("sha3_") else 256 - (256 >> n % 8)
    return x(s[:n // 8] + bytes(c & keep for c in last)) if n <= 8 * len(s) else "fail"

for _ in range(int(sys.argv[2])):
    k = rng.randrange(20)
    u, v, l = rng.getrandbits(k), rng.getrandbits(k), rng.choice([k, k + 1, rng.randrange(k + 1)])
    print(f"T {b(u, k)} {l} =>", b(u >> k - l, l) if l <= k else "fail")
    print(f"B {b(u, k)} {b(v, k)} => {b(u ^ v, k)}\nB fail {b(v, k)} => fail")
    print(f"supports {k} {l} => b{int(k >= l)}\npassword {l} {k} => {min(k, l)}\npassword {u} {v} => {min(u, v)}")
    for n in range(4):
        p = [rng.randrange(9) for _ in range(n)]
        for r in min(p + [k]), max(p + [0]), max(p + [0]) + 1, sum(p), sum(p) + 1, sum(p) // 2, sum(p) // 2 + 1:
            held = all(v >= r for v in p), sum(p) >= r, any(v >= r for v in p), sum(p) >= 2 * r
            print("requirements", r, *p, "=> b" + "".join(str(int(v)) for v in held))
        K = [b(rng.getrandbits(i), i) for i in (rng.randrange(9) for _ in range(n))]
        whole = "b" + "".join(s[1:] for s in K)
        kLen = len(whole) - rng.choice([0, 1, 1, 1, 2][:len(whole) + 3])
        print("concatenation", kLen, *K, "=>", whole if n >= 2 and kLen == len(whole) - 1 else "fail")
        for m in range(3):
            K, D = [rng.getrandbits(k) for _ in range(n)], [rng.choice([0, v, rng.getrandbits(k)]) for _ in range(m)]
            allowed = n >= 2 or n == 1 and xor(D) != 0
            print("exclusive-or", k, n, *(b(s, k) for s in K + D), "=>", b(xor(K + D), k) if allowed else "fail")
        print("xor-all", k, *(b(s, k) for s in K), "=>", b(xor(K), k))
    for op, name in NAMES.items():
        B, L = hashlib.new(name).block_size, hashlib.new(name).digest_size
        salt, kLen = rng.randbytes(rng.choice([0, B, B + 1, rng.randrange(B)])), rng.choice([8 * L, 8 * L + 1, rng.randrange(8 * L)])
        n, m = rng.choice([0, 1, 1, 2, 3]), rng.randrange(3)
        X = [rng.randbytes(rng.randrange(40)) for _ in range(n + m)]
        Y = rng.sample(X, n + m) + [salt] * (rng.randrange(6) == 0)
        mac = lambda X: cut(name, hmac.digest(salt, b"".join(X), name), kLen)
        print(f"hashed-{op} {x(salt)} {kLen} => {cut(name, hashlib.new(name, salt).digest(), kLen)}")
        print(f"HMAC-hash-{op} {x(salt)} {x(b''.join(X))} => {x(hmac.digest(salt, b''.join(X), name))}")
        print(f"extraction-{op} {x(salt)} {kLen} {n}", *map(x, X), "=>", mac(X) if n else "fail")
        print(f"extraction-in-order-{op} {x(salt)} {kLen} {n} {m}", *map(x, X + Y), "=>",
              mac(Y) if n and len(Y) == len(X) else "fail")
