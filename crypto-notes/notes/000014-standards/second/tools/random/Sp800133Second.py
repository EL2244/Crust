#!/usr/bin/env python3
"""Sp800133Second.py SEED COUNT: random inputs, from Python's strings, hashlib and hmac."""
import hashlib, hmac, random, sys
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print(*words)
string = lambda n: "".join(rng.choice("01") for _ in range(n))
b = lambda s: "b" + s
bit = lambda *ps: " ".join(f"b{int(p)}" for p in ps)
def xor(n, strings):
    return "".join(str([s[i] for s in strings].count("1") & 1) for i in range(n))
HASHES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
          "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-224": "sha3_224", "SHA3-256": "sha3_256",
          "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}

for _ in range(int(sys.argv[2])):
    n = rng.randrange(200)
    s, v, l = string(n), string(n), rng.randrange(n + 1)
    out("T", b(s), l, "=>", b(s[:l]))
    out("T", b(s), n + 1, "=> fail")
    out("B", b(s), b(v), "=>", *[b(xor(n, [s, v]))] * 2)
    u, w = [rng.randbytes(n // 8) for _ in "01"], [string(n // 8 * 8) for _ in "01"]
    out("randomValues", *(y for p in zip(u, w) for y in ("x" + p[0].hex(), b(p[1]))), "=>",
        *("x" + (int.from_bytes(p) ^ int("0" + q, 2)).to_bytes(n // 8).hex() for p, q in zip(u, w)), "fail")
    for n in range(4):
        keys = [string(rng.randrange(70)) for _ in range(n)]
        whole = "".join(keys)
        out("concatenate", len(whole), n, 0, *map(b, keys), "=>", b(whole) if n >= 2 else "fail")
        out("concatenate", len(whole) + rng.choice([-1, 1]) % (len(whole) + 2), n, 0, *map(b, keys), "=> fail")
        for m in range(4):
            k = rng.choice([1, 2, rng.randrange(300)])
            keys, data = [string(k) for _ in range(n)], [string(k) for _ in range(m)]
            ok = n >= 1 and n + m >= 2 and (n > 1 or "1" in xor(k, data))
            out("xor", k, n, m, *map(b, keys + data), "=>", b(xor(k, keys + data)) if ok else "fail")
            if n + m:
                items = keys + data
                items[rng.randrange(n + m)] += "0"
                out("xor", k, n, m, *map(b, items), "=> fail")
    name, py = rng.choice(list(HASHES.items()))
    bits = lambda x: "".join(f"{c:08b}"[::-1 if "SHA3" in name else 1] for c in x)
    L, text, salt = 8 * hashlib.new(py).digest_size, rng.randbytes(rng.randrange(300)), rng.randbytes(rng.randrange(200))
    for k in 0, rng.randrange(L), L, L + 1:
        out("hashedV-" + name, b(bits(text)), k, "=>", b(bits(hashlib.new(py, text).digest())[:k]) if k <= L else "fail")
        n, m = rng.randrange(4), rng.randrange(4)
        if n + m:
            cuts = [0, *sorted(rng.randrange(8 * len(text) + 1) for _ in range(n + m - 1)), 8 * len(text)]
            parts = [bits(text)[i:j] for i, j in zip(cuts, cuts[1:])]
            key = b(bits(hmac.digest(salt, text, py))[:k]) if k <= L and n else "fail"
            out("extract-" + name, k, "x" + salt.hex(), n, m, *map(b, parts), "=>", key)
            order = rng.sample(range(n + m), n + m)
            items = [parts[order.index(i)] for i in range(n + m)]
            out("extract-ordered-" + name, k, "x" + salt.hex(), n, m, *order, *map(b, items), "=>", key)
            if n + m > 1:
                out("extract-ordered-" + name, k, "x" + salt.hex(), n, m, order[1], *order[1:], *map(b, items), "=> fail")
    level = lambda: rng.choice([112, 128, 192, 256]) + rng.choice([-1, 0, 0, 1])
    r, h = level(), [level() for _ in range(rng.randrange(2, 6))]
    out("history", r, *h, "=>", min(h), bit(min(h) >= r))
    s, n = level(), rng.choice([level(), 2 * level()])
    out("uses", s, n, "=>", bit(n in (128, 192, 256) and n >= s, n == 2 * s))
    x = [level() for _ in range(4)]
    out("generator", *x, "=>", bit(x[0] >= x[2], x[1] >= x[3]))
    out("password", *x[:3], "=>", bit(x[2] <= min(x[:2])))
    n = rng.randrange(4)
    ss, e = [level() for _ in range(n)], [rng.choice([56, 64, 128, 256]) + rng.choice([-1, 0]) for _ in range(n)]
    s, t, mac = rng.choice([0, level()]), rng.choice([112, 128, 256]), level()
    each = all(y >= s for y in ss)
    out("suffices", s, t, mac, n, *ss, *e, "=>", bit(each and sum(e) >= t, each and any(y >= t for y in e),
        each and mac >= s and sum(e) >= t, sum(e) >= 2 * t))
