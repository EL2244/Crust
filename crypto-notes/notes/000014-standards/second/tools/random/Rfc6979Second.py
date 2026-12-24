#!/usr/bin/env python3
"""Rfc6979Second.py SEED COUNT: DSA from PyCryptodome, and small groups, where k is often refused, from Python's hmac."""
import hashlib, hmac, random, sys
from Crypto.Hash import SHA1, SHA256, SHA512
from Crypto.PublicKey import DSA
from Crypto.Signature import DSS
from Crypto.Util.number import getPrime, isPrime
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
be = lambda s: int.from_bytes(s, "big")

def candidates(name, q, seed):
    """The outputs of HMAC_DRBG, as in 3.3."""
    mac = lambda K, V: hmac.digest(K, V, name)
    n = hashlib.new(name).digest_size
    K, V = bytes(n), b"\1" * n
    for octet in b"\0", b"\1":
        K = mac(K, V + octet + seed); V = mac(K, V)
    while True:
        T = b""
        while 8 * len(T) < q.bit_length():
            V = mac(K, V); T += V
        yield be(T) >> 8 * len(T) - q.bit_length()
        K = mac(K, V + b"\0"); V = mac(K, V)

def group(bits):
    while True:
        q = getPrime(bits, rng.randbytes)
        for c in range(2, 99, 2):
            if isPrime(p := c * q + 1) and (g := pow(2, c, p)) != 1:
                return p, q, g

key = DSA.generate(1024, rng.randbytes)
for _ in range(int(sys.argv[2])):
    name, H = rng.choice([("SHA-1", SHA1), ("SHA-256", SHA256), ("SHA-512", SHA512)])
    m, lower = rng.randbytes(rng.randrange(99)), name.replace("-", "").lower()
    s = DSS.new(key, "deterministic-rfc6979").sign(H.new(m))
    r, s, h = be(s[:20]), be(s[20:]), be(H.new(m).digest()[:20])
    print(f"DSA-{name} {key.p} {key.q} {key.g} {key.x} {x(m)} => {key.y} {(h + key.x * r) * pow(s, -1, key.q) % key.q} {r} {s}")
    p, q, g = group(rng.choice([3, 4, 8, 9, 170]))
    n, d, h1, extra = q.bit_length(), rng.randrange(1, q), H.new(m).digest(), rng.randbytes(rng.randrange(9))
    h = be(h1) >> max(0, 8 * len(h1) - n)
    seed = d.to_bytes((n + 7) // 8, "big") + (h % q).to_bytes((n + 7) // 8, "big")
    r = lambda k: pow(g, k, p) % q
    if any(r(k) and (h + d * r(k)) % q for k in range(1, min(q, 99))):
        k = next(k for k in candidates(lower, q, seed) if 0 < k < q and r(k) and (h + d * r(k)) % q)
        print(f"DSA-{name} {p} {q} {g} {d} {x(m)} => {pow(g, d, p)} {k} {r(k)} {(h + d * r(k)) * pow(k, -1, q) % q}")
    if (h + d) % q:
        print(f"additional-{name} {q} {d} {x(m)} {x(extra)} =>", next(k for k in candidates(lower, q, seed + extra) if 0 < k < q))
    q, blen = rng.randrange(1, 2**rng.randrange(1, 30) + 1), rng.randrange(40)
    b, n = rng.getrandbits(blen), q.bit_length()
    z = b >> max(0, blen - n)
    print(f"conversions {q} b{format(b + 2**blen, 'b')[1:]} => {n} {-(-n // 8) * 8} {z} {z} {x((z % q).to_bytes((n + 7) // 8, 'big'))}")
