#!/usr/bin/env python3
"""Rfc8937Second.py SEED COUNT: random inputs, from hashlib and from HKDF and Ed25519 in the package cryptography."""
import hashlib, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print(*words)
x = lambda s: "x" + s.hex()
HASHES = {"SHA-1": hashes.SHA1, "SHA-224": hashes.SHA224, "SHA-256": hashes.SHA256, "SHA-384": hashes.SHA384,
          "SHA-512": hashes.SHA512, "SHA-512/256": hashes.SHA512_256, "SHA3-256": hashes.SHA3_256,
          "SHA3-512": hashes.SHA3_512}

for _ in range(int(sys.argv[2])):
    name, H = rng.choice(list(HASHES.items()))
    H = H()
    digest, L = lambda m: hashlib.new(H.name.replace("-", "_"), m).digest(), H.digest_size
    derive = lambda salt, g, tag2, n: HKDF(H, n, salt, tag2).derive(g) if n else b""
    sk, tag1, tag2, g = (rng.randbytes(k) for k in (32, rng.randrange(80), rng.randrange(40), L))
    signature = Ed25519PrivateKey.from_private_bytes(sk).sign(tag1)
    out("salt-" + name, x(signature), "=>", x(digest(signature)))
    n = rng.choice([rng.randrange(L + len(tag2)), L + len(tag2), L + len(tag2) + 1])
    for op, salt in ("same", digest(signature)), ("SHA-512", hashlib.sha512(signature).digest()):
        out(f"wrapper-Ed25519-{op}-{name}", x(sk), x(tag1), x(tag2), n, x(g), "=>",
            x(derive(salt, g, tag2, n)) if L >= n - len(tag2) else "fail")
    salt, c, n = rng.randbytes(rng.randrange(200)), rng.randrange(1, L + 9), rng.randrange(200)
    sizes = [c] * (n // c) + [n % c] * (n % c > 0)
    out("parts", n, c, "=>", *sizes)
    calls = [(j.to_bytes(8), size, rng.randbytes(L)) for j, size in enumerate(sizes)]
    words = [w for t, size, g in calls for w in (x(t), size, x(g))]
    out("concatenated-" + name, x(salt), *words, "=>", x(b"".join(derive(salt, g, t, size) for t, size, g in calls)))
    out("concatenated-" + name, x(salt), *words, "x00", 1, "fail => fail")
    out("concatenated-" + name, x(salt), *words, "x00", L + 2, x(g), "=> fail")
    k = rng.randrange(5)
    j = rng.randrange(256 ** k)
    out("counter", k, j, "=>", x(j.to_bytes(k)))
    out("counter", k, 256 ** k, "=> fail")
    run = [tuple(rng.randrange(2) for _ in range(4)) for _ in range(rng.randrange(5))]
    words = [w for g, t, s, u in run for w in (f"x0{g}", t, s, f"x0{u}")]
    out("nonce", *words, "=>", f"b{int(len(set(run)) == len(run))}")
    k = rng.randrange(len(run) + 1)
    pairs = [(u, v) for u in run[:k] for v in run[k:] if u[2] == v[2]]
    out("apart", k, *words, "=>", f"b{int(all(u[1] != v[1] and u[3] != v[3] for u, v in pairs))}",
        f"b{int(all((u[1], u[3]) != (v[1], v[3]) for u, v in pairs))}")
