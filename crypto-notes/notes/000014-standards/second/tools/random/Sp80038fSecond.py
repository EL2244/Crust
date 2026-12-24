#!/usr/bin/env python3
"""Sp80038fSecond.py SEED COUNT [DOC]: vectors on random inputs from the package cryptography and from the program
openssl, which wraps with any initial value."""
import random, ssl, subprocess, sys
from cryptography.hazmat.primitives import keywrap as kw
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
doc = (sys.argv + ["Sp80038f"])[3]
x = lambda s: "x" + s.hex()
out = lambda d, *words: d == doc and print("second." + " ".join(map(str, words)))
ecb = lambda key, block: Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(block)

def wrap(key, p, iv):
    return subprocess.run(["openssl", "enc", f"-id-aes{8 * len(key)}-wrap", "-K", key.hex(), "-iv", iv.hex()],
                          input=p, capture_output=True, check=True).stdout

def attempt(f, *args):
    try:
        return x(f(*args))
    except (kw.InvalidUnwrap, ValueError):
        return "fail"

for n in (128, 192, 256):
    for d, pad in (("Rfc3394", ""), ("Rfc5649", "-pad")):
        out(d, f"id-wrap{pad}", n, "=>", *ssl._ASN1Object.fromname(f"id-aes{n}-wrap{pad}").oid.split("."))

for _ in range(int(sys.argv[2])):
    key, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(8)
    p = rng.randbytes(8 * rng.choice([2, 3, rng.randrange(2, 9), 44]))
    c, default = wrap(key, p, iv), kw.aes_key_wrap(key, p)
    out("Sp80038f", "W 0", x(key), x(iv + p), "=>", x(c))
    out("Sp80038f", "W-1 0", x(key), x(c), "=>", x(iv + p))
    out("Sp80038f", "KW-AE 0", x(key), x(p), "=>", x(default))
    for i in ("", "Indexed."):
        out("Rfc3394", i + "wrap", x(key), x(p), x(iv), "=>", x(c))
        out("Rfc3394", i + "unwrap", x(key), x(c), x(iv), "=>", x(p))
        out("Rfc3394", i + "registers", x(key), x(c), "=>", x(iv), x(p))
        out("Rfc3394", i + "wrap", x(key), x(p), "=>", x(default))
    near = (0xA6A6A6A6A6A6A6A6 ^ 1 << rng.randrange(64)).to_bytes(8)
    for d in (default, c, wrap(key, p, near), default[:-1], default[:16]):
        out("Sp80038f", "KW-AD 0", x(key), x(d), "=>", attempt(kw.aes_key_unwrap, key, d))
        for i in ("", "Indexed."):
            out("Rfc3394", i + "unwrap", x(key), x(d), "=>", attempt(kw.aes_key_unwrap, key, d))
    out("Rfc3394", "AES", x(key), x(p[:16]), "=>", x(ecb(key, p[:16])))
    out("Rfc3394", "AES-1", x(key), x(ecb(key, p[:16])), "=>", x(p[:16]))
    w = rng.randrange(1, 200)
    j, v = rng.randrange(w + 1), rng.getrandbits(w)
    out("Rfc3394", "MSB-LSB", j, w, v, "=>", v >> w - j, v % 2**j)

    q = rng.randbytes(rng.choice([1, 7, 8, 9, 15, 16, 17, rng.randrange(1, 70)]))
    c = kw.aes_key_wrap_with_padding(key, q)
    out("Sp80038f", "KWP-AE 0", x(key), x(q), "=>", x(c))
    out("Rfc5649", "wrap-pad", x(key), x(q), "=>", x(c))
    # Each length indicator near the padded length, on data that ends in z zero octets, and a wrong constant.
    n, z = rng.choice([1, 2, 3]), rng.randrange(10)
    data = (bytes(rng.randrange(1, 256) for _ in range(8 * n)) + bytes(z))[-8 * n:]
    heads = [0xA65959A6 << 32 | m for m in range(max(0, 8 * n - 9), 8 * n + 3)]
    heads += [(0xA65959A6 << 32 | 8 * n) ^ 1 << rng.randrange(6, 64)]
    for d in [c, c[:-1], c[:8]] + [ecb(key, h.to_bytes(8) + data) if n == 1 else wrap(key, data, h.to_bytes(8)) for h in heads]:
        want = attempt(kw.aes_key_unwrap_with_padding, key, d)
        out("Sp80038f", "KWP-AD 0", x(key), x(d), "=>", want)
        out("Rfc5649", "unwrap-pad", x(key), x(d), "=>", want)
