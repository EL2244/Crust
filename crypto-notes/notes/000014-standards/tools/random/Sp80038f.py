#!/usr/bin/env python3
"""Sp80038f.py SEED COUNT [DOC]: vectors on random inputs from the package cryptography and from the program openssl,
which takes any initial value and either transformation. DOC may be Rfc3394 or Rfc5649."""
import random, subprocess, sys
from cryptography.hazmat.primitives import keywrap
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
doc = (sys.argv + ["Sp80038f"])[3]
x = lambda s: "x" + s.hex()
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
OPS = {"Sp80038f": {op: [op + " 0"] for op in ("KW-AE", "KW-AD", "KWP-AE", "KWP-AD")},
       "Rfc3394": {"KW-AE": ["wrap", "wrapIndexed"], "KW-AD": ["unwrap", "unwrapIndexed"]},
       "Rfc5649": {"KWP-AE": ["extendedWrap"], "KWP-AD": ["extendedUnwrap"]}}[doc]

def out(op, k, a, result):
    for name in OPS.get(op, []):
        print(name, x(k), x(a), "=>", result)

def openssl(mode, k, iv, p):
    return subprocess.run(["openssl", "enc", f"-AES-{8 * len(k)}-{mode}", "-K", k.hex(), "-iv", iv.hex()],
                          input=p, capture_output=True, check=True).stdout

def attempt(f, *args):
    try:
        return x(f(*args))
    except keywrap.InvalidUnwrap:
        return "fail"

ICV1, ICV2 = bytes.fromhex("a6a6a6a6a6a6a6a6"), bytes.fromhex("a65959a6")
for _ in range(int(sys.argv[2])):
    k, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(8)
    p = rng.randbytes(8 * rng.choice([2, 3, rng.randrange(2, 12)]))
    q = rng.randbytes(rng.choice([1, 7, 8, 9, 16, rng.randrange(1, 70)]))
    c, d = keywrap.aes_key_wrap(k, p), keywrap.aes_key_wrap_with_padding(k, q)
    out("KW-AE", k, p, x(c))
    out("KWP-AE", k, q, x(d))
    for e in c, flip(c), d + bytes(8), openssl("WRAP", k, flip(ICV1), p):
        out("KW-AD", k, e, attempt(keywrap.aes_key_unwrap, k, e))
    # Each length indicator near the padded length, on data that ends in z zero octets, and one wrong bit.
    n, z = rng.choice([1, 2, 3]), rng.randrange(10)
    data = (bytes(rng.randrange(1, 256) for _ in range(8 * n)) + bytes(z))[-8 * n:]
    heads = [ICV2 + m.to_bytes(4) for m in range(max(0, 8 * n - 9), 8 * n + 3)] + [flip(ICV2 + (8 * n).to_bytes(4))]
    ecb = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update
    for e in [d, flip(d), c] + [ecb(h + data) if n == 1 else openssl("WRAP", k, h, data) for h in heads]:
        out("KWP-AD", k, e, attempt(keywrap.aes_key_unwrap_with_padding, k, e))
    c = openssl("WRAP", k, iv, p)
    if doc == "Rfc3394":
        for i in "", "Indexed":
            print(f"wrap{i} {x(k)} {x(iv)} {x(p)} => {x(c)}\nunwrap{i} {x(k)} {x(iv)} {x(c)} => {x(p)}")
        print(f"unwrapRegisters {x(k)} {x(c)} => {x(iv + p)}")
    if doc == "Sp80038f":
        for a, b, inv, s, c in [("W", "W-1", 0, iv + p, c), ("W", "W-1", 1, iv + p, openssl("WRAP-INV", k, iv, p)),
                                ("KW-AE", "KW-AD", 1, p, openssl("WRAP-INV", k, ICV1, p)),
                                ("KWP-AE", "KWP-AD", 1, q, openssl("WRAP-PAD-INV", k, ICV2, q))]:
            print(f"{a} {inv} {x(k)} {x(s)} => {x(c)}\n{b} {inv} {x(k)} {x(c)} => {x(s)}")
