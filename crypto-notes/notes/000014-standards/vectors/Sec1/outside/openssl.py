#!/usr/bin/env python3
"""Usage: ./openssl.py | awk '{print > ($1 ~ /(192|256|k1|163|K-233)$/ ? "../openssl.vec" : "../openssl-long.vec")}'
(OpenSSL 3.0.13, with keys that are new in each run)
Writes vectors for keys, encodings, shared secrets and signatures by the program openssl."""
import os, re, subprocess, tempfile
os.chdir(tempfile.mkdtemp())
run = lambda c, data=None: subprocess.run("openssl " + c, shell=True, input=data, capture_output=True, check=True).stdout
def part(X, *path):
    """The encoding found by descending into these components."""
    for i in path:
        X = X[2 + (X[1] & 127 if X[1] > 127 else 0):]
        for j in range(i + 1):
            head = 2 + (X[1] & 127 if X[1] > 127 else 0)
            size = head + (int.from_bytes(X[2:head], "big") if X[1] > 127 else X[1])
            X = X[size:] if j < i else X[:size]
    return X
for nist in "P-192 P-224 P-256 P-384 P-521 secp256k1 K-163 K-233 K-283 K-409 K-571 B-163 B-233 B-283 B-409 B-571".split():
    for k in "uv":
        run(f"ecparam -name {nist} -genkey -noout -out {k}")
        run(f"ec -in {k} -pubout -out {k}.pub")
    key = run("ec -in u -param_enc explicit -outform DER")
    d, seed = int(part(key, 1)[2:].hex(), 16), part(key, 2, 0, 2)
    seed = "".join(f"{b:08b}" for b in seed[-20:]) if seed[-23:-20] == b"\3\x15\0" else ""
    print(f"asn1-key-{nist} {d} x{part(key, 2, 0, 1).hex()} b{seed} => x{key.hex()}")
    short, long = (part(run(f"ec -in v -pubout -outform DER -conv_form {f}"), 1) for f in ("compressed", "uncompressed"))
    short, long = short[3:], long[4 if long[1] > 127 else 3:]
    l = len(long) // 2
    x, y = int(long[1:l + 1].hex(), 16), int(long[l + 1:].hex(), 16)
    print(f"encode-{nist} {x} {y} => x{short.hex()} x{long.hex()}\ndecode-{nist} x{short.hex()} => 1 {x} {y}")
    z = [int(run(f"pkeyutl -derive -inkey u -peerkey v.pub -pkeyopt ecdh_cofactor_mode:{c}").hex(), 16) for c in (0, 1)]
    print(f"dh-{nist} {d} {x} {y} => {z[0]} {z[1]}")
    print(f"verify-der-{nist} 2 {x} {y} x616263 x{run('dgst -sha256 -sign v', b'abc').hex()} => 1")
