#!/usr/bin/env python3
"""Usage: ./openssl.py Sp80038f|Rfc3394|Rfc5649 > ../../DOC/openssl.vec (OpenSSL 3.0.13)
Wraps pseudorandom strings with the program openssl, which takes any initial value. The verdicts on strings with a
wrong initial value, length indicator or padding are written from the text."""
import random, subprocess, sys
rng, doc = random.Random(38), sys.argv[1]  # the Mersenne Twister
x = lambda s: "x" + s.hex()
key = lambda: rng.randbytes(rng.choice([16, 24, 32]))
run = lambda *args, input=None: subprocess.run(["openssl", *args], input=input, capture_output=True, check=True).stdout
enc = lambda mode, k, p, *iv: run("enc", f"-AES-{8 * len(k)}-{mode}", "-K", k.hex(), *iv, input=p)
W = lambda k, s, mode="WRAP": enc(mode, k, s[8:], "-iv", s[:8].hex()) if len(s) > 16 else enc("ECB", k, s, "-nopad")

def out(line, *docs):
    if doc in docs:
        print(line)

out("# W and its inverse on arbitrary strings, whose first semiblock is OpenSSL's initial value.", "Sp80038f")
out("# Initial values other than the default.", "Rfc3394")
for n in 2, 2, 3, 4, 5, 9, 43:
    for inverse, mode in enumerate(["WRAP", "WRAP-INV"]):
        k, iv, p = key(), rng.randbytes(8), rng.randbytes(8 * n)
        c = W(k, iv + p, mode)
        out(f"W {inverse} {x(k)} {x(iv + p)} => {x(c)}\nW-1 {inverse} {x(k)} {x(c)} => {x(iv + p)}", "Sp80038f")
        if not inverse:
            for op, a, b in ("wrap", f"{x(iv)} {x(p)}", x(c)), ("unwrap", f"{x(iv)} {x(c)}", x(p)), ("unwrap", x(c), "fail"):
                out(f"{op} {x(k)} {a} => {b}\n{op}Indexed {x(k)} {a} => {b}", "Rfc3394")
            out(f"unwrapRegisters {x(k)} {x(c)} => {x(iv + p)}", "Rfc3394")

out("# An integrity check value that is wrong in its first or its last bit.", "Sp80038f")
out("# An initial value that differs from the default in its first or its last bit.", "Rfc3394")
for iv in "a6a6a6a6a6a6a6a7", "26a6a6a6a6a6a6a6":
    k = rng.randbytes(16)
    c = W(k, bytes.fromhex(iv) + rng.randbytes(16))
    out(f"KW-AD 0 {x(k)} {x(c)} => fail", "Sp80038f")
    out(f"unwrap {x(k)} {x(c)} => fail\nunwrapIndexed {x(k)} {x(c)} => fail", "Rfc3394")

out("# Wrapped strings with each length indicator near the valid ones, and with one wrong bit in the constant or the "
    "padding.", "Sp80038f", "Rfc5649")
ICV2 = bytes.fromhex("a65959a6")
def unwrap(s, result="fail"):
    k = key()
    c = W(k, s)
    out(f"KWP-AD 0 {x(k)} {x(c)} => {result}", "Sp80038f")
    out(f"extendedUnwrap {x(k)} {x(c)} => {result}", "Rfc5649")
for n in 8, 16, 24:
    for m in [*range(max(0, n - 10), n + 3), 2 ** 31 + n, 256 + n, 2 ** 32 - 1]:
        p = bytes(rng.randrange(1, 256) for _ in range(min(m, n)))
        s = ICV2 + m.to_bytes(4) + p.ljust(n, b"\0")
        unwrap(s, x(p) if n - 8 < m <= n else "fail")
        if n - 8 < m <= n:
            unwrap(bytes.fromhex(rng.choice(["a65959a7", "265959a6"])) + s[4:])
        if n - 8 < m < n:
            unwrap(s[:-1] + b"\1")
            unwrap(s[:8 + m] + b"\x80" + s[9 + m:])

out("# KWP with the inverse transformation as the designated cipher function.", "Sp80038f")
for m in 1, 7, 8, 9, 16, 17, 40:
    k, p = key(), rng.randbytes(m)
    c = enc("WRAP-PAD-INV", k, p, "-iv", ICV2.hex())
    out(f"KWP-AE 1 {x(k)} {x(p)} => {x(c)}\nKWP-AD 1 {x(k)} {x(c)} => {x(p)}", "Sp80038f")

out("# OpenSSL's table of object identifiers.", "Rfc3394", "Rfc5649")
for line in run("list", "-objects").decode().splitlines():
    name, oid = line.split()[0], line.split()[-1].replace(".", " ")
    if name.startswith("id-aes") and "-wrap" in name:
        out(f"{name} => {oid}", "Rfc5649" if name.endswith("pad") else "Rfc3394")
