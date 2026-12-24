#!/usr/bin/env python3
"""rfc9381-second.py rfc9381.txt > ../vectors/Rfc9381Second/text.vec: the keys and the 21 examples of the appendices."""
import re, sys

text = re.sub(r"(?m)^ +", "", open(sys.argv[1]).read()).split("Appendix A. ")[-1]
def value(name, part):
    m = re.search(rf"^{name} =\s*((?:[0-9a-f]+\b(?! =)\n?)*)", part, re.M)
    return m and m[1].replace("\n", "")
keys = {bits: [int(value(c, part), 16) for c in "nedpq"] for bits, part in re.findall(r"(\d+)-bit key:\n\n(.*?)\n\n", text, re.S)}
for number, head, part in re.findall(r"Example (\d+)(.*?):\n\n(.*?)\n\n", text, re.S):
    v, i = lambda name: value(name, part), (int(number) - 1) // 3
    alpha, pi, beta = v("alpha"), v("pi"), v("beta")
    print(f"# Example {number}")
    if i < 3:
        n, e, d, p, q = keys[re.search(r"\d+", head)[0]]
        print(f"rsa-EM {i + 1} {n} {e} x{alpha} => x{v('EM')}")
        for key in d, f"{p} {q} {d % (p - 1)} {d % (q - 1)} {pow(q, -1, p)}":
            print(f"rsa-whole {i + 1} {n} {e} {key} x{alpha} => x{pi} x{beta} x{beta}")
        continue
    suite, number = i - 2, lambda s: int.from_bytes(bytes.fromhex(s), "big" if i < 5 else "little")
    SK, PK, H, U, V = v("SK = x") or v("SK"), v("PK"), v("H"), v(r"U = k\*B"), v(r"V = k\*H")
    print(f"key {suite} x{SK} => {number(v('x') or SK)} x{PK}")
    if ctr := re.search(r"ctr = (\d+)", part):
        print(f"counter {suite} x{PK}{alpha} => {ctr[1]}")
    else:
        print(f"uniform {suite} x{PK}{alpha} => x{v('In .*: uniform_bytes')}")
    print(f"point {suite} x{PK} x{alpha} => x{H}")
    if v("k_string"):
        print(f"kString x0{suite} x{SK} x{H} => x{v('k_string')}")
    print(f"nonce {suite} x{SK} x{H} => {number(v('k'))} x{U} x{V}")
    print(f"challenge {suite} x{PK} x{H} x{pi[:-96]} x{U} x{V} => {number(pi[-96:-64])}")
    print(f"whole {suite} x{SK} x{alpha} => x{pi} x{beta} x{beta}")
    print(f"verify {suite} b0 x{PK} x{alpha} x{pi} => x{beta} -1")
