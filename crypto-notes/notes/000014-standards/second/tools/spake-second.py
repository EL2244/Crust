#!/usr/bin/env python3
"""spake-second.py rfcN.txt short|long > ../vectors/RfcNSecond/rfc.vec|rfc-long.vec: the constants and vectors that
RFC 9382 or RFC 9383 prints."""
import re, sys

text, long = open(sys.argv[1]).read(), sys.argv[2] == "long"
join = lambda s: re.sub(r"\s", "", s)
x = lambda s: "x" + s.encode().hex()
GROUPS = "P256 P256 P384 P384 P521 P521 edwards25519 edwards25519 edwards448 edwards448".split()
for g, (r, point, seed) in zip(GROUPS, re.findall(r"([MN]) =\n([0-9a-f\s]+)seed: (.*)", text), strict=True):
    print(f"generate-{g} {x(seed)} => x{join(point)}" if long else
          f"printed-{g} {'MN'.index(r)} => x{join(point)} {x(seed)}\nsuitable-{g} x{join(point)} => b1")

values = lambda part: [join(v) for v in re.findall(r" = 0x([0-9a-f\s]+?)\n(?= *(?:\S+.* = |$))", part + "\n", re.M)]
for A, B, part in [] if long else re.findall(r"spake2: A='(\w*)', B='(\w*)'(.*?)\n\n", text, re.S):
    w, a, pA, b, pB, K, TT, digest, Ke, Ka, KcA, KcB, cA, cB = values(part)
    assert digest == Ke + Ka
    head = f"P256-SHA256-HMAC -1 -1 {x(A)} {x(B)} x {int(w, 16)}"
    print(f"values-{head} {int(a, 16)} {int(b, 16)} =>", *("x" + v for v in (pA, pB, K, K, TT, Ke, Ka, Ke, KcA, KcB, cA, cB)))
    print(f"party-{head} 0 {int(a, 16)} x{pB} x{cB} => x{pA} x{cA} x{Ke}")
    print(f"party-{head} 1 {int(b, 16)} x{pA} x{cA} => x{pB} x{cB} x{Ke}")
for context, P, V, part in re.findall(r"\[Context=b'(.*?)'\]\s+\[idProver=b'(\w+)'\]\s+\[idVerifier=b'(\w+)'\](.*?)\n\n", text, re.S):
    context = re.sub(r"\n *", "", context)
    g, f, m = re.match(r"SPAKE2\+-(\w+)-(\w+)-HKDF-\w+-(\w+)", context).groups()
    if long != (g != "P256"):
        continue
    w0, w1, L, a, X, b, Y, Z, W, TT, K, KP, KV, cP, cV, shared = values(part)
    head = f"{g}-{f}-{m} -1 -1 {x(context)} {x(P)} {x(V)} {int(w0, 16)}"
    print(f"values-{head} {int(w1, 16)} {int(a, 16)} {int(b, 16)} =>", *("x" + v for v in (L, X, Y, Z, W, Z, W, TT, K, KP, KV, cP, cV, shared)))
    print(f"prover-{head} {int(w1, 16)} {int(a, 16)} x{Y} x{cV} => x{X} x{cP} x{shared}")
    print(f"verifier-{head} x{L} {int(b, 16)} x{X} x{cP} => x{Y} x{cV} x{shared}")
