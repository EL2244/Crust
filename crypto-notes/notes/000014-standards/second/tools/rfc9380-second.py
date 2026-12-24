#!/usr/bin/env python3
"""rfc9380-second.py rfc9380.txt > ../vectors/Rfc9380Second/rfc.vec: the vectors of Appendices J and K of RFC 9380."""
import re, sys

text = open(sys.argv[1]).read()
text = text[text.rindex("\nAppendix J."):text.rindex("\nAcknowledgements")]
x = lambda s: "x" + s.encode().hex()
rows = [(k, re.sub(r"\s", "", v)) for k, v in re.findall(r"\n   ([\w.\[\]]+) += ?(.*(?:\n {6,}\S.*)*)", text)]
number = lambda v: " ".join(str(int(h, 16)) for h in v.split("+I*"))
others = {"BLS12381G2": 1, "edwards25519": 1, "edwards448": 1}

def emit(c):
    if "suite" in c:
        name, kind = c["suite"].split("_")[0], c["suite"].split("_")[3]
        op, point = f"second.{name}.", lambda P: f"{number(c[P + '.x'])} {number(c[P + '.y'])}"
        us = [(number(c[f"u[{i}]"]), Q) for i, Q in enumerate(["Q0", "Q1"] if kind == "RO" else ["Q"])]
        print(f"{op}{kind} {x(c['dst'])} {x(c['msg'])} => {point('P')}")
        print(f"{op}{kind}.u {x(c['dst'])} {x(c['msg'])} =>", *(u for u, _ in us))
        for u, Q in us:
            print(f"{op}map {u} => {point(Q)} b{'1' * others.get(name, 2)}")
        if name == "BLS12381G2":
            print(f"second.clearSum {point('Q0')} {point('Q1')} => {point('P')}" if kind == "RO" else
                  f"second.clear {point('Q')} => {point('P')} {point('P')}")
        if not c["msg"]:
            print(f"{op}{kind}.id => {x(c['suite'])} b1 b1")
    else:
        op = f"second.{c['name'][-3:].upper()}:{re.sub('SHA(?=[0-9])', 'SHA-', c['hash'])}."
        args = f"{c['k']} {x(c['msg'])} {x(c['DST'])} {int(c['len_in_bytes'], 16)}"
        print(f"{op}steps {args} => x{c['DST_prime']} x{c['msg_prime']} x{c['uniform_bytes']}")

case = {}
for k, v in rows:
    if k in ("suite", "name", "msg") and "msg" in case:
        emit(case)
        case = {a: b for a, b in case.items() if k == "msg" and a in ("suite", "dst", "name", "DST", "hash", "k")}
    case[k] = v
emit(case)
