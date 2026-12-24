#!/usr/bin/env python3
"""rfc9861-second.py rfc9861.txt LO HI: the vectors of section 5 whose input has LO to HI bytes, each for the definition
in the body and for the pseudocode. In ../vectors/Rfc9861Second, rfc-short.vec is 0 20000, rfc-long.vec is
20001 2000000 and rfc-fast.vec is 2000001 99999999.
rfc9861-second.py steps sha3-256_msg30.txt > steps.vec: the step mappings of NIST's example, for A.1."""
import os, re, subprocess, sys

def string(s):
    """The runner's form of a string, and its length."""
    if m := re.fullmatch(r"ptn\((\d+)(?:\*\*(\d+))? bytes\)", s):
        n = int(m[1]) ** int(m[2] or 1)
        return str(n), n
    s = "" if s == "`00`^0" else re.sub(r"[`\s]", "", s).lower()
    return "x" + s, len(s) // 2

if sys.argv[1] == "steps":
    convert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tools/convert.py")
    for line in subprocess.check_output(["python3", convert, "nist-sha3-example", sys.argv[2]], text=True).splitlines():
        op, _, state, *rest = line.split()
        if op == "rho":
            before = state
        elif op == "pi":
            print("second.A.rhoPi", before, *rest)
        elif op in ("theta", "chi"):
            print(f"second.A.{op}", state, *rest)
        elif op == "iota" and int(rest[0]) >= 12:
            print("second.A.iota", state, int(rest[0]) - 12, *rest[1:])
else:
    text, lo, hi = open(sys.argv[1]).read(), int(sys.argv[2]), int(sys.argv[3])
    form = r"^ +(\w+)\((?:M=)?(.+?), [DC]=(.+?), (\d+)\)(?:, last (\d+) bytes)?:\s+(`[^`]*`)"
    for f, m, c, length, last, out in re.findall(form, text, re.M):
        (m, a), (c, b) = string(m), string(c)
        if lo <= a + b <= hi:
            for version in ("", "A."):
                print(f"second.{version}{f} {m} {c} {length} {last} => {string(out)[0]}")
