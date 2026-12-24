#!/usr/bin/env python3
"""rfc9496-second.py rfc9496.txt > ../vectors/Rfc9496Second/rfc.vec: the constants, generators and vectors."""
import re, sys

text = open(sys.argv[1]).read()
def part(a, b):
    """From the last heading a to the next heading b."""
    i = text.rindex("\n" + a)
    return text[i:text.index("\n" + b, i + 1)]
hexes = lambda form, s: [re.sub(r"\s", "", m) for m in re.findall(form + r"((?:[0-9a-f]{8,}\s+)+)", s)]
number = lambda h: int.from_bytes(bytes.fromhex(h), "little")

for g, n, s, a, p, end in (("ristretto255", 32, "4", "A", 2**255 - 19, "A.4."),
                           ("decaf448", 56, "5", "B", 2**448 - 2**224 - 1, "Acknowledgements")):
    op = f"second.{g}."
    e, sign, c = re.search(r"l = 2\^(\d+) ([+-])\s+(\d+)", part(f"{s}.  ", f"{s}.1.")).groups()
    constants = re.findall(r"\*  \w+ = ([\d\s]+)", part(f"{s}.1.", f"{s}.2."))
    print(op + "constants =>", p, 2**int(e) + int(sign + c), *(re.sub(r"\s", "", c) for c in constants))
    print(op + "multiple 1 => x" + hexes(r"is:\s+", part(f"{s}.  ", f"{s}.1."))[0])
    B = hexes(r"B\[ ?\d+\]: ", part(f"{a}.1.", f"{a}.2."))
    for i, b in enumerate(B):
        print(f"{op}multiple {i} => x{b}\n{op}recode x{b} => x{b}")
        if i:
            print(f"{op}next x{B[i - 1]} => x{b}")
    bad = "".join(hexes(r"\n +", part(f"{a}.2.", f"{a}.3.")))
    for i in range(0, len(bad), 2 * n):
        print(f"{op}decode x{bad[i:i + 2 * n]} => fail")
    for inputs, out in re.findall(r"((?:I: [0-9a-f\s]+)+)(O: [0-9a-f \n]+)", part(f"{a}.3.", end)):
        for b in hexes("I: ", inputs):
            print(f"{op}derive x{b} => x{hexes('O: ', out)[0]}")
for u, v, b, r in re.findall(r"u: (\w+)\s+v: (\w+)\s+was_square: (\w+)\s+r: (\w+)", text):
    print(f"second.ristretto255.sqrt {number(u)} {number(v)} => b{int(b == 'TRUE')} {number(r)}")
