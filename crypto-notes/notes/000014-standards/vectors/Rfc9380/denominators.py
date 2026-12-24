#!/usr/bin/env python3
"""Usage: pip install cypari==2.5.7 && ./denominators.py | sort -u > denominators.vec
For each small change of a denominator of the 4-isogeny, as tools/mutate.py makes it, a
pair at which the changed form vanishes and the map is defined."""
import os, re, sys
from cypari import pari
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path.insert(0, f"{root}/tools")
import mutate
p, src = 2**448 - 2**224 - 1, open(f"{root}/lean/Standards/Rfc9380.lean").read()
for n, column, old, new in mutate.mutants(src):
    line = src.split("\n")[n]
    if not line.startswith("    if s ^ 4"):
        continue
    changed = re.fullmatch(r" *if (.*) = (\d) ∨ .*", line[:column] + new + line[column + len(old):])
    for s in range(2, 40) if changed and column < line.index("∨") else []:
        roots = pari(f"my(s = {s}, f = {changed[1]} - {changed[2]}); if(poldegree(f, t) > 0, lift(polrootsmod(f, {p})), [])")
        for t in [int(t) for t in roots][:1]:
            a, b = s**4 - 2 * s**2 + 4 * t**2 + 1, s**5 - 2 * s**2 * t**2 - 2 * s**3 - 2 * t**2 + s
            print("rational-448", s, t, "=>", 4 * t * (s**2 - 1) * pow(a, -1, p) % p,
                  -(s**5 - 2 * s**3 - 4 * s * t**2 + s) * pow(b, -1, p) % p)
        if len(roots):
            break
