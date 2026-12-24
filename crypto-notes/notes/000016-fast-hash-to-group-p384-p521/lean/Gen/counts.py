#!/usr/bin/env python3
"""results/counts.txt, the operations counted in a run of each map, as Lean lists."""
import os
rows = [l.split() for l in open(os.path.dirname(os.path.abspath(__file__)) + "/../../results/counts.txt").read().replace("x only", "x_only").splitlines()]
print("-- Written by counts.py.\nimport Spec.Cost\nnamespace HashToGroup.Code\n")
for c in ("384", "521"):
    show = [f'("{r[1]}_{r[2]}", ⟨{", ".join(x[:-1] for x in r[4:])}, 0⟩)' for r in rows if r[0] == "P-" + c]
    print(f"def counts{c} : List (String × Cost) := [\n  " + ",\n  ".join(show) + "]\n")
print("end HashToGroup.Code")
