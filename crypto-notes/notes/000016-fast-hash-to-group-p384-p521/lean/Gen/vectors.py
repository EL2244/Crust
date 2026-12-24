#!/usr/bin/env python3
"""Prints Gen/Vectors.lean: the rows of ../vectors/*.json as Lean lists."""
import json, pathlib, re

folder = pathlib.Path(__file__).resolve().parents[2] / "vectors"
derive, fourth, others = (json.loads((folder / f).read_text())
                          for f in ("derive.json", "fourth-root.json", "baselines.json"))
octets = lambda h: f"({len(h) // 2}, 0x{h})"
flag = lambda b: str(b).lower()


def table(name, kind, rows):
    print(f"\ndef {name} : List ({kind}) := [\n  " + ",\n  ".join(rows) + "]")


print("/-! Printed by Gen/vectors.py from vectors/. A byte string is its length and its big-endian value. -/")
print("namespace HashToGroup.Vectors")
for curve in "P-384", "P-521":
    d, n = derive[curve], curve[2:]
    assert all(v["case"] == ("s" if v["good"] else "t") + (", x'" if v["other"] else ", x") for v in d["vectors"])
    print(f"\ndef constants{n} : Nat × Nat × Nat :=\n  ({d['ETA']},\n   {d['X0']},\n   {d['X1']})")
    table(f"derive{n}", "(Nat × Nat) × (Nat × Nat) × (Bool × Bool × Bool) × (Nat × Nat)",
          [f"({octets(v['input'])},\n   ({v['s']},\n    {v['t']}),\n"
           f"   ({flag(v['good'])}, {flag(v['sq'])}, {flag(v['other'])}), {octets(v['output'])})" for v in d["vectors"]])
    table(f"hashed{n}", "String × (Nat × Nat)",
          dict.fromkeys(f"({m[1]}, {octets(v['input'])})" for v in d["vectors"] + fourth[curve]["vectors"]
           if (m := re.fullmatch(r'SHAKE256\((".*")\)', v["label"]))))
    table(f"try{n}", "(Nat × Nat) × (Nat × Nat) × Option (Nat × Nat)",
          [f"({octets(v['point'])}, ({v['c']}, {v['z']}),\n   " +
           (f"some ({v['s']},\n    {v['t']}))" if v["accept"] else "none)") for v in d["try_vectors"]])
    table(f"inPower{n}", "(Nat × Nat) × (Nat × Nat)",
          [f"({octets(v['input'])},\n   {octets(v['inverse_in_power'])})" for v in fourth[curve]["vectors"]])
    table(f"fourthRoot{n}", "(Nat × Nat) × (Nat × Nat)",
          [f"({octets(v['input'])},\n   {octets(v['output'])})" for v in fourth[curve]["vectors"]])
    for name, key in ("totalBranch", "total_branch"), ("totalTwice", "total_twice"), ("sixthRoot", "sixth_root"):
        if rows := [v for v in others[curve]["vectors"] if v["map"] == key]:
            table(name + n, "(Nat × Nat) × (Nat × Nat)",
                  [f"({octets(v['input'])},\n   {octets(v['output'])})" for v in rows])
print("\nend HashToGroup.Vectors")
