#!/usr/bin/env python3
"""Names, numbers and kinds of the functions and constants of the flattened files, for the proofs (which check them)."""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
keys, consts, out = {}, {}, []
for c, b, W, L, wide, pair in ((384, "", 6, 48, 72, 12), (521, "", 9, 66, 98, 18), (384, "Lanes", 6, 48, 72, 16), (521, "Lanes", 9, 66, 98, 56)):
    text = open(f"{here}/p{c}{b}.c").read()
    rows = []
    for i, (ret, f, ps, open_) in enumerate(re.findall(r"FASTP_\w+ (\w+) (\w+)\((.*?)\) \{(.?)", text)):
        if open_:
            continue
        f = f.removeprefix(f"p{c}_")
        keys[f] = 1
        def kinds(t, x, n):
            if n == "": return [".num" if x in ("n", "k") else ".mask"]
            n = int(n)
            if t == "uint8_t": return [".wide"] * (n // wide) if n % wide == 0 else [".bytes"] * (n // L)
            if n == pair and re.match("fe2_|chain2_", f): return [".pair"]
            return [".fe"] * (n // W) if n >= W else [".mask"] * n
        ps = [(m[0] == "" and m[3] != "", kinds(*m[1:])) for m in re.findall(r"(const )?(\w+) (\w+)(?:\[(\d+)\])?", ps)]
        show = ", ".join(f"({str(w).lower()}, [{', '.join(k)}])" for w, k in ps)
        rows.append(f"  (.{f}, {i}, [{show}], {str(ret != 'void').lower()})")
    out.append(f"def shapes{c}{b} : List Shape := [\n" + ",\n".join(rows) + "]\n")
    rows = re.findall(r"static const uint64_t (\w+)\[\d+\] = \{(.*),\};", text)
    consts.update((x, 1) for x, _ in rows)
    if not b: out.append(f"def consts{c} : List (Cst × List W) := [\n" + ",\n".join(f"  (.{x}, [{d.replace(',', ', ')}])" for x, d in rows) + "]\n")
for b in ("384", "521", "384Lanes", "521Lanes", "384Runs", "521Runs"):
    names = re.findall(r"FASTP_\w+ \w+ (\w+)\(", open(f"{here}/p{b}.c").read())
    if "Runs" in b:  # the reader adds a function for the turn of each counted loop
        names = [x for f in names for x in [f + "_turn1"] * f.endswith("run_sqr") + [f]]
    out.append(f"def codes{b} : List Nat := [\n  " + ",\n  ".join(hex(int.from_bytes(f.encode(), "big")) for f in names) + "]\n")
print("-- Written by keys.py.\nimport Proof.Program.Lang\nnamespace HashToGroup.Program\nopen Isa\n")
print("inductive Key\n" + "".join(f"  | {k}\n" for k in keys) + "  deriving DecidableEq, Repr\n")
print("inductive Cst\n" + "".join(f"  | {k}\n" for k in consts) + "  deriving DecidableEq, Repr\n")
print("/-- A function, its number, its parameters (written or not, kinds), and whether it returns a mask. -/")
print("abbrev Shape := Key × Nat × List (Bool × List Kind) × Bool\n")
print("\n".join(out) + "\nend HashToGroup.Program")
