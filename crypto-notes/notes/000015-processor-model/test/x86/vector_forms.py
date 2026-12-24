#!/usr/bin/env python3
"""Prints candidate forms of every vector and mask instruction of Syntax.lean; those that the assembler
accepts are the test list (operands in AT&T order)."""
import re, subprocess, sys, os, random, tempfile
random.seed(1)
here = os.path.dirname(os.path.abspath(__file__))
src = open(here + "/../../lean/Isa/X86/Syntax.lean").read()
mns = re.findall(r"\| (\w+)", src.split("inductive VMn")[1].split("deriving")[0]) + re.findall(r'\| "(\w+)"', src)
mems = ["(%rsi)", "64(%rdi)", "-64(%rsp)", "D(%rip)", "32(%rbx,%rcx,8)", "16(,%rdx,1)", "D+8(%rip)"]
def reg(c, hi): return "%%%smm%d" % (c, random.randrange(32 if hi else 16))
def imms(mn):
    if mn == "vreducepd": return [8, 24, 0, 0xf8, 0x3c]
    if "clmul" in mn: return [0, 1, 16, 17, 0xee, 0xff]
    if "ternlog" in mn: return [0x28, 0x55, 0x96, 0xea, 0xd8, 0xe4, 0xff, 0xf0, 0xcc, 0] + [random.randrange(256) for _ in range(4)]
    return [0, 1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 49, 63, 64, 78, 255] + [random.randrange(256) for _ in range(3)]
c = []
for mn in mns:
    if mn in ("vzeroupper", "vzeroall"): c.append(mn); continue
    shapes = set()
    V = "xyz"
    for d in V:
        for a in V + "mb":
            shapes |= {d + a, d + a + "i", "k" + d + a, "k" + d + a + "i"}
            shapes |= {d + d + a, d + d + a + "i", d + d + a + d}
        shapes |= {"m" + d, "m" + d + "i", d + "k", "k" + d, d + "r", d + "e", "r" + d, "e" + d, "r" + d + "i", "e" + d + "i",
                   d + d + "ri", d + d + "ei", d + d + "=", d + "="}
    shapes |= {"kk", "kkk", "kk=", "kki", "kr", "ke", "rk", "ek", "km", "mk", "m"}
    for s in sorted(shapes):
        for deco in ("", "{%k3}", "{%k5}{z}"):
            for hi in (0, 1):
                for im in (imms(mn) if "i" in s else [None]):
                    if im is not None and (deco or hi) and random.random() < 0.75: continue
                    ops = []
                    for ch in s:
                        if ch in V: ops.append(reg(ch, hi))
                        elif ch == "m": ops.append(random.choice(mems))
                        elif ch == "b": ops.append(random.choice(mems) + "{1to@}")
                        elif ch == "k": ops.append("%%k%d" % random.randrange(8))
                        elif ch == "r": ops.append(random.choice(["%rax", "%r9", "%rbp"]))
                        elif ch == "e": ops.append(random.choice(["%eax", "%r9d", "%ebp"]))
                        elif ch == "i": ops.append("$%d" % im)
                        elif ch == "=": ops.append(ops[-1])
                    ops[0] += deco
                    l = mn + " " + ", ".join(reversed(ops))
                    c += [l.replace("@", str(n)) for n in (2, 4, 8, 16)] if "@" in l else [l]
c = list(dict.fromkeys(c))
with tempfile.TemporaryDirectory() as t:
    open(t + "/a.s", "w").write("\n".join(c) + "\nD:\n")
    e = subprocess.run(["as", "-o", t + "/a.o", t + "/a.s"], capture_output=True, text=True).stderr
bad = {int(x) for x in re.findall(r"a\.s:(\d+): Error", e)}
print("\n".join(l for n, l in enumerate(c, 1) if n not in bad and "%mm" not in l))
