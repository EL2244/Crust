#!/usr/bin/env python3
"""Prints candidate forms of every scalar instruction of Syntax.lean, with and without size suffix;
those that the assembler accepts are the test list (operands in AT&T order)."""
import re, subprocess, os, random, tempfile
random.seed(1)
here = os.path.dirname(os.path.abspath(__file__))
src = open(here + "/../../lean/Isa/X86/Syntax.lean").read()
mns = re.findall(r"\| (\w+)", src.split("inductive SMn")[1].split("deriving")[0])
ccs = "o no b c nae ae nb nc e z ne nz be na a nbe s ns l nge ge nl le ng g nle".split()
old = "ax cx dx bx sp bp si di".split()
low = "al cl dl bl spl bpl sil dil".split()
regs = {"q": ["r" + x for x in old] + ["r%d" % i for i in range(8, 16)],
        "l": ["e" + x for x in old] + ["r%dd" % i for i in range(8, 16)],
        "w": old + ["r%dw" % i for i in range(8, 16)],
        "b": low + ["r%db" % i for i in range(8, 16)]}
mems = ["(%rsi)", "64(%rdi)", "-64(%rsp)", "D(%rip)", "32(%rbx,%rcx,8)", "16(,%rdx,1)", "D+8(%rip)", "3(%r13)",
        "-5(%r12,%rax,2)", "(%rbp,%r9,4)", "8(%rsp,%r8,1)"]
imms = [0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 57, 63, 64, 65, 127, 128, 255, -1, -64, -128, 0x7fff, 0x8000, 0xffff,
        0x7fffffff, -0x80000000, 0x80000000, 0xffffffff, 0x123456789abcdef0, 0xffffffff00000001]
def reg(w):
    return "%" + random.choice([r for i, r in enumerate(regs[w]) if i != 4])
c = []
def forms(mn, shapes, widths="qlwb", rep=2):
    for w in widths:
        for s in shapes:
            for im in (imms if "i" in s else [None] * rep):
                ops = []
                for ch in s:
                    ops.append(reg(w) if ch == "r" else random.choice(mems) if ch == "m" else "$%d" % im if ch == "i"
                               else "%cl" if ch == "c" else "%" + regs[w][0] if ch == "a" else ops[-1])
                for m in (mn, mn + w):
                    c.append((m + " " + ", ".join(reversed(ops))).strip())
every = ["", "r", "m", "i", "rr", "r=", "rm", "mr", "ri", "ai", "mi", "rc", "mc", "rrr", "r==", "rr=", "r=r", "rrm", "rmr",
         "rri", "r=i", "rmi", "mri", "rrc"]
for mn in mns:
    if mn == "jcc": c += ["j" + k + " T" for k in ccs]
    elif mn in ("cmov", "set"):
        for k in ccs: forms(mn + k, ["r", "m", "rr", "rm"], rep=1)
    elif mn in ("movzx", "movsx"):
        for a in "bwl":
            for b in "wlq":
                for _ in range(4):
                    c.append("%s%s%s %s, %s" % (mn[:4], a, b, reg(a), reg(b)))
                    c.append("%s%s%s %s, %s" % (mn[:4], a, b, random.choice(mems), reg(b)))
                    c.append("%s %s, %s" % (mn, reg(a), reg(b)))
    elif mn in ("jmp", "call"): c += [mn + " T", mn + "q T", mn + " *%rax", mn + "q *%r11"]
    elif mn == "repStosq": c += ["rep stosq"]
    elif mn in ("ret", "leave"): c += [mn, mn + "q"]
    elif mn != "ud": forms(mn, every)
forms("sal", every); forms("movabs", ["ri"], "q")
regs = {k: v[:4] + ([] if k != "b" else ["", "ah", "ch", "dh", "bh"] * 2) for k, v in regs.items()}
regs["b"] = [r or "al" for r in regs["b"]]
for mn in "mov add adc sub sbb cmp and or xor test neg not inc dec shl shr sar rol ror sete setb".split():
    forms(mn, ["r", "rr", "rm", "mr", "ri"], "b", rep=8)
for _ in range(12):
    for x in "zs":
        for b in "wl": c.append("mov%sb%s %s, %s" % (x, b, reg("b"), reg(b)))
c += ["movsxd %eax, %rbx", "movslq (%rsi), %r9", "cltq", "cqto", "cltd", "endbr64", "lfence", "xchg %ax, %ax",
      "nopw 0(%rax,%rax,1)", "nopl 0(%rax)", "lfence", "fwait", "pushq %rsp", "popq %rsp", "movq %rsp, %rax", "leaq -8(%rsp), %rsp",
      "andq $-64, %rsp", "subq $128, %rsp", "xchgq %rsp, %rax", "mulxq %rdx, %rdx, %rax", "mulxq %rax, %rbx, %rbx",
      "mulxq %rax, %rbx, %rdx", "leaq D(%rip), %rax", "leaq T(%rip), %rax", "{disp32} movq 8(%rsi), %rax"]
c = list(dict.fromkeys(c))
while True:
    with tempfile.TemporaryDirectory() as t:
        open(t + "/a.s", "w").write(".arch .noapx_f;" + "".join(l + "\nnop\n" for l in c) + "T:\n.data\nD:\n")
        e = subprocess.run(["cc", "-c", "-o", t + "/a.o", t + "/a.s"], capture_output=True, text=True).stderr
    bad = {int(x) // 2 for x in re.findall(r"a\.s:(\d+): (?:Error|Warning)", e)}
    if not bad: break
    c = [l for n, l in enumerate(c) if n not in bad]
print("\n".join(c))
