#!/usr/bin/env python3
"""gen.py FORMS OUT.S [avx2]: one stub for each line of FORMS (an instruction in AT&T syntax).

T is a code label (target of jumps and calls), D a data label in the middle of the test buffer.
The first register of a memory operand is set to an address in the buffer by run.c.
With avx2 only ymm0..15 are loaded and saved (processors without AVX-512)."""
import re, sys
R = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
wide = len(sys.argv) < 4
V, NV = ("vmovdqu64", 32) if wide else ("vmovdqu", 16)
Z = "z" if wide else "y"
forms = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
o = [".text", ".globl run_stub", "run_stub:"]
o += [f"push %{r}" for r in "rbx rbp r12 r13 r14 r15".split()]
o += ["mov %rsp, saved(%rip)", "mov %rdi, target(%rip)", "movq $0, taken(%rip)", "ldmxcsr sbefore+160(%rip)"]
o += [f"kmovq sbefore+{8*(24+k)}(%rip), %k{k}" for k in range(8 * wide)]
o += [f"{V} sbefore+{8*(32+8*v)}(%rip), %{Z}mm{v}" for v in range(NV)]
o += ["pushq fin(%rip)", "popfq"] + [f"mov sbefore+{8*i}(%rip), %{r}" for i, r in enumerate(R)] + ["jmp *target(%rip)"]
o += ["post:"] + [f"mov %{r}, safter+{8*i}(%rip)" for i, r in enumerate(R)]
o += ["mov saved(%rip), %rsp", "pushfq", "popq fout(%rip)", "movq $0, safter+160(%rip)", "stmxcsr safter+160(%rip)", "ldmxcsr dflt(%rip)"]
o += [f"kmovq %k{k}, safter+{8*(24+k)}(%rip)" for k in range(8 * wide)]
o += [f"{V} %{Z}mm{v}, safter+{8*(32+8*v)}(%rip)" for v in range(NV)]
o += ["vzeroupper"] + [f"pop %{r}" for r in "r15 r14 r13 r12 rbp rbx".split()] + ["ret"]
t = []
for n, f in enumerate(forms):
    mn = re.sub(r"^(\{\w+\}\s*)+", "", f).split()[0]
    o += [f"s{n}:", re.sub(r"\bT\b", f"t{n}", f), f"n{n}:", "jmp post", f"t{n}:", "movq $1, taken(%rip)", "jmp post"]
    base = index = jreg = -1; scale = 1; disp = 0
    m = re.search(r"\((?:%(\w+))?(?:,\s*%(\w+)(?:,\s*(\d))?)?\)", f)
    if m and not re.match(r"lea|nop|prefetch", mn):
        if m.group(1) and m.group(1) != "rip": base = R.index(m.group(1))
        d = re.search(r"(-?\d+)\(", f); disp = int(d.group(1)) if d else 0
        if m.group(2): index = R.index(m.group(2)); scale = int(m.group(3) or 1)
    if mn.startswith("leave"): base = 5
    if mn == "rep": base, index = 7, 1
    m = re.search(r"\*%(\w+)", f)
    if m: jreg = R.index(m.group(1))
    fp = int(bool(re.match(r"v(add|sub|mul|reduce|fn?m(add|sub)\d+)[ps]d$|vcvt(qq2pd|pd2qq)$", mn)))
    m = re.search(r"\$(-?\w+)", f); imm = int(m.group(1), 0) if m else 0
    t.append(f".quad s{n}, n{n}, t{n}, {base}, {index}, {scale}, {jreg}, {fp}, {int(mn.startswith('ret'))}, {imm}, {disp}, {int(mn.startswith('div'))}")
o += [".section .rodata", ".globl forms, nforms, wide, sbefore, safter, fin, fout, taken, buf", ".p2align 6", "forms:"] + t      # read-only: bts with an offset in a register writes beyond the buffer
o += [f"nforms: .quad {len(forms)}", f"wide: .quad {int(wide)}", "dflt: .quad 0x1f80", ".data", "saved: .quad 0", "target: .quad 0", "taken: .quad 0",
      "fin: .quad 0", "fout: .quad 0", ".p2align 6", "sbefore: .skip 2304", "safter: .skip 2304",
      ".p2align 12", ".skip 3072", "buf: .skip 512", "D: .skip 512", ".skip 4096", '.section .note.GNU-stack,"",@progbits']
open(sys.argv[2], "w").write("\n".join(o) + "\n")
