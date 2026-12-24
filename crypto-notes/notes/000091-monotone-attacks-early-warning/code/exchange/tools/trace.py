"""Adds running CRC-32 sums to the compiler's own assembly, leaving its instructions and flags alone.
Sum 0: every jump target and fall-through. Sum 1: every memory address (gather indices too), division operands,
and the arguments of memcpy and its kin. Sum 2: the masks of masked memory accesses. Usage: trace.py in.s > out.s"""
import re, sys
def add(n, load):
    return [f"movq %rax,T+32(%rip);movq %rcx,T+40(%rip);{load};movq T+{8*n}(%rip),%rcx;crc32q %rax,%rcx;movq %rcx,T+{8*n}(%rip)"
            + (";movq T+24(%rip),%rcx;leaq 1(%rcx),%rcx;movq %rcx,T+24(%rip)" if n == 0 else "") + ";movq T+32(%rip),%rax;movq T+40(%rip),%rcx"]
out, entered = [], False
for number, line in enumerate(open(sys.argv[1])):
    line = re.sub(r"\braise\b", "mark", line.rstrip("\n"))
    if re.match(r"\s*\.(addrsig|prefalign|file\b|loc\b)", line): continue
    if re.match(r"\S+:", line): entered = True
    m = re.match(r"\t([a-z{]\S*)\s*([^#]*)", line)
    if m and not re.search(r"TLS|TPOFF|%fs|data16|rex64|__tls", line):
        op, args = m.groups()
        if entered: out += add(0, f"movl ${number},%eax")
        entered = op.startswith("j")
        if not op.startswith(("lea", "nop")):
            for inside in re.findall(r"\(([^)]*%[^)]*)\)", args):
                v = re.search(r"%([xyz])mm\d+", inside)
                if v:
                    out.append(f"vmovdqu64 {v[0]},T+64(%rip)")
                    for i in range({"x": 2, "y": 4, "z": 8}[v[1]]): out += add(1, f"movq T+{64+8*i}(%rip),%rax")
                    inside = inside.split(",")[0]
                if inside not in ("", "%rip", "%rsp"): out += add(1, f"leaq ({inside}),%rax")
                for k in re.findall(r"{(%k\d)}", args): out += add(2, f"kmovq {k},%rax")
        if re.fullmatch(r"i?div[lq]", op):
            a = "%eax" if op[-1] == "l" else "%rax"
            for x in (a, a.replace("ax", "dx"), args): out += add(1, f"mov{op[-1]} {x},{a}")
        if re.fullmatch(r"i?div[bw]", op):
            for x in ("%ax", "%dx", args): out += add(1, f"movz{op[-1]}l {x if op[-1] == 'w' or x == args else x[:2] + 'l'},%eax")
        if re.search(r"\b(memcpy|memmove|memset|memcmp|bcmp)\b", args): line = re.sub(r"\b(memcpy|memmove|memset|memcmp|bcmp)\b", r"seen_\1", line)
    out.append(line)
print("\n".join(out))
