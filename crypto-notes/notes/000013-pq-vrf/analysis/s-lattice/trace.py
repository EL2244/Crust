"""Constant-time check on the optimised machine code of the whole prover. vrf.c is compiled, unchanged, to assembly. Every branch, memory address,
memory mask and dividend then feeds a checksum, which is read at each call of the hash. Equal public data must give equal checksums.
usage: trace.py cascadelake | icelake-server"""
import re, subprocess, sys, collections
D, O = "../../designs/d-lattice", "build"; run = lambda c: subprocess.run(c, shell=True, check=True, capture_output=True, text=True).stdout
run(f"clang -O3 -march={sys.argv[1]} -mprefer-vector-width=512 -fno-strict-aliasing -I{O} -S {D}/vrf.c -o {O}/f.s")
feed = lambda get: f"movq %rax,sv(%rip); movq %rcx,sv+8(%rip); {get}; movq tr(%rip),%rax; crc32q %rcx,%rax; movq %rax,tr(%rip); movq ev(%rip),%rax; leaq 1(%rax),%rax; movq %rax,ev(%rip); movq sv(%rip),%rax; movq sv+8(%rip),%rcx"
out, calls = [], set()
for n, line in enumerate(open(O + "/f.s")):
    m = re.match(r"\t([a-z]\w*)\s+([^#]*)", line); op, arg = m.groups() if m else ("", ""); mem = re.search(r"([\w.+\-@]*\([^)]*\))", arg)
    if mem and not op.startswith(("lea", "nop")):
        if v := re.search(r"%([xyz])mm\d+", mem[1]):
            out.append(f"vmovdqu64 {v[0]},sv+64(%rip)"); out += [feed(f"movq sv+{64+8*i}(%rip),%rcx") for i in range(2 << "xyz".index(v[1]))]
            if b := re.search(r"\((%r\w+)", mem[1]): out.append(feed(f"movq {b[1]},%rcx"))
        elif "%rip" not in mem[1]: out.append(feed(f"leaq {mem[1]},%rcx"))
        if (k := re.search(r"\{(%k\d)\}", arg)): out.append(feed(f"kmovq {k[1]},%rcx"))
    if re.match("i?div", op): out.append(feed("movzbl %al,%ecx"))
    if op.startswith("call"):
        calls.add(arg.strip())
        if arg.startswith("mem"): out += [feed(f"movq %{r},%rcx") for r in ("rdi", "rsi", "rdx")]
    if op.startswith("j"): out.append(feed(f"movl ${2*n},%ecx"))
    out.append(line.rstrip())
    if op.startswith("j"): out.append(feed(f"movl ${2*n+1},%ecx"))
open(O + "/g.s", "w").write("\n".join(out) + "\n")
open(O + "/h.c", "w").write(r"""#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>
typedef unsigned long L; L sv[16], tr, ev, rec[999][3], k, last, sk[40000], key[16], __real_EVP_DigestFinalXOF(), prove(); void setup(), keygen(), parse(), evaluate(); unsigned char pk[323328], seed[32], pr[999], y[32];
L __wrap_EVP_DigestFinalXOF(void *h, void *o, L n) { rec[k][0] = last*1000000 + n; rec[k][1] = tr; rec[k++][2] = ev; tr = ev = 0; last = n; return __real_EVP_DigestFinalXOF(h, o, n); }
int main() { setup(); for (int i = 0; i < 120; i++) if (fork()) wait(0); else { seed[0] = i; keygen(sk, pk, seed); parse(key, pk); k = 0; evaluate(y, sk, key, seed, 4L); L n = prove(pr, sk, key, seed, 4L, y);
  for (int j = 852; j < n; j++) printf("%02x", pr[j]); puts("");
  for (int j = 0; j < k; j++) printf("%lu %lu %lu %lu\n", n - 852, rec[j][0], rec[j][1], rec[j][2]); printf("%lu 0 %lu %lu\n", n - 852, tr, ev); return 0; } }""")
run(f"clang -w {O}/g.s {O}/h.c -o {O}/traced -Wl,--wrap=EVP_DigestFinalXOF -lcrypto -lgmp -lm"); print("library calls:", sorted(c for c in calls if "@" in c))
NAME = {230400000032: "evaluate", 230400614400: "value and claim", 614400000016: "draw and commit", 16614400: "walk to a drop", 0: "control: walk to the coder's end"}; T = collections.defaultdict(collections.Counter)
def pattern(claim):                                 # which scalars of each prefix are clear: a function of the claim alone
    P = 2*len(claim); a = [(int.from_bytes(claim, "little") >> P*i) % 2**P for i in range(4)]
    return tuple(45045*(2*(x >> P-p) + 1 - 2**14) << 33 >> p == 45045*(2*(x >> P-p) + 1 + 2**14) << 33 >> p for p in range(2, P+1, 2) for x in a)
by = collections.defaultdict(set)
for l in run(O + "/traced").splitlines():
    if " " not in l: pat = pattern(bytes.fromhex(l)); continue
    n, kind, tr, ev = map(int, l.split())
    if kind == 230400614400: by[pat].add(tr)
    if kind in NAME: T[NAME[kind], n if kind not in (0, 230400000032) else 0][ev, tr] += 1
for (name, n), c in sorted(T.items()): print(f"{name}, claim of {n or 'any'} B: {sum(c.values())} runs, {len(c)} traces; (events, runs)", sorted((e, x) for (e, _), x in c.items())[:9])
print(f"value and claim: {len(by)} patterns of clear prefixes; the most traces for one pattern is {max(map(len, by.values()))}")
assert max(map(len, by.values())) == 1 and all(len(c) == 1 for (name, _), c in T.items() if name in ("evaluate", "draw and commit"))
print("A walk to a drop has one trace for each of the verdicts walk, bound and guard. Those of a single run with more events reached the coder.")
