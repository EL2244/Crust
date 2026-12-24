#!/usr/bin/env python3
"""mutate.py FORMS: each form changed in one place, such that the assembler accepts it.  The processor runs FORMS, the model
this list: nearly every line has to show a difference (some changes leave the meaning as it is)."""
import os, random, re, subprocess, sys
random.seed(2)
forms = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
shape = lambda f: re.sub(r"(?<![.\d])\d+", "", f.partition(" ")[2])
by = {}
for f in forms: by.setdefault(shape(f), set()).add(f.split()[0])
tries = []
for n, f in enumerate(forms):
    c = [o + f[len(f.split()[0]):] for o in random.sample(sorted(by[shape(f)]), min(5, len(by[shape(f)])))]
    c += [f[:m.start(1)] + str(int(m[1]) ^ 1) + f[m.end(1):] for m in re.finditer(r"\b[xwvqdshb](\d+)\b", f)]
    c += [f[:m.start(1)] + str(int(m[1]) ^ k) + f[m.end(1):] for m in re.finditer(r"[#\[]-?(\d+)\b", f) for k in (1, 16)]
    random.shuffle(c)
    tries += [(n, g) for g in c if g != f]
text = ".arch armv8.4-a+sha3+sb+aes+dotprod; .macro FASTP_ADR r, s; adr \\r, \\s; .endm; " + "".join(re.sub(r"\b[TD]\b", ".+8", g) + "\n" for _, g in tries)
e = subprocess.run([os.environ.get("CC", "aarch64-linux-gnu-gcc"), "-c", "-xassembler", "-o", "/dev/null", "-"], input=text, capture_output=True, text=True).stderr
bad = {int(x) for x in re.findall(r":(\d+): (?:Error|Warning)", e)}
good = {}
for k, (n, g) in enumerate(tries, 1):
    if k not in bad and n not in good and g not in good.values(): good[n] = g
for n, f in enumerate(forms): print(good.get(n, f))
