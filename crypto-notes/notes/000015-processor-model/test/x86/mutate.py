#!/usr/bin/env python3
"""mutate.py FORMS: each form changed in one place.  The processor runs FORMS, the model this list:
nearly every line has to show a difference (some changes leave the meaning as it is)."""
import re, sys, random
random.seed(2)
forms = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
shape = lambda f: re.sub(r"\d+", "", re.sub(r"[^ ,]*\([^)]*\)", "M", f.split(" ", 1)[-1]))
by = {}
for f in forms: by.setdefault(shape(f), set()).add(f.split()[0])
for f in forms:
    c = []
    others = sorted(by[shape(f)] - {f.split()[0]})
    if others: c.append(random.choice(others) + f[len(f.split()[0]):])
    for m in re.finditer(r"mm(\d+)|%k(\d)", f):
        g = 1 if m.group(1) else 2
        c.append(f[:m.start(g)] + str(int(m.group(g)) ^ (1 if g == 1 else 4)) + f[m.end(g):])
    m = re.search(r"\$(\d+)", f)
    if m: c.append(f[:m.start(1)] + str(int(m.group(1)) ^ 1) + f[m.end(1):])
    if "{z}" in f: c.append(f.replace("{z}", ""))
    print(random.choice(c) if c else f)
