#!/usr/bin/env python3
# Per-THEOREM transitive line counts (declaration-level closure, name-based like tools/antt_loc.py: an over-
# approximation where bare names collide). Run from a directory holding svm-antt/ and percolator-rattle/:
#   python3 percolator-rattle/tools/showcase_tloc.py Showcase/PnlTrace:pnl-trace ...
# Prints: theorem | its own lines | closure lines in Showcase | in the rest of percolator-antt | in svm-antt
import re, sys, glob
files = glob.glob('svm-antt/src/**/*.antt', recursive=True) + glob.glob('percolator-rattle/src/**/*.antt', recursive=True)
decl = {}
for f in files:
    t = open(f).read().split('\n')
    starts = [i for i, l in enumerate(t) if re.match(r'^((unfoldable|abbrev|instance) )*(pub )?(record |data |ruleset )?[^\s\-][^\s]* :', l) or re.match(r'^pub (record|data|ruleset) ', l)]
    for k, i in enumerate(starts):
        m = re.match(r'^((unfoldable|abbrev|instance) )*(pub )?(record |data |ruleset )?([^\s]+)', t[i]); name = m.group(5)
        j = starts[k + 1] if k + 1 < len(starts) else len(t)
        while j > i + 1 and (t[j - 1].strip() == '' or t[j - 1].startswith('--')): j -= 1
        decl[f.split('src/')[1].replace('.antt', '') + ':' + name] = (f, j - i, ' '.join(t[i:j]))
byname = {}
for k in decl: byname.setdefault(k.split(':')[1], []).append(k)
tok = re.compile(r"[A-Za-z_][\w'\-]*")
def closure(n):
    seen, todo = set(), [n]
    while todo:
        x = todo.pop()
        if x in seen or x not in decl: continue
        seen.add(x)
        for w in set(tok.findall(decl[x][2])):
            for cand in byname.get(w.split('.')[-1], []):
                if cand not in seen: todo.append(cand)
    return seen
for n in sys.argv[1:]:
    s = closure(n)
    sc = sum(decl[m][1] for m in s if decl[m][0].startswith('percolator-rattle/src/Showcase'))
    pr = sum(decl[m][1] for m in s if decl[m][0].startswith('percolator-rattle') and not decl[m][0].startswith('percolator-rattle/src/Showcase'))
    sv = sum(decl[m][1] for m in s if decl[m][0].startswith('svm-antt'))
    print(f"{n} | {decl[n][1]} | {sc} | {pr} | {sv}")
