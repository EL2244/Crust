#!/usr/bin/env python3
# Cross-repo per-theorem closure for Lean: percolator-lean Percolator/ at REV plus the lean-svm commit that
# percolator-lean's lake-manifest pins. Same declaration-closure idea as tools/showcase_tloc.py.
#   python3 lean_tloc.py PERCOLATOR_LEAN_DIR LEAN_SVM_DIR REV THEOREM...
# Two name rules, both printed:
#   strict : tools/lean_loc.py's rule (a bare name links only if unique and >= 6 chars; else a dotted exact name)
#   loose  : tools/showcase_tloc.py's rule, as used for AnTT (a bare name links to EVERY declaration of that name)
# Prints: theorem | own | rule | closure in Percolator/ | closure in lean-svm | decls
import subprocess, re, sys, json
pl, ls, rev = sys.argv[1:4]
def git(d, *a): return subprocess.run(['git', '-C', d] + list(a), capture_output=True, text=True).stdout
man = json.loads(git(pl, 'show', rev + ':lake-manifest.json'))
srev = [p['rev'] for p in man['packages'] if 'lean-svm' in p['url']][0]
src = [(pl, rev, f) for f in git(pl, 'ls-tree', '-r', '--name-only', rev, 'Percolator').split() if f.endswith('.lean')]
src += [(ls, srev, f) for f in git(ls, 'ls-tree', '-r', '--name-only', srev, 'LeanSVM').split() if f.endswith('.lean')]
hdr = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)')
decl, byname, full = {}, {}, {}
for d, r, f in src:
    t = git(d, 'show', r + ':' + f).split('\n')
    st = [(i, m) for i, m in ((i, hdr.match(l)) for i, l in enumerate(t)) if m]
    for k, (i, m) in enumerate(st):
        j = st[k + 1][0] if k + 1 < len(st) else len(t)
        while j > i + 1 and (t[j - 1].strip() == '' or t[j - 1].lstrip().startswith('--')): j -= 1
        name = m.group(2); key = ('svm' if d == ls else 'perc') + ':' + f + ':' + name
        decl[key] = (j - i, ' '.join(t[i:j]))
        byname.setdefault(name.split('.')[-1], []).append(key); full.setdefault(name, []).append(key)
tok = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
def links(w, strict):
    s = w.split('.')[-1]
    if not strict: return byname.get(s, [])
    cs = byname.get(s, [])
    if len(cs) == 1 and len(s) >= 6: return cs
    return full.get(w, []) if '.' in w else []
def closure(k, strict):
    seen, todo = set(), [k]
    while todo:
        x = todo.pop()
        if x in seen: continue
        seen.add(x)
        for w in set(tok.findall(decl[x][1])):
            for c in links(w, strict):
                if c not in seen: todo.append(c)
    return seen
print(f"# percolator-lean {rev}, lean-svm {srev[:7]}")
for n in sys.argv[4:]:
    ks = [k for k in decl if k.startswith('perc:') and k.split(':')[2].split('.')[-1] == n]
    if not ks: print(n, '?'); continue
    for strict in (True, False):
        c = closure(ks[0], strict)
        p = sum(decl[x][0] for x in c if x.startswith('perc:')); s = sum(decl[x][0] for x in c if x.startswith('svm:'))
        print(f"{n} | {decl[ks[0]][0]} | {'strict' if strict else 'loose'} | {p} | {s} | {len(c)}")
