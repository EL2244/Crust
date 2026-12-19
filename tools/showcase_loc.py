#!/usr/bin/env python3
"""Lines behind the Showcase theorems (SHOWDOWN.md): for each entry module, the module-level import closure
(every `perc.X` / `svm.X` module it names, transitively), split into the Showcase proof files, the rest of
percolator-antt (handler models, post records, INV-1/2/3, exits, ...) and svm-antt (its share). Raw `wc -l`
lines, comments included. Run from the repo root: python3 tools/showcase_loc.py"""
import re, pathlib
ROOT = pathlib.Path(__file__).resolve().parent.parent
SVM = ROOT.parent / "svm-antt"
def path(mod):
    parts = mod.split(".")
    base = SVM if parts[0] == "svm" else ROOT
    p = base / "src" / ("/".join(parts[1:]) + ".antt")
    return p if p.exists() else None
def refs(p):
    t = p.read_text()
    out = set()
    for m in re.finditer(r"\b((?:perc|svm)(?:\.[A-Z][A-Za-z0-9]*)+)", t):
        q = m.group(1).split(".")
        for k in range(len(q), 1, -1):
            if path(".".join(q[:k])): out.add(".".join(q[:k])); break
    return out
def closure(mod):
    seen, todo = set(), [mod]
    while todo:
        m = todo.pop()
        if m in seen or not path(m): continue
        seen.add(m); todo += refs(path(m))
    return seen
def lines(m): return len(path(m).read_text().splitlines())
for entry in ["perc.Showcase.Counter", "perc.Showcase.ChargeFx", "perc.Showcase.CounterSum", "perc.Showcase.Realize", "perc.Showcase.RealizeFx", "perc.Showcase.PnlTrace", "perc.Showcase.Winner", "perc.Showcase.WinnerFx", "perc.Showcase.WinnerClaim", "perc.Showcase.WinnerClaimFx", "perc.Showcase.CounterFx"]:
    c = closure(entry)
    sc = sorted(m for m in c if m.startswith("perc.Showcase"))
    pr = sorted(m for m in c if m.startswith("perc.") and not m.startswith("perc.Showcase"))
    sv = sorted(m for m in c if m.startswith("svm."))
    print(f"{entry}: showcase {sum(map(lines, sc))} ({', '.join(m.split('.')[-1] + ' ' + str(lines(m)) for m in sc)})")
    print(f"  rest of percolator-antt {sum(map(lines, pr))} in {len(pr)} modules; svm-antt {sum(map(lines, sv))} in {len(sv)} modules")
