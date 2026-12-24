"""Prints the coordinates of the three curves in Figure 1, and checks them against tex/fig-bounds.tex.
A point (x,y) means that at 2^x queries the bound is 2^y."""
import re
from math import log2
from pathlib import Path
from constants import gunsing, kim, ours, last

figure = (Path(__file__).resolve().parent.parent / "tex" / "fig-bounds.tex").read_text()

for name, bound in ("Gunsing et al.", gunsing), ("Kim", kim), ("this paper", ours):
    # A curve ends where the bound reaches 1, or at the cap of 2^121 queries.
    end = last(lambda q: bound(q) < 1)
    xs = [x for x in range(64, 122, 2) if x < end] + [end]
    path = "--".join(f"({x:g},{log2(bound(2.0 ** x)):.1f})" for x in xs)
    assert path in re.findall(r"\] ([^\s;]+)", figure), name
    print(f"{name}: {path}")
