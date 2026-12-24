#!/usr/bin/env python3
"""Holds lattice.md and proofs.md to the stored outputs, and runs their examples.

Every table row and every line that begins with > in an output is on its page, and every row of numbers in lattice.md is in an output.
proofs_tables.py and bench/report.py write the tables of proofs.md and timings.md themselves.
"""
import contextlib, io, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
os.chdir(HERE.parent)
bad = []
for page, outputs in (("lattice.md", ("lattice.out", "test_lattice.out")),
                      ("proofs.md", ("test_proofs.out",))):
    text, lines = (HERE / page).read_text(), [l for o in outputs for l in (HERE / o).read_text().splitlines()]
    bad += [f"{page} lacks: {l}" for l in lines if l.startswith("| ") and l not in text.splitlines() or l.startswith("> ") and l[2:] not in text]
    if page == "lattice.md":
        lines += (HERE / "compare_estimator.out").read_text().splitlines()  # the page has one of its tables
        bad += [f"no output has: {l}" for l in text.splitlines() if re.search(r"\| [*+−]*\d[^a-z|/]*\|", l) and l not in lines]
    for code in re.findall(r"```python\n(.*?)```", text, re.S):
        with contextlib.redirect_stdout(io.StringIO()):
            exec(code, {})
sys.exit("\n".join(bad) or None)
