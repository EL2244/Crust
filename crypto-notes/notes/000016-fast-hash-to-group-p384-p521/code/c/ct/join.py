#!/usr/bin/env python3
"""join.py cells.csv...: joins runs of the timing test on several processors as results/timing.csv and prints the body
of their record.  Fails where controls are missing or misbehaved, and on a cell that does not pass unless differences.txt names it."""
import csv
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
KEEP = "processor lib set op switch verdict cycles limit_shift limit_late limit_scatter limit_single finer finer_limit classes processes largest".split()
CONTROLS = {"clean": "pass", "branch": "differs", "branch_rare": "differs", "lookup_large": "differs"}
rows = [r for f in sys.argv[1:] for r in csv.DictReader(open(f))]
named = [line.split(" # ") for line in (HERE / "differences.txt").read_text().splitlines() if line[:1] not in "#"]
out = HERE.parents[2] / "results/timing.csv"
with open(out, "w") as f:
    w = csv.DictWriter(f, KEEP, extrasaction="ignore", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)

for modes in False, True:
    part = [r for r in rows if (r["switch"] != "none") == modes]
    with open(out.with_suffix(".part"), "w") as f:
        w = csv.DictWriter(f, rows[0])
        w.writeheader()
        w.writerows(part)
    print(subprocess.check_output([sys.executable, HERE.parents[4] / "tools/ct/table.py", f.name], text=True))
    Path(f.name).unlink()

bad = 0
for r in rows:
    cell = " ".join(r[k] for k in KEEP[:5])
    if r["lib"] == "control":
        if not r["verdict"].startswith(CONTROLS[r["op"]]):
            bad += 1
            print("CONTROL", cell, r["verdict"])
    elif not r["verdict"].startswith("pass"):
        why = next((why for pattern, why in named if re.fullmatch(pattern, cell)), None)
        bad += why is None
        print(f"{r['verdict']}: {cell}: {r['largest'].split(';')[0] or 'finer ' + r['finer']} of {r['cycles']}: {why or 'NOT NAMED'}")
cells = [r for r in rows if r["lib"] != "control"]
for run in {(r["processor"], r["switch"]) for r in cells}:
    if {r["op"] for r in rows if r["lib"] == "control" and (r["processor"], r["switch"]) == run} != set(CONTROLS):
        bad += 1
        print("NO CONTROLS", *run)
print(f"{len(cells)} cells on {len({r['processor'].split(',')[0] for r in rows})} processors, "
      f"{sum(r['verdict'].startswith('pass') for r in cells)} pass; {len(rows) - len(cells)} controls")
sys.exit(bad > 0)
