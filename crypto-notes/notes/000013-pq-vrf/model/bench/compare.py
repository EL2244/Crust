# compare.py DIR: the passes in DIR time the same operations as those in raw/, and each lowest median is within a factor of ten.
import json, sys
from pathlib import Path

def lowest(path):
    out = {}
    for r in map(json.loads, path.read_text().splitlines()): out[r["id"]] = min(r["ns"], out.get(r["id"], r["ns"]))
    return out

stored = sorted(Path(__file__).with_name("raw").glob("*.jsonl"))
bad = ["raw/ and DIR hold other files"] * (not stored or [p.name for p in stored] != sorted(p.name for p in Path(sys.argv[1]).glob("*.jsonl")))
for p in stored * (not bad):
    old, new = lowest(p), lowest(Path(sys.argv[1]) / p.name)
    bad += [f"{p.name}: {k} is in one list only" for k in old.keys() ^ new.keys()]
    bad += [f"{p.name}: {k} took {old[k]} ns and takes {new[k]}" for k in old.keys() & new.keys() if not 0.1 <= new[k] / old[k] <= 10]
sys.exit("\n".join(bad) or None)
