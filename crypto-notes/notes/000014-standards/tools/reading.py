#!/usr/bin/env python3
"""reading.py draw SEED   draws rows of the clause tables, to be read beside their clauses
reading.py             counts the outcomes in results/reading.tsv, for the sample also by weight

A draw has 300 rows of kind defined, shared among the documents by their number of such rows and at least one each, and
100 rows of kind guidance or omitted, each row equally likely. A row stands for `weight` rows of the tables.
`order` ranks the defined rows at random, and faults are planted in the first 40 that can take one."""
import collections, csv, glob, os, random, sys

DEFINED, OTHER = 300, 100
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
tsv = lambda path: csv.DictReader(open(path), delimiter="\t", quoting=csv.QUOTE_NONE)

def draw(seed):
    rng, defined, other = random.Random(seed), {}, []  # the Mersenne Twister
    for path in sorted(glob.glob("lean/Standards/*/clauses.tsv")):
        doc = path.split("/")[-2]
        rows = [(doc, r["clause"], r["kind"], i + 1) for i, r in enumerate(tsv(path))]
        rng.shuffle(rows)
        defined[doc] = [r for r in rows if r[2] == "defined"]
        other += [r for r in rows if r[2] in ("guidance", "omitted")]
    share = dict.fromkeys(defined, 1)  # the method of equal proportions
    while sum(share.values()) < DEFINED:
        share[max(share, key=lambda d: len(defined[d]) ** 2 / (share[d] * (share[d] + 1)))] += 1
    drawn = [(*r, len(defined[d]) / n) for d, n in share.items() for r in defined[d][:n]]
    order = rng.sample(range(DEFINED), DEFINED)
    step = len(other) / OTHER  # every step-th row from a random start, so that documents get their share
    start = rng.random() * step
    drawn += [(*other[int(start + i * step)], step) for i in range(OTHER)]
    print("document\tclause\tkind\tline\tweight\torder")
    for i, (*r, weight) in enumerate(drawn):
        print(*r, f"{weight:.2f}", order[i] + 1 if i < DEFINED else "", sep="\t")

def count():
    rows, weights = collections.Counter(), collections.Counter()
    for r in tsv("results/reading.tsv"):
        for outcome in r["outcome"].split("; "):
            rows[r["test"], r["kind"], outcome] += 1
            weights[r["test"], r["kind"], outcome] += float(r["weight"] or 0)
    for key, n in sorted(rows.items()):
        print(*key, n, f"{weights[key]:.0f} rows of the tables" * bool(weights[key]), sep="\t")

draw(int(sys.argv[2])) if sys.argv[1:2] == ["draw"] else count()
