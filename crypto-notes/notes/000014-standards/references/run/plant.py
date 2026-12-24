#!/usr/bin/env python3
"""plant.py FILE…: prints up to three lines of each operation with every result changed, which a driver has to notice."""
import collections, sys
seen = collections.Counter()
for file in sys.argv[1:]:
    for line in open(file):
        args, _, results = line.partition(" => ")
        name, results = (args.split() or "#")[0], results.split()
        if results and not {"fail", "x", "-1"} & set(results):
            seen[name] += 1
            if seen[name] in (1, 8, 15):  # the numbers among the results of a DRBG tell its commands apart
                print(args, "=>", *(v if name.startswith("DRBG") and v[0] != "x" else v[:-1] + "10"[v[-1] != "0"] for v in results))
