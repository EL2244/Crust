"""collect.py CORE raw.csv: one line for each item, with the median over the processes of their lower quartiles and the
spread (largest less smallest, in percent of the median).  A process counts if its control of 60000 cycles is within 1%
and it took the window probe to be within 8% of the lowest value."""
import collections
import csv
import statistics
import sys

rows = list(csv.reader(open(sys.argv[2])))
good = {(r[0], r[1]) for r in rows if r[2] == "control" and abs(float(r[5]) / 60000 - 1) < 0.01}
window = {(r[0], r[1]): float(r[5]) for r in rows if r[2] == "window"}
good = {p for p in good if window[p] <= 1.08 * min(window.values())}
print("window", min(window.values()), "processes", len(good), "of", len(window), file=sys.stderr)
items = collections.defaultdict(list)
for program, process, item, form, samples, quartile, _ in rows:
    if (program, process) in good and int(samples) >= 8:
        items[*program.split("-"), item, form].append(float(quartile))
print("core,backend,curve,item,form,cycles,spread,processes")
for key, v in items.items():
    m = statistics.median(v)
    print(sys.argv[1], *key, round(m, 1) if m < 1000 else round(m), "%.1f" % (100 * (max(v) - min(v)) / m), len(v), sep=",")
