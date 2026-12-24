#!/usr/bin/env python3
"""Print the paper's table of sizes. The last four columns are rounded logarithms to base 2."""
from itertools import count
from math import log2


def sizes(l):
    """Return k, the bits in an entry, and the four columns of the table for lists of length 2^l."""
    d = next(d for d in range(l) if 2 * 3**d >= l * 2**d)
    m, k = 2**l, 2**d
    entry = (k + d - 1) * l
    sent = (k * m + 1) * ((k - 1) * l + entry)    # km + 1 puzzles: k - 1 targets and a tag
    party = 3 * k**2 * m
    proved = (m**2 - 220 * k**2 * m) // 6400      # largest T with 3200 T/m^2 + 110 k^2/m <= 1/2
    attack = k * m * (k * m + m)                  # read every table and hash its m or so solutions
    return k, entry, sent, party, proved, attack


print("  l     k  entry bits    sent   party  proved  attack")
for l in (32, 48, 71, 128):
    k, entry, *columns = sizes(l)
    print(f"{l:3} {k:5} {entry:11}", *(f"{log2(x):7.0f}" for x in columns))

least = next(l for l in count(12) if sizes(l)[4] >= 2**128)    # the theorem needs l >= 12
print(f"The smallest l at which the proved bound reaches 2^128 is {least}.")
