#!/usr/bin/env python3
"""Lists the triples P = (x, y, z) such that words realize all of P, P' and P''.

Usage: python3 horn.py M LIMIT      (M is the number m, and LIMIT the largest x)

A star marks each P for which P + (0,0,1) and P + (0,0,2) are also on the list.
"""
import sys


def linked(x, y, z):
    """P, P' and P''."""
    return (x, y, z), (x + z, x - z, 2 * y + z - x), (y + z, x - y, y - z)


def survives_subtraction(triple, m):
    """A quick necessary condition: subtraction never reaches a forbidden triple."""
    if min(triple) < m:
        return False
    while True:
        z, y, x = sorted(triple)
        if x - y - z < m:
            return x - y - z > -m
        triple = y, z, x - y - z


def realized(triple, m):
    """Merges the positions that the three borders force to hold equal letters.
    A word exists if and only if the positions after the prefixes stay apart."""
    n = sum(triple) - m
    borders = [entry - m for entry in triple]
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for length in borders:
        for i in range(length):
            parent[find(n - length + i)] = find(i)
    return len({find(length) for length in borders}) == 3


def horn(m, limit):
    for x in range(m, limit + 1):
        # The entries of P' and P'' must be positive, and x - y - z must exceed -m.
        for y in range(m, x):
            for z in range(max(m, x - 2 * y), min(y, x - y + m)):
                triples = linked(x, y, z)
                if (all(survives_subtraction(t, m) for t in triples)
                        and all(realized(t, m) for t in triples)):
                    yield x, y, z


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    points = set(horn(int(sys.argv[1]), int(sys.argv[2])))
    for x, y, z in sorted(points):
        star = " *" if {(x, y, z + 1), (x, y, z + 2)} <= points else ""
        print(f"{x} {y} {z}{star}")
