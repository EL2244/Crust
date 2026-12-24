#!/usr/bin/env python3
"""Counts the variables that one squaring v = u^2 adds to the word equation of Section 6.

Usage: python3 variables.py

Builds the two sides of the equation and checks that each variable occurs once on each side.
"""
from itertools import count

# Lower-case symbols are letters and the others are variables.
DIVISIBILITY = ["a X Z1 = Z1 a Y", "Z2 b Y = b X Z2"]
BORDERS = ["A1 a1 V1 = L2 A2", "A2 a2 V2 = L3 A3", "A3 a3 V3 = L1 A1",
           "L3 B3 = B1 a1 V1", "L1 B1 = B2 a2 V2", "L2 B2 = B3 a3 V3"]
UNKNOWN = ["X = X"]

left, right = [], []
copies = count()


def append(system):
    """Joins a copy of the system, with new variables, to the equation. Returns their number."""
    copy = next(copies)
    new = set()
    for equation in system:
        for side, text in zip((left, right), equation.split("=")):
            variables = [(s, copy) for s in text.split() if s[0].isupper()]
            side.extend(variables)
            new.update(variables)
    return len(new)


total = {"systems E": 0, "divisibility": 0, "unknowns": 0}
for square in ("K^2", "(K+u)^2", "(K+2u)^2"):
    # The value of the square, the entries of P, and the unknown for x >= v.
    for unknown in ("square", "x", "y", "z", "x - v"):
        total["unknowns"] += append(UNKNOWN)
    for triple in range(9):
        total["unknowns"] += append(UNKNOWN)             # lambda_0 >= 1
        for letters in ("a b b", "b a b"):
            total["systems E"] += append(BORDERS)
    for j in range(4):
        total["unknowns"] += append(UNKNOWN)             # lambda_1 >= 1
        total["unknowns"] += append(UNKNOWN)             # lambda_2 >= 0
        total["divisibility"] += append(DIVISIBILITY)

assert len(set(left)) == len(left) and sorted(left) == sorted(right)
assert len(left) == sum(total.values()) > 700
for name, number in total.items():
    print(f"{number:4} variables for {name}")
print(f"{len(left):4} variables for one squaring, besides those for u and v")
