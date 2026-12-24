"""The tables Psi_0, ..., Psi_R of a monotone rule, from the parameters in rules.json.

Types, sums and messages are numbered from 0 in increasing order: the type 2j - 81, the
sum 2s - 126 and the message 2m - 63 have the numbers j, s and m. In the last round the
message 2m - top has the number m.
"""
from fractions import Fraction
from math import floor, isqrt

LEVELS, TYPES, SUMS = 64, 82, 127
UNIT = 2 ** 60


def clip(x, width, cubic, quintic):
    """A smooth odd map from the real line to (-1, 1), with all numbers in units of 1/UNIT."""
    y = (isqrt((x + UNIT) ** 2 + width ** 2) - isqrt((x - UNIT) ** 2 + width ** 2)) // 2
    square = y * y // UNIT
    return y + y * (UNIT - square) * (cubic + quintic * square // UNIT) // UNIT ** 2


def complete(upper_half, top):
    """Adds the extreme type and the negative types to the rows of the types 1, 3, ..., 79."""
    upper_half = upper_half + [[top] * SUMS]
    return [[top - m for m in reversed(row)] for row in reversed(upper_half)] + upper_half


def tables(rule):
    """The list of the tables, each indexed by type and sum."""
    labels = [Fraction(rule["theta"]) * tau / 80 for tau in range(1, 80, 2)]
    result, step = [], 0
    for numbers in rule["rounds"]:
        linear, cubic, *shape = (x * UNIT // 1000 for x in numbers)
        offsets = [floor(linear * y + cubic * y ** 3) for y in labels]
        if shape:
            width, gain, *bend = shape
            rows = [[(UNIT + clip(x + step * (s - 63), width, *bend)) * LEVELS // (2 * UNIT)
                     for s in range(SUMS)] for x in offsets]
            result.append(complete(rows, LEVELS - 1))
            step = 2 * gain // LEVELS
        else:
            shifts = [(2 * x + step) // (2 * step) for x in offsets]
            top = 2 * (LEVELS + max(shifts))
            result.append(complete([[top // 2 + x + s - 63 for s in range(SUMS)] for x in shifts], top))
    return result


def has_properties(Psi, depth):
    """The properties of the tables that the proof uses."""
    ok = len(Psi) == depth + 1
    for t, table in enumerate(Psi):
        top = table[-1][0] if t == depth else LEVELS - 1
        ok &= len(table) == TYPES and table[-1] == [top] * SUMS
        ok &= all(table[j][s] + table[-1 - j][-1 - s] == top for j in range(TYPES) for s in range(SUMS))
        ok &= all(list(line) == sorted(line) for line in [*table, *zip(*table)])
    ok &= all(row == [row[0]] * SUMS for row in Psi[0])
    ok &= all(row == [row[0] + s for s in range(SUMS)] and 0 < row[0] for row in Psi[-1][1:-1])
    return ok
