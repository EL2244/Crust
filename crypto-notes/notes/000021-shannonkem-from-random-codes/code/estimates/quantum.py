"""Quantum decoding. The cost of a circuit is lg(gates x depth), for success probability 1/2.

Only Toffoli gates and their layers count, and the outermost search is not charged
for uncomputing its iterations. These costs therefore cannot be compared with NIST's
figures for key search on AES, which count all Clifford and T gates. In that unit
the circuits here would cost about 9 bits more, at the least.
"""
from math import ceil, exp2, expm1, inf, log2, pi, sqrt

from classical import admissible, nested_success
from common import bias, least, lgC, minimize


def baseline(n, r, t):
    """Grover search on Prange's algorithm, at one gate an iteration."""
    return 2 * log2(pi / 8) + lgC(n, t) - lgC(r, t)


def prange(n, r, t):
    """The same with the elimination circuit of ePrint 2022/1771."""
    return baseline(n, r, t) + log2(r * (r - 1) * (3 * n - r + 5) / 6 * (r - 1))


def list_search(K, calls):
    """A circuit without memory that finds four errors among K columns, amplified by
    `calls` calls. Returns its gates, layers, success probability and rows."""
    size = ceil(log2(K))
    address = round(log2(K)) + 1  # the rows that give each column its place
    occupied = -expm1(-K / 2**address)
    column_kept = occupied * 2**address / K
    width, stages, shifts = 2 ** (address - 1), address - 2, 2 ** (address - 2)
    load = occupied**2
    for _ in range(stages):  # a stage of the butterfly drops one of two entries that meet
        load -= load**2 / 4
    rest = ceil(log2(shifts * width * 2 * load**2)) + 5  # rows that make false matches rare
    rows = address + stages + rest

    # Four errors split into two pairs in three ways. The shifts that we try include
    # two of the three with probability 3/4, and none otherwise.
    pairs_kept = (load / occupied**2) ** 2
    found = 3 / 4 * column_kept**4 * (1 - (1 - pairs_kept) ** 2)

    sort_gates = 2**size * size * (size + 1) / 4 * (address + rows) + width * address * rows
    sort_layers = size * (size + 1) / 2 * (ceil(log2(address)) + 1) + address
    one_shift = 2 * width + stages * width * (rest + stages / 2 + 4) + 2 * width * (rest + 1)
    searched = 2 * log2(calls)  # bits of the shift in superposition; copies try the others
    gates = max(1, shifts / calls**2) * one_shift + searched * width / 2 * (stages + rest + 1)
    layers = searched + 1 + 3 * stages + ceil(log2(rest + 2))
    return sort_gates + calls * gates, sort_layers + calls * layers, found, rows


def nested(n, r, t):
    """Four stages of partial eliminations above that circuit, each of them amplified."""
    K = n - r

    def cost(point):
        calls, copies = point[4:9], point[9:13]
        if min(calls + copies) < 1:
            return inf
        gates, layers, found, last = list_search(K, calls[4])
        rows = [round(u) for u in point[:4]] + [last]
        if not admissible(r, t, rows):
            return inf
        for i in reversed(range(5)):
            u, v = ([r] + rows)[i:i + 2]  # permute the columns, and eliminate from u rows to v
            gates += ceil(log2(K + u)) * u * K + 2 / 3 * u**3 + u * v * K
            layers += 2 * ceil(log2(K + u)) + u - v
            if i:
                gates, layers = gates * calls[i - 1] * copies[i - 1], layers * calls[i - 1]
        branches = [c * i**2 for c, i in zip(copies, calls)]
        return baseline(n, r, t) + log2(gates * layers / nested_success(n, r, t, rows, branches, found))

    return minimize(cost, [x * r / t for x in (40, 16, 7, 2.5)] + [200, 30, 10, 6, 60] + [2.5, 3, 3, 8])[0]


def free_light_checks(n, r, t):
    """lg of the Grover iterations over the lightest parity checks that would find all
    the errors, if these checks could be drawn in superposition."""
    # The pool has 2^24 times as many checks as show their bias, so that its own bias
    # is close to the expected one.
    w = least(lambda w: lgC(n, w) - (n - r) >= 24 - 2 * bias(n, w, t), 0, n // 4)

    def next_error(left):
        test = pi / (exp2(bias(n, w, left - 1)) - exp2(bias(n, w, left + 1)))
        return pi / 4 * sqrt(n / left) * test

    return log2(sum(next_error(left) for left in range(t, 1, -1)))
