"""The bound for a walk on a line, at n = 2^64 blocks of h = 2^20 gates.

Only the terms for moving data are counted, with one private qubit for each gate.
The result is their size for n steps of the walk, divided by the attacker's n h
gates, for the best ratios kappa_i that are powers of two.
"""
from functools import cache
from math import log2

n, h = 2**64, 2**20
L, private, shared = 2 * n + 1, h, 3 * h


def bound(ratios):
    """The lemma's bound with V = 0 and S_0 = 0, where kappa_i = 2^ratios[i - 2]."""
    logs = [sum(ratios[j:]) for j in range(len(ratios))]  # lg L_1, lg L_2, ...
    u = [log2(4 * shared) + x for x in logs]
    stored = private + 4 * shared * sum(u)
    bracket = 3 * L * (stored + shared) / 2 ** logs[0]
    for i, (r, ui) in enumerate(zip(ratios, u), start=2):
        bracket += 2 ** (i + r) * (3 * stored + 3 * shared * (ui + 2) * (4 * ui + 1))
    return (2 * n + 2 * 2 ** logs[0]) * bracket / (n * h)


def best(top, stored):
    """The best ratios below lg L_1 = top, for a given number of stored qubits."""
    @cache
    def rest(i, x):
        if x == 0:
            return 0, ()
        u = log2(4 * shared) + x
        level = 3 * stored + 3 * shared * (u + 2) * (4 * u + 1)
        options = [(2 ** (i + r) * level + rest(i + 1, x - r)[0], (r, *rest(i + 1, x - r)[1]))
                   for r in range(3, x + 1)]
        return min(options, default=(float("inf"), ()))
    return rest(2, top)[1]


ratios = min((best(top, k * 1000 * h) for top in range(40, 66) for k in (2, 4, 6, 8)), key=bound)
print("lg kappa_i:", *ratios)
print("slowdown from moving data: 2^%.1f" % log2(bound(ratios)))
