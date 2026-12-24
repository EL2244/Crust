"""Prints the attack estimates of the paper. Costs are binary logarithms."""
from collections import namedtuple
from math import exp2, log2, pi

import classical
import quantum
from common import lgC

Set = namedtuple("Set", "level assumed k r t key_vectors sender_vectors message chain")
SETS = [Set(143, 167, 63744, 64044, 248, 84, 78, 144, 2**12),
        Set(207, 232, 108288, 108677, 332, 112, 102, 208, 2**12),
        Set(272, 298, 182272, 182739, 428, 126, 120, 264, 2**13)]
SLOTS = 256
HASH_GATES, HASH_LAYERS = 17.2, log2(194)  # one call of the Keccak permutation

# The instances (n, r, t) of the quantum theorems.
LONGER = {"level 1, key": (145408, 63960, 248),
          "level 1, ciphertext": (146048, 64044, 249),
          "level 1, many ciphertexts, key": (140032, 63960, 248),
          "level 1, many ciphertexts, ciphertext": (140032, 64044, 249),
          "level 3, key": (239424, 108565, 332),
          "level 3, ciphertext": (238560, 108677, 333),
          "level 5, key": (393920, 182613, 428),
          "level 5, ciphertext": (389280, 182739, 429)}


def heading(name, columns=("level 1", "level 3", "level 5")):
    print(f"\n{name:60}" + "".join(f"{c:>11}" for c in columns))


def show(name, values):
    print(f"  {name:58}" + "".join(f"{v:11.2f}" for v in values), flush=True)


def each(estimate, **options):
    return [estimate(2 * s.k, s.r, s.t, **options) for s in SETS]


def decoding():
    heading("Information-set decoding")
    show("assumed cost", [s.assumed for s in SETS])
    show("baseline: Prange's iterations", each(classical.baseline))
    show("Prange, bit operations", each(classical.prange))
    show("BJMM with column swaps", each(classical.bjmm))
    costs, points = zip(*each(classical.nested))
    show("pairs with nested eliminations", costs)
    for i, name in enumerate(["u_1", "u_2", "u_3", "m_1", "m_2", "m_3"]):
        show(f"  {name} (no logarithm)", [p[i] for p in points])
    show("  1/phi (no logarithm)", [1 / p[6] for p in points])
    show("  entries per iteration replaced (no logarithm)", each(classical.entries_per_iteration))
    bounds, errors, lists = zip(*each(classical.hoss))
    show("lower bound for BJMM that omits the merged lists", bounds)
    show("  errors that it looks for (no logarithm)", errors)
    show("  length of the last lists that it omits", lists)

    heading("Dual attacks")
    costs, bets, errors, dimensions = zip(*each(classical.dual))
    show("with an ideal auxiliary code", costs)
    show("  bets", bets)
    show("  errors in the information set (no logarithm)", errors)
    show("  dimension of the auxiliary code (no logarithm)", dimensions)
    weights, needed, rows = zip(*each(classical.lightest_checks))
    show("least weight of a check, in percent of n", [50 * w / s.k for w, s in zip(weights, SETS)])
    show("checks of that weight that show their bias", needed)
    show("rows of eliminated matrices for one such check", rows)

    heading("Algebraic attacks")
    show("two errors in the information set", each(classical.algebraic_two_errors))
    show("degree 2 with ten times the reach, one step a monomial",
         [cost for cost, _ in each(classical.algebraic, factor=10, degrees=[2])])
    for exponent, name in ((1, "one step a monomial"), (2, "monomials squared")):
        costs, degrees = zip(*each(classical.algebraic, exponent=exponent))
        show(name, costs)
        show("  best degree (no logarithm)", degrees)
        for what, targets in (("baseline", each(classical.baseline)), ("assumed cost", [s.assumed for s in SETS]),
                              ("cost for 2^20 ciphertexts", (185.1, 250.1, 316.2)), ("cost for many keys", (215, 280, 340))):
            show(f"  factor at the {what} (no logarithm)",
                 [classical.algebraic_factor(2 * s.k, s.r, s.t, x, exponent) for s, x in zip(SETS, targets)])

    heading("Quantum decoding, gates x depth", ("baseline", "Prange", "nested", "lists only", "one error"))
    for name, code in LONGER.items():
        base = quantum.baseline(*code)
        show(name, [base, quantum.prange(*code), quantum.nested(*code),
                    base + log2(classical.entries_per_iteration(*code)), base - classical.lee_brickell_saving(*code)])

    heading("If the lightest checks could be drawn in superposition")
    one = [quantum.free_light_checks(2 * s.k, s.k, s.t) for s in SETS]
    show("key search on AES at depth 2^40, gates", [product - 40 for product in (157, 221, 285)])
    show("one vector of the key, iterations", one)
    show("all vectors of the key, iterations", [x + log2(s.key_vectors) for x, s in zip(one, SETS)])
    for part in ("key", "ciphertext"):
        show(f"instance of the quantum theorems for the {part}",
             [quantum.free_light_checks(*LONGER[f"level {level}, {part}"]) for level in (1, 3, 5)])


def kem():
    def guess(s):  # gates for testing one message against the tag
        return log2(s.chain + 1) + HASH_GATES

    def key_vector(s, checks):
        return classical.baseline(2 * s.k, checks, s.t) - log2(s.key_vectors)

    def noise(s):  # two secret vectors overlap in an odd number of positions
        return sum(exp2(lgC(s.t, a) + lgC(2 * s.k - s.t, s.t - a) - lgC(2 * s.k, s.t)) for a in range(1, 40, 2))

    def all_right(s):
        return s.sender_vectors * log2(1 - noise(s))

    heading("Attacks on the KEM")
    show("key search on AES, gates", [s.level for s in SETS])
    show("guessing the message, gates", [s.message - 1 + guess(s) for s in SETS])
    show("  by Grover search, gates", [s.message / 2 + log2(pi / 4) + guess(s) for s in SETS])
    show("  by Grover search, gates x depth",
         [s.message + 2 * log2(pi / 8) + guess(s) + log2(s.chain + 1) + HASH_LAYERS for s in SETS])
    show("any vector of the key, iterations", [key_vector(s, s.k) for s in SETS])
    for many in (20, 64):
        show(f"any vector of 2^{many} ciphertexts, iterations",
             [classical.baseline(2 * s.k, s.k + s.key_vectors, s.t) - log2(s.sender_vectors) - many for s in SETS])
    show("one failure for the worst key, proved lower bound",
         [bits + 14 + log2(s.chain / 1.004) for s, bits in zip(SETS, (128, 192, 256))])
    show("one leaked vector: cost per success",
         [s.message - s.sender_vectors + guess(s) - all_right(s) for s in SETS])
    show("  chance that all its bits are right", [all_right(s) for s in SETS])
    show("leaked decoding table: any vector of the key, iterations",
         [key_vector(s, s.k + s.sender_vectors * SLOTS) for s in SETS])


if __name__ == "__main__":
    decoding()
    kem()
