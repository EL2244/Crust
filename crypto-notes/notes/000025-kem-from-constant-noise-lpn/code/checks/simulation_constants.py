"""Arithmetic of the simulation and of the proof of the security theorem, in floating point.

Probabilities and counts are in units of epsilon, at U = 2^7 keys and N = 2^64 challenges.
"""
from math import log2, sqrt

n, k, w, L = 1371904, 4032, 27, 20736
bits = 64 * (n + L)          # entries of the noisy matrix
ct = 8 * 7718836             # bits of a ciphertext
call = 153600                # the cost of a hash query
q = 2**143 / call            # hash queries
evaluated = q / 2**24        # evaluated message inputs
queries = 2**116.1           # decapsulation queries
challenges = 2**107


def below(name, value, bound):
    print(f"{name:34s} 2^{log2(value):9.3f} < 2^{log2(bound):9.3f}")
    assert value < bound, name


# The bad events.
below("hash queries", q, 2**125.78)
events = [
    ("(a) repeated seeds", 3.5 * 2**64 * challenges / 2**256, 2**-83),
    ("(b) a secret seed is queried", q * 4 * 2**64 / 2**256, 2**-64),
    ("(c) an unseen salt", queries * 2**64 / 2**256, 2**-75),
    ("(d) sigma is not new", evaluated * (q + evaluated + 2**64) / 2**256, 2**-28),
    ("(e) r_0 is guessed", queries * 2**-254, 2**-137),
    ("(f) equal tags", q * (2**130 + 2**64) / 2**384, 2**-127),
    ("(g) failure", 2**101.78 * 2**7 * 2**-117.7, 0.0021),
    ("(h) an early query", q / 2**256, 2**-130),
]
for e in events:
    below(*e)
below("all, with the compression", sum(e[2] for e in events) + 2**-83 + challenges * 2**-131, 0.003)

# The cost of a run of the simulation.
below("evaluated input", 29100 * 2**24 + 21000 * bits + 2**28 + 128 * 25000, 0.92 * call * 2**24)
below("decapsulation query", 2 * ct + 2000, 2**26.9)
below("challenge", 2**35.98 + 2**28, 2**36)
draws = L * w * 200 * (21 + 42)  # rejection sampling of the sets, cut off at 2^-300
below("key", 2 * n * k + L * w * 3 * k + draws + 4 * 8 * 10450984, 2**35)
below("key and the solver's share", 2**35 + 2**37.6, 2**38)

# The hybrids, and the costs of the two solvers.
below("root of N p_0", 1.016 * sqrt(q / 128 * 2**7 / 2**130), 0.236)
below("advantage", 0.966**2 + 0.003, 0.94)
below("LPN solver", 0.98 * 2**245 + 2**243.62 + 2**230.1 + 2**144, 2**245.5)
below("SD solver, one key", 0.99 * 2**182.7 + 2**144, 2**182.7)
below("memory", 2**143 + 2**142.5 + 2**64, 2**144)
