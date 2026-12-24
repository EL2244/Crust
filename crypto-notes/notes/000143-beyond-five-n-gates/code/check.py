"""Checks the weights of the AND gates and the final sum of Section 9, in rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt

KAPPA, LAMBDA = F("1.035"), F("1.019")


def pair(w0, w1):
    return F(w0), F(w1)


# (rank, number of children): weights if the gate is a child, weights if it is a top gate
WEIGHTS = {
    (0, 0): (pair("1.19", "0.83"), pair("1.25", "0.75")),
    (0, 1): (pair("1.19", "0.83"), pair("1.2", "0.8")),
    (0, 2): (pair("1.19", "0.83"), pair("1.15", "0.85")),
    (1, 0): (pair("1.34", "0.64"), pair("1.3", "0.7")),
    (1, 1): (pair("1.19", "0.83"), pair("1.25", "0.75")),
    (2, 0): (pair("1.34", "0.64"), pair("1.3", "0.7")),
}
EXTERNAL = (KAPPA, KAPPA)
FROM_CHILD = sorted({w[::step] for w, _ in WEIGHTS.values() for step in (1, -1)})


def root(x):
    """A lower bound for the square root."""
    return F(isqrt(int(x * 10**24)), 10**12)


def left_side(rank, Y, Z, w):
    """An upper bound for the expression that has to be at most 1."""
    half = root(w[0] * w[1])
    if rank == 0:
        return sum(Y[y] * Z[z] / (4 * w[y * z]) for y, z in product((0, 1), repeat=2))
    if rank == 1:
        return KAPPA * LAMBDA * (Z[0] / w[0] + Z[1] / half) / 2
    return (KAPPA * LAMBDA) ** 2 / root(w[0] * half)


def argument_weights(rank, children):
    """All pairs (Y, Z). The argument y is external if the rank is positive."""
    return [(Y, Z) for Y, Z in product([EXTERNAL] + FROM_CHILD, repeat=2)
            if (Y != EXTERNAL) + (Z != EXTERNAL) == children and (rank == 0 or Y == EXTERNAL)]


def code_probabilities(rank, Y, Z, w):
    """The distributions used on the edges into a gate, each with the weights of that argument."""
    def scaled(p, q):
        return p / (p + q), q / (p + q)
    if rank == 0:
        term = [[Y[y] * Z[z] / w[y * z] for z in (0, 1)] for y in (0, 1)]
        return [(Y, scaled(*map(sum, term)))] + [(Z, scaled(*row)) for row in term]
    if rank == 1:  # with the square root rounded down and rounded up
        half = root(w[0] * w[1])
        return [(Z, scaled(Z[0] / w[0], Z[1] / h)) for h in (half, half + F(1, 10**12))]
    return []


# Section 9.3: the three inequalities, and the range of the code lengths.
for (rank, children), (child, top) in WEIGHTS.items():
    cases = [(rank, Y, Z, w) for Y, Z in argument_weights(rank, children) for w in (child, top)]
    largest = max(left_side(*case) for case in cases)
    assert largest <= 1
    assert sum(top) == 2 and max(top) / 2 < F("0.7")
    for case in cases:
        for argument, p in code_probabilities(*case):
            assert min(p) >= F(1, 16) and (argument != EXTERNAL or max(p) < F("0.7"))
    print(f"rank {rank}, children {children}: at most {ceil(largest * 10**4)}/10000")
assert KAPPA**10000 > 2**496 and (KAPPA**2 * LAMBDA) ** 10000 > 2**1264
print("log kappa > 0.0496, 2 log kappa + log lambda > 0.1264")

# Section 9.5, with n = 1.
S, NU, RHO, ETA = F("5.23"), F("0.08012"), F("0.49999"), F(1, 10**6)
STARS = F("0.00094"), F("0.00075")
P = NU / 2 - sum(STARS)
assert 2 * (3 * sum(STARS) + F("0.001")) < P / 2
for own, other in (STARS, STARS[::-1]):
    # The gain from the moves is linear in W, D and I, where W >= 2 - 2 eta and 0 <= D <= W/2.
    loss_per_argument = 2 * other + max(own - other, 0) / 2
    W = 2 - 2 * ETA
    gain = sum(STARS) * S - (3 * own - other) - loss_per_argument * W
    assert gain >= F("0.00357") - F("0.0019") * (W - 2)
    assert loss_per_argument <= F("0.0019") and 2 * (other - own) <= F("0.001")
assert F("0.0496") * P > F("0.0019")
hidden = RHO - F(3, 2) * (S - 1) * NU + F("0.126") * P + F("0.00357") - ETA
assert hidden > F(3, 10**5)
print(f"expected hidden bits: at least {float(hidden):.8f} n")
print("PASS")
