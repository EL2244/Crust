"""Checks the decimal constants in the paper's proofs and computes its table."""
from math import floor, log2, sqrt


def check(what, value, bound):
    print(f"  {what}: {value:.6g} <= {bound:.6g}")
    assert value <= bound


def advantage(q, c):
    return 15 * q * sqrt((q + 4) / 2**c)


def least_cost(c):
    """The least q at which 15 q sqrt((q + 4) / 2^c) reaches 1/2, in exact arithmetic."""
    low, high = 1, 1 << (c // 3 + 2)
    while low < high:
        q = (low + high) // 2
        if 900 * q * q * (q + 4) >= 1 << c:
            high = q
        else:
            low = q + 1
    return low


EIGENVALUE = (3 + sqrt(5)) / 2  # the larger one of the form 2a^2 + 2ab + b^2

print("The sponge, with r >= 8 and tau <= 1/72")
check("kappa^2", 1 / (1 - 1 / 18432), 1.0001)
check("(kappa - 1) / tau", 1.0001 / 512, 1 / 500)
check("(kappa - 1)^2 / tau", 1 / (500**2 * 72), 1e-6)
check("share of excluded answers / tau", 1 + 1 / 256, 1.004)
check("lambda^2 / tau", 1.004 * 1.0001, 1.005)
check("extending a path", sqrt(EIGENVALUE * 1.005), 1.63)
check("|u_U - u_J|^2 / tau", 2 * 1.0001 / 256, 1 / 100)
check("inverse query", sqrt((2 + sqrt(2)) * 1.005), 1.86)
check("permutation query", 3 + 1.86 + 1 / 16, 5)
check("known entries", 3.5 / 16, 0.22)
check("one block of a construction query", 0.22 + 0.04 + 1.63 + 0.07, 2)
check("adjoint", 10 * sqrt(6 / 5), 11)
check("difference of square roots", 8 * sqrt(2), 12)
check("advantage", 2 / sqrt(1 / 128 + 1 / 100), 15)

print("Merkle-Damgard")
check("extending a path", sqrt(EIGENVALUE), 1.62)
check("known entries", sqrt(2) / 16, 0.09)

print("Table 1: r, c, min(r, c)/9, log2 of the cost of advantage 1/2, c/3")
for name, r, c in [("SHAKE128", 1344, 256), ("SHA3-224", 1152, 448), ("SHA3-256, SHAKE256", 1088, 512),
                   ("SHA3-384", 832, 768), ("SHA3-512", 576, 1024), ("Ascon", 64, 256)]:
    ours = floor(10 * log2(least_cost(c))) / 10
    print(f"  {name:20}{r:5}{c:6}{min(r, c) / 9:7.1f}{ours:7.1f}{c / 3:7.1f}")

print("The bound at q = 2^64")
for c in (256, 512):
    print(f"  c = {c}: 2^{log2(advantage(2**64, c)):.1f}")
