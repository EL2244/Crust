"""Bounds the probability that a vertex is bichromatic, and compares it with c - 10^-6
(Proposition 17.2).

usage: check_rules.py RECURSION [ROW ...], where RECURSION is the compiled recursion.c.
"""
import json
import subprocess
import sys
from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path

from enclosures import UNIT, Phi, density, exp_minus, peak
from rules import has_properties, tables

HERE = Path(__file__).resolve().parent
KEEP = 1 - Fraction(1, 10 ** 9)  # the factor lost in replacing a double integral by a sum
MILLION = 10 ** 6


def require(condition, what):
    if not condition:
        sys.exit("FAILED: " + what)


def fixed(x):
    return floor(x * 2 ** 56)


def root(x):
    """Encloses the square root of x."""
    low = isqrt(floor(x * 4 ** 40))
    return Fraction(low, 2 ** 40), Fraction(low + 1, 2 ** 40)


def decay(k):
    """Lower bounds on exp(-k 2^i) for i < 64."""
    x = floor(exp_minus(k)[0] * UNIT)
    for _ in range(64):
        yield fixed(Fraction(x, UNIT))
        x = x * x // UNIT


def type_masses(z, theta, sigma):
    """Lower bounds on q(tau | z) for tau = -81, -79, ..., 81. Those below 2^-40 are omitted."""
    ends = [(0, 0)] + [Phi((theta * j / 40 - z) / sigma) for j in range(-40, 41)] + [(1, 1)]
    masses = [fixed(right[0] - left[1]) for left, right in zip(ends, ends[1:])]
    return [x if x >= 2 ** 16 else 0 for x in masses]


def bichromatic(recursion, rule, b1, b2, sigma):
    theta, h = Fraction(rule["theta"]), Fraction(1, rule["steps"])
    rho1 = b1 / (1 + b2)
    var0 = 1 - rho1 ** 2
    var_minus = (1 + b2) / 2 * var0
    var_plus = (1 - 2 * b2) * var_minus
    require(0 < 2 * b2 < 1 and 0 < rho1 < 1 and b1 * MILLION % 1 == b2 * MILLION % 1 == 0, "b_1 and b_2")
    precision = 1 / sigma ** 2 + 1 / (4 * var_minus) + (Fraction(1, 4) + b1 ** 2 + 2 * b2 ** 2) / var_plus
    require(precision * h ** 2 <= Fraction("0.86"), "the step h")
    Psi = tables(rule)
    require(has_properties(Psi, rule["R"]), "the properties of the tables")

    # These three numbers only decide which terms are omitted.
    inner = floor((theta + Fraction("5.5") * sigma) / h)
    reach = floor(Fraction("6.3") * root(var0)[0] / h)
    cutoff = floor(Fraction("6.5") * root(var_plus)[0] / h * MILLION)

    data = [rule["R"], Psi[-1][-1][0], inner, reach, int(b1 * MILLION), int(b2 * MILLION), cutoff]
    data += [m for table in Psi for row in table for m in row]
    for z in range(-inner - reach, inner + reach + 1):
        data += type_masses(z * h, theta, sigma)
    # KEEP h^2 kappa_0(z, z_0) is this weight times exp(-(z_0 - rho_1 z)^2 / (2 var0)).
    data += [fixed(KEEP * h ** 2 * density(z * h, 1)[0] * peak(var0)[0]) for z in range(inner + 1)]
    # If z_1 and z_2 differ from any center by d_1 h and d_2 h, then KEEP h^2 kappa(z_1, z_2 | z, z_0)
    # is the product of the first weight at d_1 and at d_2, the second weight at d_1 + d_2, and
    # exp(-((z_1 + z_2)/2 - b_1 z + b_2 z_0)^2 / (2 var_plus)).
    scale = KEEP * h ** 2 / 2 * peak(var_plus)[0] * peak(var_minus)[0]
    for d in range(reach + 1):
        x = (d * h) ** 2 / (4 * var_minus)
        data += [fixed(exp_minus(x)[0]), fixed(scale / exp_minus(x / 2)[1])]
    k = (h / MILLION) ** 2 / 2
    data += [x for pair in zip(decay(k / var_plus), decay(k / (1 + b2) ** 2 / var0)) for x in pair]
    require(all(0 <= x < 2 ** 61 for x in data), "the range of the input")
    run = subprocess.run([recursion], input=" ".join(map(str, data)), text=True,
                         stdout=subprocess.PIPE, check=True)

    extreme = (Phi(-theta / root(1 + sigma ** 2)[0])[0]
               - 3 * Phi(-2 * theta / root(2 - 2 * rho1 + 2 * sigma ** 2)[1])[1])
    return 1 - 2 * (extreme + Fraction(int(run.stdout), 2 ** 56))


def main(recursion, *rows):
    constants, kernels, rules = (json.loads((HERE / (name + ".json")).read_text())
                                 for name in ("constants", "kernels", "rules"))
    for row in map(int, rows or range(1, len(constants) + 1)):
        constant, kernel, rule = constants[row - 1], kernels[row - 1], rules[row - 1]
        require(constant["R"] == kernel["R"] == rule["R"], "the depth")
        bound = bichromatic(recursion, rule, *(Fraction(kernel[name]) for name in ("b1", "b2", "sigma")))
        print(f"row {row}: R = {rule['R']}, theta = {rule['theta']}, h = 1/{rule['steps']}, "
              f"bichromatic with probability at most 0.{ceil(bound * 10 ** 7):07}", flush=True)
        require(bound * MILLION <= constant["c_millionths"] - 1, "the constant c")
    print("the constants c of these rows are verified")


if __name__ == "__main__":
    main(*sys.argv[1:])
