"""Verifies the inequalities that end the count of subfunctions, and prints their table.

The names are those of the paper's lemma on short chains. Every quantity is a polynomial
in xi = 2^(-2/3) with non-negative rational coefficients. We reduce it by xi^3 = 1/4 and
then bound it from above by xi < 0.63.
"""
from fractions import Fraction
from math import ceil

XI_ABOVE = Fraction(63, 100)
assert XI_ABOVE ** 3 > Fraction(1, 4)


class Number:
    """a + b xi + c xi^2."""

    def __init__(self, a, b=0, c=0):
        assert min(a, b, c) >= 0
        self.coefficients = [Fraction(a), Fraction(b), Fraction(c)]

    def __add__(self, other):
        return Number(*(x + y for x, y in zip(self.coefficients, number(other).coefficients)))

    def __mul__(self, other):
        product = [0, 0, 0]
        for i, x in enumerate(self.coefficients):
            for j, y in enumerate(number(other).coefficients):
                product[(i + j) % 3] += x * y / 4 ** ((i + j) // 3)
        return Number(*product)

    __radd__, __rmul__ = __add__, __mul__

    def above(self):
        return sum(x * XI_ABOVE ** i for i, x in enumerate(self.coefficients))


def number(x):
    return x if isinstance(x, Number) else Number(x)


xi = Number(0, 1)
s = Fraction(955, 1000)
t = s * s
kappa = xi * (1 / t)


def v(e):
    return s if e <= 1 else 1


def v0(e):
    return xi if e == 0 else v(e)


# The 13 possibilities for an argument: name, chain, r, lambda, tau.
ARGUMENTS = ([("empty", "", 0, 0, 0)]
             + [(f"X{r}", "X", r, 0, 0) for r in range(3)]
             + [("A-l", "A", 0, 1, 0), ("A-t", "A", 0, 0, 1)]
             + [(f"XA{r}-l", "XA", r, 1, 0) for r in range(3)]
             + [(f"XA{r}-t", "XA", r, 0, 1) for r in range(3)]
             + [("AX", "AX", 0, 1, 1)])


def numbers(argument, e):
    """alpha, beta, gamma, delta, lambda and tau."""
    _, chain, r, lam, tau = argument
    return {"": (1, s ** e, 1, t),
            "X": (2 * xi * s ** r, v0(r + e), v0(r), 1),
            "A": (xi, xi * s ** e, xi, s),
            "XA": (2 * xi * xi * s ** r, xi * v0(r + e), xi * v0(r), v(r + 1)),
            "AX": (2 * xi * xi, xi * v0(e), xi * xi, 1)}[chain] + (lam, tau)


def left_sides(first, second):
    """Upper bounds for the four left-hand sides that belong to a pair of arguments."""
    for e in range(3):
        alpha1, beta1, gamma1, delta1, lam1, tau1 = numbers(first, e)
        alpha2, beta2, gamma2, delta2, lam2, tau2 = numbers(second, e)
        Sigma1 = xi * (s ** e * alpha1 * alpha2 + lam2 * beta1 * gamma2 + lam1 * beta2 * gamma1)
        Sigma0 = xi * (max(tau1, tau2) + lam1 * lam2) * gamma1 * gamma2
        if e >= 1:
            sums = [Sigma1 + kappa * Sigma0]
        else:
            sums = [Sigma1 + xi * Sigma0, xi * xi * (2 / t) * Sigma1 + kappa * Sigma0]
        for total in sums:
            yield total.above() / (delta1 * delta2)


def main():
    for i, first in enumerate(ARGUMENTS):
        row = [max(left_sides(first, second)) for second in ARGUMENTS]
        if max(row) > 1:
            raise SystemExit("FAILED: " + first[0])
        print(f"{first[0]:6}" + "     " * i + "".join(f"{ceil(1000 * x):5}" for x in row[i:]))
    print("All inequalities hold.")


if __name__ == "__main__":
    main()
