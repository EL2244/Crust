#!/usr/bin/env python3
"""Checks the numerical steps of "Making One LWE Instance Look Like Many".

The probability that a padding fits is an exact fraction. The rest is evaluated to 60 digits.
Names that start with lg are binary logarithms. The gate count lgG is an input.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import comb, factorial, perm, prod
from types import SimpleNamespace

getcontext().prec = 60
Q, ELL_B = 8191, 16

TABLE = dict(
    # the scheme
    n=(3072, 4096, 5120),
    counts=((1916, 2856, 1162, 210), (3069, 4078, 1045), (3836, 5100, 1304)),
    ell_A=(16, 20, 25),
    # the LWE instance
    n0=(2896, 3922, 4916),
    r0=(3112, 4150, 5188),
    # the solver
    spare=(24, 34, 43),
    P=(136, 120, 136),
    nP=(437989, 7381, 9453),
    theta=("0.56736", "0.56543", "0.57297"),
    phi=("0.74", "0.41", "0.41"),
    beta1=("0.075", "0.045", "0.050"),
    beta2=("0.032", "0.059", "0.065"),
    # the statements
    lgLambda=("24.04", "20.30", "20.65"),
    lgG=(47, 48, 49),
    lgWmax=(326, 459, 558),
    lgrho_ell=("0.82", "1.63", "2.89"),
    lgPhi=("34.86", "32.27", "34.26"),
)
SETS = [SimpleNamespace(**{k: D(v[i]) if isinstance(v[i], str) else v[i] for k, v in TABLE.items()})
        for i in range(len(TABLE["n"]))]


def lg(x):
    return D(x).ln() / D(2).ln()


def weight(eta, b):
    """How many of the 4^eta outcomes of the coin tosses give an entry of absolute value b."""
    return (2 if b else 1) * comb(2 * eta, eta + b)


def fit_probability(counts, P):
    """The probability that sum(counts) - P independent entries have at most counts[b] of each absolute value b.

    It sums the multinomial probabilities over all ways to fall short by P entries in total."""
    eta, length = len(counts) - 1, sum(counts) - P
    series, scale = [1] + [0] * P, Fraction(factorial(length), 4 ** (eta * length))
    for b, t in enumerate(counts):
        factor = [perm(t, a) * weight(eta, b) ** (P - a) for a in range(P + 1)]
        series = [sum(series[j - a] * factor[a] for a in range(j + 1)) for j in range(P + 1)]
        scale *= Fraction(weight(eta, b)) ** (t - P) / factorial(t)
    return series[P] * scale


def solver(s):
    eta = len(s.counts) - 1
    assert sum(s.counts) == 2 * s.n and s.nP == comb(s.P + eta, eta)
    assert s.n0 == s.n - s.ell_A - s.spare - s.P and s.r0 == s.n + s.ell_A + s.spare
    guesses, slack = (2 * eta + 1) * s.n0, D("1.001")

    # Step 1: a uniform square matrix is almost always invertible.
    assert 1 - D(1) / (Q - 1) > 1 / slack

    # Step 2: some padding fits.
    theta = fit_probability(s.counts, s.P)
    assert theta >= Fraction(s.theta)
    print(f"  some padding fits with probability {float(theta):.6f}")
    print(f"  without padding, one vector in {round(1 / fit_probability(s.counts, 0))} would fit")

    # Step 3: the matrix is good, even for the smallest gap that W_max allows.
    least_gap_squared = 2 ** (s.lgLambda + s.lgG - s.lgWmax) / slack
    bad = s.nP * (1 + guesses) * 400 ** 2 / (Q ** s.spare * least_gap_squared)
    assert bad <= D("0.01")
    print(f"  the matrix is not good with probability at most {bad:.3g}")

    # Step 5: success probability and cost. The numbers of trials are multiplied by epsilon^2 < 1.
    success = s.theta * (1 - D("0.01") - s.beta1 - s.beta2) - D(1) / (Q - 1)
    assert success > D("0.5007")
    first = s.nP * ((s.nP / s.beta1).ln() / s.phi ** 2 + 1)
    second = guesses * ((2 * eta * s.n0 / s.beta2).ln() / (D("0.99") - s.phi) ** 2 + 1)
    loss = slack * (first + second + 2)
    assert lg(loss) <= s.lgLambda
    print(f"  the solver succeeds with probability at least {success:.5f}")
    print(f"  lg Lambda = {lg(loss):.3f}, with {first / loss:.0%} of the trials in the first stage")


def scheme(s):
    ell = s.ell_A + ELL_B
    lgrho_ell = ell * lg(prod(1 + D(i) / 2 ** 30 for i in range(2 * s.n)))
    assert lgrho_ell <= s.lgrho_ell
    lgPhi = lgrho_ell + 2 * lg(ell) + s.lgLambda
    assert lgPhi <= s.lgPhi
    print(f"  lg rho^ell = {lgrho_ell:.3f}, and for one ciphertext lg Phi = {lgPhi:.3f}")
    key, ciphertext = 13 * s.ell_A * s.n // 8, 13 * ELL_B * (s.n + s.ell_A) // 8
    print(f"  public key {key} bytes, ciphertext {ciphertext} bytes")


if __name__ == "__main__":
    for s in SETS:
        print("n =", s.n)
        solver(s)
        scheme(s)
    print("all checks passed")
