#!/usr/bin/env python3
"""The upper bounds of 2026 on the rate of binary codes, at three distances.

Each bound is a minimum over a few parameters. The search for it is local and in
floating point, so a true minimum may be lower than the value printed.
"""
import numpy as np
from scipy.optimize import minimize
from scipy.special import entr, expit

rng = np.random.default_rng(1)
np.seterr(all="ignore")


def least(problem, dimension, starts):
    """The least rate found with slack >= 0, where problem(x) = (rate, slack) for any real vector x."""
    runs = [minimize(lambda x: problem(x)[0], rng.normal(size=dimension), method="SLSQP",
                     constraints={"type": "ineq", "fun": lambda x: problem(x)[1]},
                     options={"maxiter": 400, "ftol": 1e-13}) for _ in range(starts)]
    return np.nanmin([rate for rate, slack in (problem(r.x) for r in runs) if slack > -1e-10])


def fractions(x):
    """Maps real numbers into (0, 1), and away from its ends."""
    return 1e-7 + (1 - 2e-7) * expit(x)


def h(x):
    return (entr(x) + entr(1 - x)) / np.log(2)


def g(x):
    return h((1 - np.sqrt(1 - x)) / 2)


def alrabiah_guruswami(delta):
    """arXiv:2608.09347, Corollary 24."""
    def problem(x):
        u, v = np.cumprod(fractions(x[:2]))
        t = fractions(x[2])
        cap = ((u**2 - v**2)**2 + 2 * delta * u**2 * (1 + u)) / (u**2 * (1 - v**2) + v**2 * (u + v**2))
        allowed = 2 * delta * (1 - v**2) - v**2 * (1 - (v / u)**2)
        return 1 + g(u**2) - g(t) - g(v**2), min(cap - t, allowed)

    return least(problem, 3, 30)


def openai(delta):
    """Ten advances in mathematics and theoretical computer science, Chapter 2."""
    def cube(v):
        x, y = np.cumprod(fractions(v)) / 2
        return h(x) - h(y), 2 * (x - y) * (1 - x - y) / np.sqrt(x * (1 - x)) - (1 - 2 * delta)

    def constant_weight(v):
        s = fractions(v)
        w = (delta + s[0] * (1 - delta)) / 2
        p = s[1] * w / 2
        q = s[2] * min((1 - w) / 2, w - p)
        l = p + q + s[3] * (min(w, w - p + q, 1 - w + p - q) - p - q)
        z, mu, zeta, xi = 1 - 2 * l, 1 - 2 * w, 1 - 2 * p - 2 * q, 1 - 2 * w + 2 * p - 2 * q
        spectral = ((zeta * xi - mu * z**2)**2 / (1 - z**2)
                    + (z**2 - xi**2) * (zeta**2 - z**2) / np.sqrt(1 - z**2)) / (z**2 * (1 - mu**2))
        return (1 - h(w) + h(l) - w * h(p / w) - (1 - w) * h(q / (1 - w)),
                spectral - 1 + delta / (2 * w * (1 - w)))

    return min(least(cube, 2, 10), least(constant_weight, 4, 30))


def gay_jeronimo_liu(delta, n):
    """arXiv:2608.20287, Definition 8.2, with real n x n matrices K = A^2 and L = B^2."""
    def entropy(M):
        return entr(np.linalg.eigvalsh(M).clip(0)).sum() / np.log(2)

    def problem(x):
        A, B = (P @ P.T for P in x.reshape(2, n, n))
        norm = np.sqrt((A * A + B * B).sum())
        A, B = A / norm, B / norm
        return entropy(A @ A) + entropy(B @ B) - entropy(A @ A + B @ B), 2 * (A * B).sum() - (1 - 2 * delta)

    return least(problem, 2 * n * n, 8)


print("delta  AG26       OAI26      GJL26, 2   GJL26, 3")
for delta in (0.10, 0.25, 0.30):
    bounds = alrabiah_guruswami(delta), openai(delta), gay_jeronimo_liu(delta, 2), gay_jeronimo_liu(delta, 3)
    print(f"{delta:.2f} ", *(f" {b:.7f}" for b in bounds), flush=True)
