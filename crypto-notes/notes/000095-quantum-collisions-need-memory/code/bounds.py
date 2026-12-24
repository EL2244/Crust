#!/usr/bin/env python3
"""Evaluates the paper's two explicit bounds on the probability of finding a collision.

The function has N = 2^n values. The algorithm has space S = 2^s and makes T = ceil(2^e)
queries. Every hypothesis of the two theorems is asserted.
"""
from decimal import Decimal as D, getcontext
from math import ceil, log2, prod

getcontext().prec = 120
TWO = D(2)
TARGET = D("0.49")


def lg(x):
    return D(x).ln() / TWO.ln()


def power(e):
    return ceil(TWO ** D(e))


def Lambda(d, S):
    return 4 * lg(D(d) / S) / 3 + 15


def closed_form(N, S, T):
    """The closed formula, which holds for every number of positions."""
    assert N >= 3 and 2**10 <= S and S * 2**30 <= T
    return 54 * (Lambda(T, S) ** 2 * S * T**8) ** (D(1) / 3) / N


def recursion(M, N, S, T, Ks, b, qs):
    """The recursion over levels, with K_1, ..., K_h in Ks, b_1 = b and q_2, ..., q_h in qs."""
    t = -(-T // prod(Ks))
    assert N >= 3 and S >= 10 and t >= max(S, 40000) and all(K >= 1 for K in Ks)
    assert 0 < b <= D("1e-4") / D(2 * t).sqrt()
    assert len(qs) == len(Ks) - 1 and all(0 < q < 1 for q in qs)
    kappa = D("0.36") * S + 11
    A = E = None
    for K, q in zip(Ks, [None] + qs):
        if q is not None:
            b = q * (-q).exp() / (TWO.sqrt() * E)
        X = (Lambda(K * t, S) * (K + 1) * t * b) ** 2
        if q is None:
            r = 2500 * (t * b) ** 2
            m = max(D("2.01") * t * D(t).sqrt() * b, X / 2 + 2 * r) + r + X / 12
        else:
            m = q * A / E - (1 - q).ln() + X / 6
        lam = 17 + (max(D(M), b**-2) ** D("2.5") * D(N) ** D("1.25") * b**2).ln()
        A = D("1.14") * K * (kappa + m) / b
        E = D("2.28") * K * lam / b
        t *= K
    assert T <= t
    return (3 + D("2.9") * A) ** 2 / N


def main_theorem(lg_MN, lg_S, lg_T):
    """lg W in the main theorem, with the best number h of levels."""
    ell = ceil(2 + lg_MN + lg_T)
    return min(lg_S + 2 * lg_T + 2 * log2(ceil(2 ** ((lg_T - lg_S) / h))) + (2 * h + 4) * log2(3072 * ell)
               for h in range(1, 100))


# n, lg S, lg T for the closed formula, lg T for the recursion, the K_i, lg(1/b_1), the 100 q_i
ROWS = [
    (256, 10, "90.4", "93.5", [38, 5900, 88 * 10**4], "49.4", [17, 25]),
    (256, 20, "89.2", "91.1", [1200, 17 * 10**4], "63.1", [17]),
    (256, 30, "88.0", "89.2", [160, 24 * 10**3], "58.8", [17]),
    (256, 40, "86.8", "87.3", [22, 3300], "54.6", [17]),
    (256, 50, "85.7", "85.7", [430], "65.9", []),
    (384, 20, "137.1", "144.2", [28, 5500, 10 * 10**5, 18 * 10**7], "60.8", [17, 25, 30]),
    (384, 40, "134.6", "139.1", [240, 45 * 10**3, 82 * 10**5], "73.4", [17, 25]),
    (384, 60, "132.2", "134.2", [1800, 30 * 10**4], "85.2", [17]),
    (384, 80, "129.8", "130.4", [32, 5800], "76.6", [17]),
    (512, 20, "184.9", "199.0", [35, 8100, 18 * 10**5, 38 * 10**7, 77 * 10**9], "69.9", [17, 25, 30, 34]),
    (512, 40, "182.5", "193.1", [550, 12 * 10**4, 27 * 10**6, 55 * 10**8], "85.1", [16, 25, 30]),
    (512, 60, "180.0", "187.5", [30, 6800, 15 * 10**5, 30 * 10**7], "81.9", [17, 25, 30]),
    (512, 80, "177.6", "182.3", [310, 65 * 10**3, 14 * 10**6], "95.0", [17, 25]),
]


def main():
    print("             closed formula       recursion")
    print("  n  lg S     lg T   bound      lg T   bound")
    for n, s, e1, e2, Ks, lg_b, qs in ROWS:
        N, S = 2**n, 2**s
        p1 = closed_form(N, S, power(e1))
        p2 = recursion(N**2, N, S, power(e2), Ks, TWO ** -D(lg_b), [D(q) / 100 for q in qs])
        assert p1 <= TARGET and p2 <= TARGET
        # The term that passes from N^2 positions to any number of positions.
        assert D(27 * (2 * power(e2) + 2) ** 3) / N**2 <= D("0.01")
        print(f"{n:3}  {s:4}    {e1:>5}   {p1:.3f}     {e2:>5}   {p2:.3f}")

    p = closed_form(2**256, 2**53, power(D(256) / 3))
    assert p < D("0.5")
    print(f"\nClosed formula at n = 256, lg S = 53 and T = N^(1/3): {p:.3f}")

    # W is smallest for M = 2 and, once it beats T^3, for S = 1.
    assert all(main_theorem(n + 1, 0, n / 3) > n for n in range(1, 1501))
    print("Main theorem at T = N^(1/3): W > N for all n <= 1500")
    print(f"Switching bound at M = 2^128, T = 1: 2^{log2(5) + main_theorem(384, 0, 0) + 14 - 128:.1f}")
    # An algorithm with space S also has any larger space, so we take the best S up to T.
    best = min(main_theorem(640, s, 44) for s in range(45))
    print(f"Double encryption at M = 2^128, lg T = 44: W/M^2 = 2^{best - 256:.1f}")


if __name__ == "__main__":
    main()
