"""Evaluates the detection levels of the tests, and the limit for all tests.

An iteration takes 2^g steps, and a test may spend 2^budget. A test has level c if it warns with probability at least
0.97 about every monotone decoder of work factor at most 2^c, and with probability at most 2^-20 about every decoder
within the baseline. Needs mpmath.
"""
from collections import namedtuple
from mpmath import binomial, ceil, exp, floor, inf, log, mp, mpf

mp.dps = 60
TWO, LENGTH, ERRORS, A = mpf(2), 2**16, 384, mpf("0.001")

# N trees, of which N0 must be marked. At each depth: v errors, n children, threshold kappa.
Splitting = namedtuple("Splitting", "g N N0 theta v n kappa budget", defaults=[60])
SPLITTING = {
    30: Splitting(30, 352_000_000, 5, "8.1e-8", [36, 43, 53, 66, 76, 87, 101, 122],
                  [1, 34, 136, 490, 118, 340, 931, 8057], [inf, inf, inf, 198765, 45025, 15591, 1676, 0]),
    40.5: Splitting(40.5, 474_000, 2, "3.3e-4", [45, 49, 54, 62, 73, 82, 87, 101],
                    [1, 6, 7, 12, 18, 15, 7, 57], [inf, inf, inf, inf, 817, 118, 27, 0]),
    44: Splitting(44, 44_000, 1, "1.8e-3", [49, 55, 65, 83, 91, 101, 111, 118],
                  [1, 6, 17, 25, 12, 17, 30, 4], [inf, inf, inf, 342, 96, 22, 7, 0]),
}
ON_THE_EXCHANGE = Splitting(40.5, 504_000, 1, "2.1e-4", [51, 58, 69, 88, 97, 103, 113, 120],
                            [1, 10, 35, 57, 15, 12, 18, 36], [inf, inf, inf, 2781, 521, 79, 5, 0])
LARGER_BUDGET = Splitting(49, 1_369_787, 1, "8.774e-5", [54, 60, 72, 93, 101, 111, 132, 137],
                          [1, 7, 43, 122, 16, 18, 256, 19], [inf, inf, inf, 5479, 1408, 78, 368, 0], 70)


def tail(N, p, N0):
    """Pr[Bin(N, p) >= N0]."""
    return 1 - sum(binomial(N, i) * p**i * (1 - p)**(N - i) for i in range(N0))


FAILED = []


def verdict(ok, name):
    if not ok:
        FAILED.append(name)
    return f"{'ok  ' if ok else 'FAIL'} {name:<64}"


def report(name, detection, false_warning):
    ok = detection >= 0.97 and false_warning <= TWO**-20
    print(f"{verdict(ok, name)} warns >= {float(detection):.4f}"
          f"   falsely <= 2^{float(log(false_warning, 2)):.2f}")


def challenge(g, c, v, N0, a=A, budget=60, remark=""):
    N = int(floor(TWO**(budget - g)))
    report(f"challenge test, g = {g}, a = {float(a):g}{remark}: level {c}",
           tail(N, TWO**(-a - (c - g - a) * v / ERRORS), N0), tail(N, TWO**(g - v), N0))


def splitting(test, c, a=A, slack=0, remark="", quiet=False):
    """With a slack, false warnings are bounded for decoders up to 2^slack times better than the baseline."""
    g, N, N0, theta, v, n, kappa, budget = test
    assert 2 * v[-1]**2 <= ERRORS**2
    h, gamma = (c - g - a) / ERRORS, 1
    for before, after, children in reversed(list(zip([0] + v, v, n))):
        gamma = 1 - (1 - TWO**(-h * (after - before)) * gamma)**children
    theta, B = mpf(theta), floor(TWO**(budget - g)) - N
    nodes, Z, W, marked, moment = 1, 1, 0, 0, 0
    for depth in range(len(v)):
        nodes *= n[depth]
        m = nodes * TWO**(g + slack - v[depth])
        marked += m / (kappa[depth] + 1)
        if depth + 1 < len(v):
            Z = min(Z * n[depth], kappa[depth])
            moment += m / Z * (exp(theta * (W + Z * n[depth + 1])) - exp(theta * W))
            W += Z * n[depth + 1]
    if quiet:
        return TWO**-a * gamma, exp(N * moment - theta * B), marked
    report(f"splitting test, g = {g}, a = {float(a):g}{remark}: level {c}",
           tail(N, TWO**-a * gamma, N0), tail(N, marked, N0) + exp(N * moment - theta * B))


def faster(test, c):
    """Bounds that hold for all smaller g, with N scaled up to fill the budget. They are for N0 = 2."""
    N, p, second, marked = test.N, *splitting(test, c, quiet=True)
    mean = N * p - 2 * p  # At most (N' - 1) p' for the scaled N' and p'.
    report(f"splitting test, g < {test.g}, a = {float(A):g}: level {c}",
           1 - (1 + mean) * exp(-mean), (N * marked)**2 / 2 + second)


def limit(g, c):
    beta = ceil(LENGTH * TWO**(-(c - g - A) / ERRORS)) / LENGTH
    bound = TWO**-20 + TWO**(60 - g) * beta**(int(g) + 1)
    print(f"{verdict(bound < 0.97, f'no test has level {c} at g = {g}')} warns <= {float(bound):.4f}")


if __name__ == "__main__":
    challenge(30, 197, 58, 18)
    challenge(40.5, 139, 62, 6)
    challenge(44, 121, 64, 4)
    splitting(SPLITTING[30], 285)
    splitting(SPLITTING[40.5], 178)
    splitting(SPLITTING[44], 148)
    print()
    challenge(40.5, 134, 62, 6, a=mpf(1))
    splitting(SPLITTING[40.5], 171, a=mpf(1))
    faster(SPLITTING[40.5], 178)
    challenge(40.5, 178, 72, 6, budget=70, remark=", budget 2^70")
    splitting(LARGER_BUDGET, 178, remark=", budget 2^70")
    splitting(ON_THE_EXCHANGE, 167, slack=5, remark=", on the exchange")
    print()
    limit(40.5, 224)
    limit(44, 181)
    for g in range(46, 61):  # Between integers the bound decreases with g.
        limit(g, 162)
    raise SystemExit(bool(FAILED))
