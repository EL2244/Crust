"""The numerical steps in the proofs for eKEM, in rational arithmetic, with logarithms and exponentials in intervals.

    python3 check.py        (needs mpmath)

The numbers of steps for basic operations, such as 120 for an update of a matrix entry, are taken as given.
"""
from fractions import Fraction as Fr
from math import comb, isqrt, log2
from mpmath import iv

iv.dps = 30
two, p = Fr(2), Fr(37)


def lg(x):
    """For printing only."""
    return log2(Fr(x).numerator) - log2(Fr(x).denominator)


def root(x):
    """An upper bound for the square root."""
    return Fr(isqrt(int(Fr(x) * 4**1000)) + 1, 2**1000)


def up(a, b):
    return -(-a // b)


def interval(x):
    return iv.mpf(Fr(x).numerator) / Fr(x).denominator


# The scheme
w, kappa = 1600, 99
G = 2 * w
n = 4 * G - 172
h = n // 2
R = h + G
triples = up(comb(R + 1, 2) - comb(w, 2), 3)  # what Expand needs
samples = up(13 * triples, 10) + 4096  # and what it reads

# The assumption, the game and the constants of the bound
D = 44
ell = G + 2 * D + 5
N = n + 1 + ell
k = (N - G) // 2
r = k - ell + 8
KEYS = CHALLENGES = 2**32
N0, T0, delta0_sq = 68 * r * (n + 1), 250 * R**3, root(2**45) * r * (n + 1) * p**-D


def sizes():
    size = lambda bits, symbols: up(bits, 8) + 2 * up(symbols, 3)
    pk = 66 + size(h + w, comb(h, 2) + h * G + R)
    ct = size(2 * G, G * (G + 2)) + size(G, comb(G + 1, 2) + G) + 272
    assert (n, G, N, k, ell, pk, ct) == (12628, 3200, 15922, 6361, 3293, 26764026, 10248940)
    print(f'Section 7: public key {pk} bytes, ciphertext {ct}, together {pk + ct}')
    sk = pk + 64 + size(G, comb(G, 2))  # the public key, z_rej, and the isometry as ../implementation encodes it
    assert sk == 30176758
    print(f'Section 8: secret key {sk} bytes')


def correctness():
    """Section 10, with the seeds of Section 14."""
    tail = Fr(2 * h * comb(h, 7 * h // 10)**2, comb(n, h))
    abort = tail + p**-h + p**(1 - w) + 4 * (p**(3 - G) + p**(1 - 3 * h // 10) + 2 * p**(1 - G))
    independent = 16 * (p + 3) * p**(kappa - 172) * (1 + two**-900)
    fail = abort + 4 * p**(kappa + 1 - 3 * h // 10) + independent + p**(kappa + 21 - h // 10)
    assert tail < two**-1020 and abort < two**-1000 and 11 * 16 * (p + 3) < p**3
    assert independent**25 < two**-9274 and fail**10 < two**-3709  # 2^-370.96 and 2^-370.9
    accept = p**3 / 2**16
    excess = samples * accept - triples
    assert excess**2 / (2 * samples * accept * (1 - accept) + 2 * excess / 3) > 410  # Bernstein; exp(-410) < 2^-590
    assert 2 * n * n < Fr(9, 10) * 2**29  # sorting: (1 + n 2^-368)^(2n) < 1 + 2^-339
    no_message = comb(272, 32) * (1 - accept)**240
    assert no_message < two**-374
    assert Fr(101, 100) * fail + no_message + two**-590 + two**-470 < two**-370
    print(f'Section 10: lg of the bound on Pr[Fail] = {lg(fail):.3f}')


def bound(name, P, m, query, quantum):
    """Section 11: the advantage over T / 2^128, for T between the steps of one query and 2^128. Q and q are per step."""
    Q = Fr(1, query)
    q = Q if quantum else 0
    theta = max(delta0_sq / (m * query), Q**2 * two**(128 - 461), N0 * (1 + Q * T0 + Fr(KEYS * T0 + 2**59, m * query)) / 2**P)
    assert m * theta * 2**128 <= two**-20  # delta <= 2^-10
    ratio = (KEYS * m * theta + 2 * root(q * KEYS * theta) + Q * two**-166 + two**-190 / query) * 2**128
    assert ratio < 1
    print(f'  {name}: P = {P}, lg m = {lg(m):.0f}, advantage at most {up(1000 * ratio, 1) / 1000} T / 2^128')


def search():
    """Section 12."""
    guesses = r * (n + 1)
    c = [Fr(x, 1000) for x in (1000, 856, 714, 519, 374, 226, 1)]
    delta_sq = interval(two**-20)  # its largest value; d, M and M' are in units of delta^2 or 1 / delta^2
    assert (22 * 2**18)**2 * Fr(102, 100) < 2**45  # Step 1: the fraction of exceptional codes
    for l in range(1, 7):  # Step 2: the six cases
        low, high = interval(c[l] + Fr(1, 500)), interval(c[l - 1] - Fr(1, 500))
        A = interval({3: 1, 6: Fr(5, 2)}.get(l, Fr(1, 8)))
        theta, d = 2 * iv.log(high / low), high**2 - low**2
        passes = 1 - iv.exp(-A) - iv.exp(-8)
        M = 40 / (high - low)**2 + delta_sq
        mean = (A + theta) / (high**2 * theta - d) if l % 3 == 0 else (A + delta_sq) / (d - low**2 * theta)
        assert ((mean + M / (n + 1)) / passes).b < 31.99 and M.b < 2200
        assert (interval(Fr(21, 10)) * guesses / passes * iv.exp(-24)).b < 0.06  # Step 3: a wrong guess passes
    assert Fr(400, r) < Fr(191, 1000) and 10**4 * 2200 / (Fr(21, 10) * 32 * guesses) < Fr(3, 100)  # Step 3: giving up
    assert 2 * r * p**-7 < two**-20 / 10  # Step 4
    assert 100 * 120 * N**3 < 2**57  # the steps of one experiment
    print('Section 12: the six cases of the sequential test, and the ways to fail')


def games():
    """Section 13."""
    guess = CHALLENGES / p**kappa
    assert two**-193 + two**-449 + two**95 / p**kappa + two**65 * two**-339 < two**-192  # Step 1: the event E fails
    assert 2 * root(16 * guess) < two**-238 and 4 * guess < two**-481  # Steps 1 and 5
    elimination = lambda rows, columns, pivots: sum((rows - i) * (columns - i) for i in range(pivots))
    updates = 3 * elimination(R + 1, R + G + 1, h) + 2 * elimination(2 * G + 1, 3 * G + 1, G) + 3 * G * G * (2 * G + 1) + 20 * R * R
    assert updates < Fr(195, 100) * R**3 and 234 * R**3 + 2**42 < T0 and 2**45 < T0  # Step 6
    assert 2 * samples + 128 < 2**27  # Expand fits in one hash query
    print(f'Section 13: an encryption takes {updates / R**3:.3f} R^3 updates')


sizes()
correctness()
print(f'Section 11: N = {N}, k = {k}, ell = {ell}, r = {r}; lg N0 = {lg(N0):.2f}, lg T0 = {lg(T0):.2f}, lg delta0^2 = {lg(delta0_sq):.2f}')
bound('quantum', 350, 2**105, 2**10, True)
bound('classical', 262, 1, 2**10, False)
bound('quantum, a query counts as one step', 370, 2**115, 1, True)
search()
games()
print('All checks passed.')
