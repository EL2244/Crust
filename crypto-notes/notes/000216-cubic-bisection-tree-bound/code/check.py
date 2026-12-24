"""Verifies the probabilities for the local rule (Section 7 of the paper).

Usage: python3 check.py ./sums ./clusters [rounds]

Only integers and fractions are used.  A real number is enclosed in a pair
(lower bound, upper bound).  The sums over the grid are evaluated by the two C programs.
"""
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, floor, isqrt

from patterns import free_stars_and_pairs
from rule import LABELS, MESSAGES, is_plus, psi

DELTA = Fraction(1, 32)
TAU = Fraction(3, 64)
SIGMA = Fraction(1, 8)
THRESHOLD = Fraction(115, 64)
SHIFT = Fraction(319, 10**4)
KAPPA = 1 - Fraction(2, 10**9)
ROUNDS = 240
STABLE_ROUND = 230
CLAIMED_CUT = Fraction(8012, 10**5)
CLAIMED_BIAS = Fraction(1, 10**5)
MAX_X = 192  # as in tables.h
BAND = 21
ONE = 2**100


def series(first_term, ratio):
    """Encloses a series whose k-th term is ratio(k) = (numerator, denominator) times
    the previous one.  The ratios must be non-negative and non-increasing."""
    low_term, high_term = floor(first_term * ONE), ceil(first_term * ONE)
    low = high = k = 0
    while True:
        low += low_term
        high += high_term
        k += 1
        numerator, denominator = ratio(k)
        low_term = low_term * numerator // denominator
        high_term = -(-high_term * numerator // denominator)
        if high_term <= 2 and 2 * numerator <= denominator:
            return Fraction(low, ONE), Fraction(high + 2 * high_term, ONE)


def exp_minus(x):
    numerator, denominator = x.numerator, x.denominator
    low, high = series(1, lambda k: (numerator, denominator * k))
    return 1 / high, 1 / low


def square_root(x):
    low = isqrt(floor(x * ONE**2))
    return Fraction(low, ONE), Fraction(low + 1, ONE)


def arctan_of_inverse(n):
    low = sum(Fraction((-1)**k, (2 * k + 1) * n**(2 * k + 1)) for k in range(20))
    return low, low + Fraction(1, 41 * n**41)


PI = tuple(16 * arctan_of_inverse(5)[i] - 4 * arctan_of_inverse(239)[1 - i] for i in (0, 1))
PHI_AT_ZERO = tuple(square_root(1 / (2 * PI[1 - i]))[i] for i in (0, 1))
BETA = square_root((1 - TAU**2) / 2)


def phi(x):
    """The standard Gaussian density."""
    low, high = exp_minus(x * x / 2)
    return low * PHI_AT_ZERO[0], high * PHI_AT_ZERO[1]


@lru_cache(None)
def cdf(x):
    """Phi(x) = 1/2 + phi(x) (x + x^3/3 + x^5/(3 * 5) + ...)."""
    if x < 0:
        low, high = cdf(-x)
        return 1 - high, 1 - low
    if x > 8:
        return cdf(Fraction(8))[0], 1
    square = x * x
    sums = series(x, lambda k: (square.numerator, square.denominator * (2 * k + 1)))
    return tuple(Fraction(1, 2) + s * f for s, f in zip(sums, phi(x)))


def density_table():
    return [floor(DELTA * phi(x * DELTA)[0] * 2**35) for x in range(-MAX_X, MAX_X + 1)]


def label_table(eta):
    table = []
    for s in range(-3 * MAX_X, 3 * MAX_X + 1):
        below = [cdf((end - s * DELTA) / SIGMA) for end in (-THRESHOLD, -eta * SHIFT, THRESHOLD)]
        below = [(0, 0)] + below + [(1, 1)]
        table += [max(0, floor((below[i + 1][0] - below[i][1]) * 2**63)) for i in range(4)]
    return table


@lru_cache(None)
def noise_table():
    table = []
    factor = KAPPA**2 * DELTA / TAU * 2**63
    for z in range(-2 * MAX_X, 2 * MAX_X + 1):
        first = round(BETA[0] * z) - BAND // 2
        table.append(first)
        for x in range(first, first + BAND):
            distance = max(abs(x - beta * z) for beta in BETA) * DELTA / TAU
            table.append(floor(factor * phi(distance)[0]))
    return table


def run(command, eta, numbers):
    """Runs a C program, and returns its sums for an edge multiplied by KAPPA^2."""
    numbers = [MAX_X, BAND] + label_table(eta) + noise_table() + numbers
    assert all(type(n) is int and abs(n) < 2**63 for n in numbers)
    output = subprocess.run(command, input=' '.join(map(str, numbers)),
                            stdout=subprocess.PIPE, text=True, check=True).stdout.split()
    return [KAPPA**2 * Fraction(int(value), 2**62) for value in output]


def lower_bounds(eta, command, rounds):
    """Lower bounds for Pr[col(u) = 1] and Pr[col(u) = col(v) = 1], to seven places."""
    triples = list(product(LABELS, MESSAGES, MESSAGES))
    # In the last round the type of (l, a, b) consists of the outgoing message and
    # the list of incoming messages for which the color is +1.
    type_of = {triple: (psi(*triple), tuple(c for c in MESSAGES if is_plus(eta, *triple, c)))
               for triple in triples}
    assert all(type_of[l, a, b] == type_of[l, b, a] for l, a, b in triples)
    types = sorted(set(type_of.values()))

    numbers = [rounds, min(rounds, STABLE_ROUND)]
    numbers += [len(MESSAGES)] + [psi(*triple) + 5 for triple in triples]
    numbers += [len(types)] + [types.index(type_of[triple]) for triple in triples]
    output = run(command, eta, numbers + density_table())
    assert len(output) == len(types)**2

    one = both = 0
    for ((from_u, plus_u), (from_v, plus_v)), mass in zip(product(types, types), output):
        if from_v in plus_u:
            one += mass
            if from_u in plus_v:
                both += mass
    return [Fraction(floor(bound * 10**7), 10**7) for bound in (one, both)]


def decimal(x):
    return '%d.%07d' % divmod(int(x * 10**7), 10**7)


def check_stars_and_pairs(command):
    instructions, claims = free_stars_and_pairs()
    upper_density = [ceil(DELTA * phi(x * DELTA)[1] * 2**35) for x in range(-MAX_X, MAX_X + 1)]
    good = True
    for (name, claim), bound in zip(claims, run(command, 1, upper_density + instructions), strict=True):
        print('Pr[free %s] >= %s' % (name, decimal(bound)))
        good &= bound >= claim + Fraction(1, 10**7)
    return good


def main(directory):
    sums, clusters = sys.argv[1:3]
    rounds = int(sys.argv[3]) if len(sys.argv) > 3 else ROUNDS
    assert 1 <= rounds <= ROUNDS
    files = {1: directory + '/plus', -1: directory + '/minus'}

    # An integral is at least KAPPA times its sum over the grid.
    inverse_variance = (2 - TAU**2) / TAU**2 + 1 / SIGMA**2
    theta = exp_minus(2 * PI[0]**2 / (inverse_variance * DELTA**2))[1]
    assert KAPPA * (1 + 2 * theta / (1 - theta)) <= 1

    cut, bias = 1, 0
    for eta in (1, -1):
        one, both = lower_bounds(eta, [sums, files[eta]], rounds)
        print('eta = %+d: Pr[col(u) = 1] >= %s, Pr[col(u) = col(v) = 1] >= %s'
              % (eta, decimal(one), decimal(both)), flush=True)
        cut -= both
        bias = max(bias, Fraction(1, 2) - one)
    print('cut probability <= %s, bias <= %s' % (decimal(cut), decimal(bias)))
    good = cut < CLAIMED_CUT and bias < CLAIMED_BIAS
    good &= check_stars_and_pairs([clusters, files[1], files[-1]])
    print('PASS' if good else 'FAIL')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as name:
        main(name)
