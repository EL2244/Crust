"""The cost of the attacks in Section 5 of the paper. Every cost is a binary logarithm.

The program evaluates formulas and runs no attack.
"""
from bisect import bisect_left
from math import comb, lgamma, log, log2

p = 37
N, k, ell = 15922, 6361, 3293  # the assumption
n, G = 12628, 3200  # the scheme
m = N - ell


def lg_binomial(a, b):
    return (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


def least(values, condition):
    return values[bisect_left(values, True, key=condition)]


# The overlap attack

def luck(N, k, ell, t=0):
    """-lg of the chance that two random sets of zeros, which leave t dimensions of pairs between
    unrelated codes, cover fewer than k positions. Quantum search halves this."""
    m, zeros = N - ell, 2 * k - ell - t
    a, b = zeros // 2, zeros - zeros // 2
    terms = [lg_binomial(a, s) + lg_binomial(m - a, b - s) for s in range(zeros - k + 1, a + 1)]
    top = max(terms)
    return lg_binomial(m, b) - top - log2(sum(2 ** (x - top) for x in terms))


# The ring modulo squares

def dimensions(squares, variables):
    """The coefficients of (1 - x^2)^squares / (1 - x)^variables, for as long as they are positive."""
    out, a, b = [], 0, 1
    while b > 0:
        d = len(out)
        out.append(b)
        a, b = b, (variables * b - (2 * squares - variables - d + 1) * a) // (d + 1)
    return out


def entries(t):
    """The positions of the two codes that are not set to zero."""
    return 2 * m - (2 * k - ell - t)


def least_t(degree):
    """The least t for which the ring is non-zero in this degree."""
    return least(range(3000), lambda t: len(dimensions(entries(t), t)) > degree)


def trials(t, true):
    """Quantum trials until this many of the t dimensions are true, so that the zeros cover only k - true positions."""
    return luck(N, k - true + 1, ell, t - 2 * (true - 1)) / 2


def true_needed(N, k, ell, t, degree):
    """The least number s of true dimensions that gives unexpected relations by this degree.

    The linear functions that vanish on the true pairs have t - s variables. A position with a zero on
    one side puts the square of such a function among the relations. A position with no zero puts the
    cube of the difference of its two entries there. They are too many once the series
    (1 - x^2)^squares (1 - x^3)^cubes / (1 - x)^(t - s) has a negative coefficient."""
    def too_many(s):
        squares, cubes = ell + t - 2 * s, N - ell - k + s
        return any(sum((-1) ** (a + b) * comb(squares, a) * comb(cubes, b) * comb(t - s - 1 + d - 2 * a - 3 * b, t - s - 1)
                       for a in range(d // 2 + 1) for b in range((d - 2 * a) // 3 + 1)) < 0 for d in range(degree + 1))

    return least(range(t), too_many)


def imagined_ring_test(t):
    """If one true pair changed the last degree of the ring, with the fixed coordinates included: the cost
    by the discounted estimate and with Wiedemann's algorithm, both as in the note on eKEX.

    Some zeros are spare: without them the last degree would be the same. An extra dimension persists
    when they are imposed, so it is enough that the zeros cover fewer than k + spare positions."""
    ring = lambda t: dimensions(entries(t) + ell - 2, t)
    h = ring(t)
    spare = least(range(100), lambda j: len(ring(t + j + 1)) > len(h))
    degree, search = len(h) - 1, trials(t, 1 - spare)
    wiedemann = log2(3 * comb(t + 1, 2)) + 2 * lg_binomial(t, degree)
    return search + 2 * log2(h[-2]), search + wiedemann, t, spare, degree, search


def imagined_shared_solve(t, exponent=2):
    """The discounted cost of the same test if one computation served all trials, for this exponent of linear algebra."""
    discounted, *_, search = imagined_ring_test(t)
    return max(search, (discounted - search) * exponent / 2)


# Codewords of low weight

def light_codewords():
    """Find any codeword that has weight w on the positions, then decode its image, whose fixed
    coordinates are known. Quantum Lee-Brickell iterations, in the code or in its dual."""
    one = lambda checks, w: lg_binomial(m, w) - lg_binomial(m - checks, 2) - lg_binomial(checks, w - 2)
    count = lambda checks, w: lg_binomial(m, w) + (w - 1) * log2(p - 1) - checks * log2(p)
    return min((max(one(checks, w) - count(checks, w), one(checks + ell, w)) / 2, w)
               for checks in (m - k, k - ell) for w in range(2, checks) if count(checks, w) >= 0)


def main():
    print('The overlap attack: classical %.1f, quantum %.1f trials' % (luck(N, k, ell), luck(N, k, ell) / 2))
    print('If a quantum collision search could replace them: %.1f' % (luck(N, k, ell) / 3))
    print('\nWith more fixed coordinates\nfixed  fraction  quantum trials')
    edges = [least(range(ell, 6000), lambda x: luck(N, k, x) / 2 <= goal) for goal in (350, 128, .5)]
    for x in sorted([ell, *range(3500, 5000, 250), *edges]):
        print('%5d  %7.1f%%  %14.1f' % (x, 100 * x / N, luck(N, k, x) / 2))

    print('\nWith t dimensions of pairs\n    t  quantum trials')
    edges = [least(range(2500), lambda t: luck(N, k, ell, t) / 2 <= goal) for goal in (350, 128, .5)]
    for t in sorted([0, 400, 800, 1300, 2000, *edges]):
        print('%5d  %14.1f' % (t, luck(N, k, ell, t) / 2))

    print('\nThe ring modulo squares as a test')
    print('degree     t  true  quantum trials  square of the number of unknowns')
    for degree in 2, 3, 4, 6, 10, 18:
        t = least_t(degree)
        s = true_needed(N, k, ell, t, degree)
        print('%6d  %4d  %4d  %14.1f  %9.1f' % (degree, t, s, trials(t, s), 2 * lg_binomial(t, degree)))
    print('If it noticed a single true pair: %.1f discounted, %.1f with known methods (t = %d, %d spare zeros, degree %d, trials %.1f)'
          % min(map(imagined_ring_test, range(1000, 2000))))
    print('If one computation also served all trials: %.1f discounted' % min(map(imagined_shared_solve, range(1000, 2000))))
    print('If linear algebra also took linear time: %.1f discounted' % min(imagined_shared_solve(t, 1) for t in range(1000, 2000)))

    print('\nCodewords of low weight: %.1f quantum iterations, at weight %d' % light_codewords())
    print('Discounted algebraic attack on the codewords that vanish on the fixed coordinates: %.1f'
          % (2 * log2(dimensions(m - 1, k - ell)[-2])))
    print('The overlap attack on a public key, with the pad as a fixed coordinate: %.1f quantum trials'
          % (luck(n + G + 1, n // 2, G + 1) / 2))
    near = sum(comb(n // 2, wrong) ** 2 for wrong in range(G // 2))
    print('Guessing the half J of a ciphertext with fewer than G / 2 wrong positions: %.1f quantum trials'
          % ((lg_binomial(n, n // 2) - log2(near)) / 2))


if __name__ == '__main__':
    main()
