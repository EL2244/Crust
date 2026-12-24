"""The cost of the attacks in Section 6 and Appendix A of the paper, at the code sizes of eKEX.

    python3 estimates.py ../checks/sets/eKEX-321.txt

Every cost is a binary logarithm, rounded down. The program evaluates formulas and runs no attack.
"""
import sys
from bisect import bisect_left
from functools import cache
from math import ceil, comb, e, floor, lgamma, log, log2, pi, sqrt

p = 37


def lg_factorial(n):
    return lgamma(n + 1) / log(2)


def lg_binomial(n, k):
    return lg_factorial(n) - lg_factorial(k) - lg_factorial(n - k)


def down(x):
    return floor(10 * x) / 10 if isinstance(x, float) else x


def show(form, *values):
    print(form % tuple(map(down, values)))


# The attacks of Section 6.1

def codeword_search(N, k):
    """Quantum Lee-Brickell iterations in the two dual codes until a pair of codewords matches."""
    best = float('inf')
    for r in (k - 1, k):  # permutations fix the all-ones vector, so one parity check may be dropped
        count = lambda w: lg_binomial(N, w) + (w - 1) * log2(p - 1) - r * log2(p)
        first = next(w for w in range(1, r) if count(w + 1) >= 0)
        for w in range(first, r):
            words = max(0, count(w))
            one = max(0, lg_binomial(N, w) - lg_binomial(N - r, 2) - lg_binomial(r, w - 2) - words)
            best = min(best, words / 3 + one / 2)
    return best


def slower_attacks(N, k):
    """Shortening and the Schur square; canonical forms; support splitting. All with quantum search."""
    return min(lg_binomial(N, ceil(k - 1 - sqrt(2 * N))) / 3, lg_binomial(N, k - 1) / 3, (k - 1) * log2(p) / 2)


# The algebraic attack

def series(quadrics, variables):
    """The coefficients of (1 - t^2)^quadrics / (1 - t)^variables."""
    a, b, d = 0, 1, 0
    while True:
        yield b
        a, b, d = b, (variables * b - (2 * quadrics - variables - d + 1) * a) // (d + 1), d + 1


@cache
def dimensions(N, k):
    """Predicted dimensions of the ring of a self-orthogonal [N, k] code, up to its last non-zero degree."""
    out = []
    for h in series(N - 1, k):
        if h <= 0:
            return out
        out.append(h)


def choose_ideal(N, k, n, D, squares):
    """The ideal J has n variables, and setting them to zero leaves the ring of an [N, k] code. If squares is true,
    J has to contain the sum of their squares. Add monomials to J, by degree and in lexicographic order, for as long as
    the predicted dimension in degree D stays positive. Returns the number of variables that J contains
    and the number of unknowns of the linear system, or None if the dimension does not come to 1."""
    first = lambda quadrics, variables: [h for h, _ in zip(series(quadrics, variables), range(D + 1))]

    # Adding a monomial u whose last variable is number b removes u times every monomial in the variables b, .., n.
    # If the sum of the squares is in J from the start, the square of variable n counts as removed already.
    def multiples(quadrics):
        return {b: first(quadrics, k) if squares and b == n else first(quadrics + squares, k + n - b + 1)
                for b in range(1, n + 1)}

    removed, removed_unknowns = multiples(N - 1), multiples(k)
    dimension, unknowns, linear = removed[1][D], removed_unknowns[1][D], 0
    u = []  # the largest monomial outside J, as the sorted list of its variables
    for j in range(1, D + 1):
        while squares and u and u[-1] == n:
            u = successor(u, n, squares)
        if u is None:
            return None  # no monomial is left for reading off a codeword
        u.append(u[-1] if u else 1)
        while u and dimension - removed[u[-1]][D - j] >= 1:
            dimension -= removed[u[-1]][D - j]
            unknowns -= removed_unknowns[u[-1]][D - j]
            linear += j == 1
            u = successor(u, n, squares)
    return (linear, unknowns) if dimension == 1 else None


def successor(u, n, squares):
    """The next monomial of the same degree in lexicographic order. If squares is true, skips multiples of the last square."""
    while (i := bisect_left(u, n) - 1) >= 0:
        u = u[:i] + [u[i] + 1] * (len(u) - i)
        if not squares or u[-2:] != [n, n]:
            return u
    return None


def total(k, D, m, unknowns, guesses):
    """Field operations of the whole attack with quantum and with classical collision search, then
    D, m and the number of unknowns."""
    solve = log2(3 * comb(k, 2)) + 2 * log2(unknowns)
    return solve + guesses / 3, solve + guesses / 2, D, m, log2(unknowns)


def choices(N, m, unordered):
    return lg_binomial(N, m) + lg_factorial(m) - lg_factorial(unordered)


def basic_form(N, k):
    """J is an ideal in y_1, .., y_m. The attack runs on the codewords orthogonal to the all-ones vector."""
    D = len(dimensions(N, k - 1)) - 1
    m = 3
    while len(dimensions(N - m, k - 1 - m)) > D or not (found := choose_ideal(N - m, k - 1 - m, m, D, True)):
        m += 1
    linear, unknowns = found
    return total(k, D, m, unknowns, choices(N, m, linear))


def algebraic_attack(N, k):
    """The form with less guessing, in which J is an ideal in z, s, y_0, .., y_g, at the m and g of least quantum cost.
    The basic form is kept if it is cheaper, which can happen when p divides N - m at the best m."""
    best = basic_form(N, k)
    tries = []
    for m in range(1, 40):
        if (N - m) % p:
            D = len(dimensions(N - m, k - 1 - m))
            tries += [(total(k, D, m, comb(k - 1 - m, D), choices(N, m, m - g)), D, m, g) for g in range(m)]
    for lower_bound, D, m, g in sorted(tries):
        if lower_bound < best and (found := choose_ideal(N - m, k - 1 - m, g + 3, D, False)):
            best = min(best, total(k, D, m, found[1], choices(N, m, m - g)))
    return best


def discounted(N, k):
    """The square of the ring's dimension in its last degree but one. Up to four coordinates are known
    for free, and j more may be matched as a set by quantum collision search."""
    sizes = {int(1.1 ** i) - 1 for i in range(90)}
    return min(lg_binomial(N, j) / 3 + 2 * log2(dimensions(N - f - j, k - 1 - f - j)[-2])
               for f in range(5) for j in sizes if j < k - 90)


# Two imagined attacks (Appendix A). We know no algorithm for either.

def one_computation(N, k, exponent=2):
    """One linear system serves every set of v coordinates."""
    sets = lambda v: .4 * lg_binomial(N - 1, v)
    solve = lambda v: exponent * log2(dimensions(N - 1 - v, k - 1 - v)[-2])
    cross = bisect_left(range(k - 40), True, key=lambda v: sets(v) >= solve(v))
    return min(max(sets(v), solve(v)) for v in range(max(0, cross - 30), cross + 3))


def many_copies(N, k):
    """A linear test on many copies of the two codes works once a set of more than k / t coordinates is matched."""
    collision = lambda sets, each: max(sets / 3 + each, .4 * sets + .8 * each)  # without quantum memory
    return min(collision(lg_binomial(N, v), 2 * (log2(2 * (N - v)) + lg_binomial(N - v + t - 1, t - 1)))
               for t in range(2, 60) for v in [k // t + 1])


# Lattice reduction

def primal(n, samples, deviation, q=p):
    """Block size, classical and quantum cost of the primal attack as estimated in ePrint 2015/1092,
    Sections 6.1 and 6.3. If no block size succeeds, the full dimension is taken."""
    for b in range(60, n + samples + 2):
        delta = (log(pi * b) / b + log(b / (2 * pi * e))) / (2 * (b - 1))
        m = min(samples, max(b - n - 1, 1, round(sqrt((n + 1) * log(q) / delta)) - n - 1))
        d = m + n + 1
        if log(deviation) + log(b) / 2 <= (2 * b - d - 1) * delta + m * log(q) / d:
            break
    return b, .292 * b, .265 * b


def main(path):
    lines = [line.split() for line in open(path) if line.strip()]
    triples = sorted(tuple(map(int, w[1:])) for w in lines if w[0] == 'source')
    masks = [tuple(map(int, w[1:4])) for w in lines if w[0] == 'step']

    print('   N    k   P | codewords | discounted | one computation | many copies | algebraic classical   D    m unknowns')
    rows = []
    for N, k, P in triples:
        row = N, k, P, codeword_search(N, k), discounted(N, k), one_computation(N, k), many_copies(N, k)
        algebra = algebraic_attack(N, k) if 3 * k < N else ()  # at higher rates the codewords are cheaper
        show('%4d %4d %3d | %9.1f | %10.1f | %15.1f | %11.1f |' + ' %9.1f %9.1f %3d %4d %8.1f' * bool(algebra), *row, *algebra)
        rows.append((*row, algebra[0] if algebra else float('inf')))
    print()
    for i, name in enumerate(['codewords', 'discounted', 'one computation', 'many copies', 'algebraic'], 3):
        bits, share = min(rows, key=lambda r: r[i] - r[2]), max(rows, key=lambda r: r[2] / r[i])
        show('%-15s least cost %5.1f; P is below it by at least %5.1f bits, at %s, and %4.1f%%, at %s',
             name, min(r[i] for r in rows), bits[i] - bits[2], bits[:2], 100 - 100 * share[2] / share[i], share[:2])
    show('the Schur square, canonical forms and support splitting cost at least %.1f more than the codewords',
         min(slower_attacks(*r[:2]) - r[3] for r in rows))
    show('the basic form of the algebraic attack at (5196, 1045): %.1f, classical %.1f, D %d, m %d, unknowns %.1f',
         *basic_form(5196, 1045))
    show('one computation with linear algebra at exponent 1.5, at (5196, 1045): %.1f', one_computation(5196, 1045, 1.5))

    print('\nOne mask of the protocol, with its marked coordinates known')
    costs = [(discounted(N - marked, h - marked), N, h, marked) for N, h, marked in masks]
    assert min(costs) == costs[0]
    for name, (cost, N, h, marked) in ('first', costs[0]), ('last', costs[-1]):
        show('%-5s (length %d, hull dimension %d, %d marked): discounted %.1f', name, N, h, marked, cost)
        show('      one computation at exponent 1.5: %.1f', one_computation(N - marked, h - marked, 1.5))

    print('\nPrimal lattice attack: block size, classical, quantum')
    noise = lambda n: sqrt((1186 + 4 * 12) / n)
    for name, *instance in [('control: NewHope, published as 282 and 256', 1024, 2048, sqrt(8), 12289),
                            ('opening of the first commitment', 4145, 1036, .5),
                            ('opening of a last commitment', 911, 2602, .5),
                            ('noise vector of a sample', 2602, 911, noise(3513)),
                            ('sign vector in the dual at (5196, 1045)', 4151, 1045, .5),
                            ('noise vector in the dual at (3529, 915)', 2614, 915, noise(3529))]:
        show('%-44s %4d %6.1f %6.1f', name, *primal(*instance))


if __name__ == '__main__':
    main(sys.argv[1])
