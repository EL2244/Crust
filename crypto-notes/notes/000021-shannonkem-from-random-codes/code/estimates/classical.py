"""Classical decoding of t errors at length n, with r parity checks and K = n - r.

Every cost is a binary logarithm, for success probability 1/2. Memory is free.
"""
from math import ceil, exp2, expm1, floor, inf, log1p, log2, sqrt

import numpy as np

from common import HALF, bias, least, lgC, lgsum, minimize


def baseline(n, r, t):
    """Iterations of Prange's algorithm."""
    return HALF + lgC(n, t) - lgC(r, t)


def elimination(n, r):
    """Bit operations (not their lg) of a Gaussian elimination, by four Russians."""
    return min(r / q * (r + 2**q) * (n - r / 2) for q in range(1, 21))


def product(a, b, c):
    """The same for the product of an a x b and a b x c matrix."""
    return min(ceil(b / q) * min(a * (c + 2**q), c * (a + 2**q)) for q in range(1, 22))


def prange(n, r, t):
    """Prange's algorithm with a full elimination in each iteration."""
    return baseline(n, r, t) + log2(elimination(n, r))


def lee_brickell_saving(n, r, t):
    """Bits saved in iterations if one error may lie among the other K columns."""
    return log2(1 + t * (n - r) / (r - t + 1))


def entries_per_iteration(n, r, t):
    """List entries (not their lg) that the search for four errors makes for each
    iteration of Prange's that it replaces."""
    return 4 / ((n - r) * t**2 / r**2) ** 2


# Information-set decoding

def swap_chain(n, r, t, swaps, states=23):
    """Cost of swapping columns, and its effect on the number of errors in the
    information set (Bernstein, Lange and Peters, ePrint 2008/318)."""
    inside, outside = n - r + 60, r - 60  # about 60 rows are left for matching
    cost = min((n - 1) * ((r - 1) * (1 - 2**-q) + 2**q - q) * ceil(swaps / q)
               for q in range(1, min(swaps, 20) + 1))
    chain = np.zeros((states, states))
    for u in range(states):
        for lost in range(min(u, 5) + 1):
            for gained in range(states - u + lost):
                chain[u, u - lost + gained] += exp2(
                    lgC(u, lost) + lgC(inside - u, swaps - lost) - lgC(inside, swaps)
                    + lgC(t - u, gained) + lgC(outside - t + u, swaps - gained) - lgC(outside, swaps))
    return cost, chain


def bjmm(n, r, t):
    """BJMM of depth 2 with column swaps: the algorithm isd2 of ePrint 2023/940.
    List sizes and success probabilities follow ePrint 2024/393, Section 4.2."""
    K, best = n - r, inf
    chains = [swap_chain(n, r, t, s << i) for i in range(9) for s in (12, 18)]
    states = len(chains[0][1])
    for h in range(1, 5):  # columns in an entry of a base list
        first = int(2 * lgC(K / 2, h)) + 3
        for rows in range(first, first + 20):  # rows matched in all
            half = (K + rows) / 2
            base = lgC(half, h)
            ways = {i: lgC(i, i // 2) + lgC(half - i, h - i // 2) for i in range(0, 2 * h + 1, 2)}
            for rows0 in range(1, min(rows, ceil(base + 4))):  # rows matched first
                middle = 2 * base - rows0
                reject = 2 * (t - 4 * h + 1) * 4 * h  # a wrong candidate, with early abort
                work = (4 * exp2(base) + 2 * exp2(middle)) * rows + exp2(2 * middle - rows + rows0) * reject
                found, present = np.zeros(states), np.zeros(states)
                for i in ways:
                    for j in ways:
                        if i + j:
                            share = exp2(lgC(half, i) + lgC(half, j) - lgC(K + rows, i + j))
                            found[i + j] -= share * expm1(exp2(ways[i] + ways[j]) * log1p(-exp2(-rows0)))
                for u in range(4 * h + 1):  # relative to Prange's success probability
                    present[u] = exp2(lgC(K + rows, u) + lgC(r - rows, t - u) - lgC(r, t))
                for cost, chain in chains:
                    if (work + cost) / (present @ found) >= best:
                        break
                    # Nearby iterations succeed together, so count only the last success of a run.
                    again = np.linalg.solve(np.eye(states) - chain * (1 - found), chain @ found)
                    best = min(best, (work + cost) / (present @ (found * (1 - again))))
    return baseline(n, r, t) + log2(best)


ERRORS = np.arange(150)  # numbers of errors among the columns that a stage leaves


def lgC_row(n):
    """lgC(n, a) for all a in ERRORS, where n is larger than these."""
    a = ERRORS[1:]
    return np.concatenate(([0.0], np.cumsum(np.log2((n - a + 1) / a))))


def nested_success(n, r, t, rows, branches, found):
    """Success probability of a tree of partial eliminations, relative to that of one
    iteration of Prange's. A node at depth i has rows[i] rows and K + rows[i] columns
    left, and branches[i] children. A leaf with four errors among its columns
    finds them with probability `found`."""
    K = n - r
    success = np.where(ERRORS == 4, found, 0.0)  # by the number of errors left
    removed = ERRORS[:, None] - ERRORS[None, :]
    for i in reversed(range(len(branches))):
        chance = (lgC_row(K + rows[i + 1])[None, :] + lgC_row(rows[i] - rows[i + 1])[abs(removed)]
                  - lgC_row(K + rows[i])[:, None])
        child = np.exp2(np.where(removed >= 0, chance, -inf)) @ success
        success = -np.expm1(branches[i] * np.log1p(-np.minimum(child, 1 - 1e-13)))
    outside = np.array([lgC(r - rows[0], t - a) for a in ERRORS])
    return np.exp2(lgC_row(K + rows[0]) + outside - lgC(r, t)) @ success


def admissible(r, t, rows):
    """The stages must shrink, and their errors must fit in ERRORS."""
    return rows[0] * t / r < 55 and all(a - b > len(ERRORS) for a, b in zip(rows, rows[1:]))


def nested(n, r, t):
    """Three stages of partial eliminations, and two lists of pairs at each leaf.
    Returns the cost and the parameters."""
    K = n - r
    pairs = lgC(K, 2)
    last = ceil(pairs) + 6  # rows left at a leaf
    # A batch has 2^b entries a list. An entry costs the b + 1.4 bits that it takes to
    # tell it from the others, plus its share of the loop over the sorted columns.
    entry = min(b + 1.4 + exp2(pairs - 2 * b - 1) for b in (pairs - s for s in range(12, 20)))

    def cost(point):
        rows, branches, fraction = [round(u) for u in point[:3]] + [last], point[3:6], point[6]
        if not admissible(r, t, rows) or min(branches) < 1 or fraction > 1 / 4:
            return inf
        kept = rows[1:3] + [last + 16]  # a leaf computes 16 more rows, to reject false matches
        work = 2 * fraction * exp2(pairs) * entry + 2 * K * kept[2]
        for u, v, m in reversed(list(zip(rows, kept, branches))):
            work = m * (work + product(u, u, u) * 2 / 3 + product(v, u, K))
        success = nested_success(n, r, t, rows, branches, 6 * fraction - 8 * fraction**2)
        return baseline(n, r, t) + log2((work + elimination(n, r)) / success)

    return minimize(cost, [24 * r / t, 11 * r / t, 5 * r / t, 3000, 100, 200, 1 / 16])


def hoss(n, r, t):
    """The lower bound for BJMM of ePrint 2018/208, as ePrint 2023/845, Section 6.2, uses
    it. Returns the bound, the errors in the information set at which it is least,
    and the length of the lists in the last merge there, which it does not count."""
    def bound(p, rows):
        K = n - r + rows
        work = lgsum(lgC(K / 2, p // 8), lgC(K, p) - rows + log2(t * (r - rows)))
        return (HALF + lgC(n, t) - lgC(K, p) - lgC(r - rows, t - p) + work,
                p, lgC(K, p // 2) - lgC(p, p // 2))
    return min(bound(p, rows) for p in range(8, 160, 8) for rows in range(9 * p, 12 * p, 4))


# Dual attacks

def radius(length, dimension):
    """Distance from a random word to an ideal code of this length and dimension."""
    def covers(w):
        return lgC(length, w) - log2(max(1 - w / (length - w + 1), 1 / sqrt(length))) >= length - dimension
    return least(covers, 0, length // 2)


def dual(n, r, t):
    """The dual attack of ePrint 2023/1852, Proposition 3, with an ideal auxiliary code
    and without its last term. It bets that j errors lie among s columns, on which
    it decodes each check in an auxiliary code of dimension a. Returns the cost, the
    number of bets, j and a."""
    K, best, gauss = n - r, (inf,), log2(elimination(n, r))

    def bets(s, j):
        return HALF + lgC(n, t) - lgC(s, j) - lgC(n - s, t - j)

    # Checks that are sums of a few rows.
    for s in (floor(K * f) for f in (1, 0.999, 0.997, 0.99, 0.97)):
        for a in range(8, 90):
            for j in range(1, 8):
                inside = samples = -2 * bias(s, radius(s, a), j)
                for _ in range(2):
                    summed = least(lambda p: lgC(r, p) >= samples, 0, 100)
                    samples = inside - 2 * bias(n - s, summed + (K - s) // 2, t - j)
                work = lgsum(gauss, samples + log2(s), max(a, samples) + log2(a))
                best = min(best, (bets(s, j) + work, bets(s, j), j, a))

    # Sums of w rows that vanish on `zeros` further columns, each used with a list of codewords.
    for zeros in (0, 40, 48, 56, 64, 72):
        s = K - zeros
        radii = {e: radius(s, e / 2) for e in range(1, 140)}  # lists of 2^(a - e/2) codewords
        for j in range(1, 10):
            inside = {e: -2 * bias(s, x, j) for e, x in radii.items()}
            for w in range(2, 11, 2) if zeros else range(1, 11):
                available = 2 * lgC((r + zeros) / 2, w // 2) - zeros if zeros else lgC(r, w)
                outside, tries = -2 * bias(n - s, w, t - j), bets(s, j)
                for a in range(8, 70):
                    for e in range(max(1, 2 * a - 48), 2 * a + 1):
                        samples = inside[e] + outside
                        checks = samples - a + e / 2
                        if checks <= available and tries + samples < best[0]:
                            collide = (checks + zeros) / 2 + 1 + log2(zeros) if zeros else -inf
                            work = lgsum(gauss, collide, checks + log2(s), max(a, samples) + log2(a))
                            best = min(best, (tries + work, tries, j, a))
    return best


def lightest_checks(n, r, t):
    """The least weight of a parity check, how many such checks show their bias, and
    how many rows of eliminated matrices it takes to meet one."""
    w = least(lambda w: lgC(n, w) >= n - r, 0, n // 4)
    rows = n - r - lgsum(*(lgC(n - r, v) for v in range(w - 50, w)))
    return w, -2 * bias(n, w, t), rows


# Algebraic attacks

def algebraic(n, r, t, factor=1, exponent=1, degrees=None):
    """Least cost and its degree d, if linearization in degree d solves an instance of
    length n0 with factor * (2d - 3) * n0 / (t - 1) free bits, and costs the number
    of monomials to the power `exponent`."""
    def cost(d):
        n0 = floor(r / max(1 - factor * (2 * d - 3) / (t - 1), r / n))
        guesses = max(0, HALF + lgC(n, t) - lgC(n0, t))
        return guesses + exponent * lgC(2 * n0 - r, d), d
    return min(cost(d) for d in degrees or range(2, t // 2))


def algebraic_two_errors(n, r, t):
    """Bet that the information set holds exactly two errors and 2 lg K other positions
    hold none, and find the two in degree 2."""
    K = n - r
    return HALF + lgC(n, t) - lgC(K, 2) - lgC(r - 2 * log2(K), t - 2) + lgC(n + K, 2)


def algebraic_factor(n, r, t, target, exponent=1):
    """The largest factor, in tenths, at which that cost is still at least the target."""
    return (least(lambda i: algebraic(n, r, t, i / 10, exponent)[0] < target, 10, 300) - 1) / 10
