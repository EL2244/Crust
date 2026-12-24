#!/usr/bin/env python3
"""The attack estimates of the paper's section "Attacks". Sizes and costs are binary logarithms.

The estimates are heuristic: lists are taken to have their expected sizes and to behave like random
lists. Memory is free unless a limit is given. Costs are for success probability 1/2.
"""
from functools import lru_cache
from itertools import product
from math import ceil, comb, expm1, lgamma, log, log2

ASSUMED = dict(n=1_368_000, k=4520, w=29)   # the problem SD
ONE_SUM = dict(n=1_371_904, k=4032, w=27)   # one sum in a public key
NOISE = 1 / 16
HASH = log2(153_600)
HALF = log2(log(2))                         # ln(2)/p tries succeed with probability 1/2


@lru_cache(None)
def choose(n, k):
    return log2(comb(n, k))


def steps(first, last, step):
    return [first + i * step for i in range(round((last - first) / step) + 1)]


def hit(mean):
    """The probability that a Poisson variable with this mean is not zero."""
    return -expm1(-mean)


# Finding w of n rows of k bits from their sum.

def prange(n, k, w):
    """The number of tries until k random rows contain the w hidden ones."""
    return choose(n, w) - choose(k, w)


def lists(n, k, w, shared=(0, 1, 2), memory=None, repeats=True, bit_operations=True):
    """Information-set decoding with representations.

    The list holds sets of v rows whose labels begin with r1 zeros. Each is the sum of two sets from
    the pool that share s rows, and all labels in the pool begin with the same r2 bits.
    A set of v rows can be made from the pool in `ways` ways on average.
    """
    best = {'cost': 1e9}
    outside = n - k + 340    # rows that are not eliminated; the exact number does not matter
    for v, s in product(range(10, 26, 2), shared):
        u = v // 2 + s
        splits = choose(v, v // 2) + choose(outside - v, s) - 1
        for ways in steps(-2, 1, 0.1):
            r2 = splits - ways
            pool = choose(outside, u) - r2
            filed = log2(sum(comb(u, i) for i in range(1, s + 1))) + pool if s else pool
            made = hit(2**ways) if repeats else min(1, 2**ways)
            for size in steps(filed - 4, filed + 30, 0.2):
                r1 = choose(outside, v) + ways - size
                label = ceil(r1 + size)
                if r1 < r2 or memory and size + log2(size) > memory:
                    continue
                # The probability that p hidden rows are not eliminated and are found.
                found = {}
                for p in range(2, min(w, 2 * v) + 1, 2):
                    pairs = choose(p, p // 2) + choose(outside - p, v - p // 2) - 1
                    split = choose(outside, p) + choose(k - label - 1, w - p) - choose(n, w)
                    found[p] = 2**split * hit(2**(pairs - r1) * made**2)
                if bit_operations:
                    # One operation for each bit of a label that is computed or of a row's index.
                    entry = size + 2**(pool - size) * (label - r2)
                    entry += 2**(filed - size) * log2(n / u) if s else 0
                else:
                    entry = 1 + 2**(filed - size)
                tries = HALF - log2(sum(found.values()))
                cost = size + log2(entry) + tries
                if cost < best['cost']:
                    best = dict(cost=cost, v=v, s=s, p=max(found, key=found.get), label=label,
                                r1=r1, r2=r2, pool=pool, list=size, per_entry=round(entry), tries=tries)
    return best


def vanishing(n, k, w, exponent):
    """The test that counts homogeneous polynomials with degree below c along each of some rows.

    All but `variables` dimensions are eliminated, and v hidden rows must lie among the rows that
    are kept. A rank computation on a matrix of side N is charged N^exponent.
    """
    def forms_exist(rows, variables, c, degree):
        # Are the coefficients of (1 - z^c)^rows / (1 - z)^variables positive up to this degree?
        coefficient, total, by_residue = 1, 0, [0] * c
        for d in range(1, degree + 1):
            total += coefficient
            by_residue[(d - 1) % c] += coefficient
            coefficient = (variables * total - rows * c * by_residue[d % c]) // d
            if coefficient <= 0:
                return False
        return True

    best = {'cost': 1e9}
    for c, v, variables in product((2, 3, 4), range(4, w + 1), range(k - 1, 200, -100)):
        degree = ceil(v * (c - 1) / 2) + 1
        eliminated = k - 1 - variables
        if degree <= c or eliminated < w - v:
            continue
        low, high = v, n - eliminated
        while low < high:
            middle = (low + high + 1) // 2
            low, high = (middle, high) if forms_exist(middle, variables, c, degree) else (low, middle - 1)
        side = choose(variables + degree - 1, degree)
        tries = choose(n, w) - choose(low, v) - choose(eliminated, w - v)
        if exponent * side + tries < best['cost']:
            best = dict(cost=exponent * side + tries, c=c, v=v, degree=degree, variables=variables,
                        rows=low, side=side, tries=tries)
    return best


def near_pairs(n, w, size):
    """How many random sums of `size` rows it takes until two consist of different hidden rows."""
    pairs = choose(w, size) + choose(w - size, size) - 1
    return choose(n, size) + (HALF - pairs) / 2


# LPN with a secret of k bits.

@lru_cache(None)
def rounding_bias(length, dimension):
    """The bias of one bit of the distance from a random word to an ideal covering code."""
    low, high = 0.0, 0.5
    for _ in range(30):
        x = (low + high) / 2
        entropy = -x * log2(x) - (1 - x) * log2(1 - x)
        low, high = (x, high) if entropy < 1 - dimension / length else (low, x)
    return log2(1 - 2 * low)


@lru_cache(None)
def light(length, weight):
    """The probability that this many noise bits have at most this weight."""
    return log2(sum(2**((lgamma(length + 1) - lgamma(j + 1) - lgamma(length - j + 1)) / log(2)
                        + j * log2(NOISE) + (length - j) * log2(1 - NOISE))
                    for j in range(min(weight, length) + 1)))


def bkw(k, memory=None):
    """BKW with a covering code.

    A list of samples that begin with `zeros` zeros is collected once. Each try changes the basis,
    adds pairs of samples in several rounds, rounds the remaining coordinates to the code, and
    applies a Walsh-Hadamard transform. It succeeds if the new secret has few ones there.
    """
    best = {'cost': 1e9}
    sizes = range(100, 300) if memory is None else [int(memory - log2(k))]
    for rounds, size, budget in product(range(4, 9), sizes, range(310, 360, 2)):
        zeros = max(0, int(budget - size - log2(k)))
        left = k - zeros - rounds * (size - 1)
        for dimension in (size, size + 2, size + 4):
            needed = (log2(2 * log(2) * dimension) - size) / 2    # the least bias that shows
            weight = int((needed - 2**rounds * log2(1 - 2 * NOISE)) // rounding_bias(left, dimension))
            if weight < 0:
                continue
            one_try = 2.0**size * (rounds * (k + left) / 2 + left) + 2.0**dimension * dimension * 8
            tries = max(0, HALF - light(left, weight))
            cost = log2(2.0**(size + zeros) * (k + 1) + one_try * 2**tries)
            if cost < best['cost']:
                best = dict(cost=cost, rounds=rounds, list=size, zeros=zeros, left=left,
                            dimension=dimension, weight=weight, tries=tries)
    return best


def other_sets(n, k):
    """The least weight at which the sets of rows with a given sum are numerous enough to vote."""
    needed = lambda weight: -2 * weight * log2(1 - 2 * NOISE)
    weight = next(x for x in range(1, k) if choose(n, x) - k >= needed(x))
    return dict(weight=weight, sets=needed(weight))


def dual(n, k, w):
    """The number of light words Hs that show a bias on w hidden rows, if the lightest are free."""
    return -2 * w * rounding_bias(n, k)


def show(name, result):
    number = lambda x: f'{x:.1f}' if isinstance(x, float) else str(x)
    if isinstance(result, dict):
        print(f'  {name}\n      ' + ', '.join(f'{key} {number(x)}' for key, x in result.items()))
    else:
        print(f'  {name}: {number(result)}')


if __name__ == '__main__':
    n, k, w = ASSUMED.values()
    print('SD: 29 of 1,368,000 rows of 4520 bits')
    show("Prange's algorithm, tries", prange(n, k, w))
    show('lists', lists(n, k, w))
    show('lists, with no shared rows in the pool', lists(n, k, w, shared=[0]))
    show('lists, with memory below 2^144', lists(n, k, w, memory=144))
    show('lists, if no set were made twice', lists(n, k, w, repeats=False))
    show('lists, at one operation for each entry', lists(n, k, w, bit_operations=False))
    show('lists, with two more hidden rows', lists(n, k, w + 2))
    show('lists, on the instance that a solver without guesses would solve', lists(1_371_904, 4200, 27))
    show('dual attack, words', dual(n, k, w))
    show('dual attack, percentage of ones in the lightest words', 50 * (1 - 2**rounding_bias(n, k)))
    show('vanishing polynomials, rank in quadratic time', vanishing(n, k, w, 2))
    show('vanishing polynomials, rank in linear time', vanishing(n, k, w, 1))
    for degree in 4, 5:
        show(f'quadratic equations for the weight, if degree {degree} were enough', 2 * choose(6 * n + degree, degree))
    show('sums of ten rows that contain a near pair', near_pairs(n, w, 10))

    print('LPN: a secret of 4352 bits')
    show('guessing samples without noise, tries', -4352 * log2(1 - NOISE))
    show('BKW', bkw(4352))
    show('BKW, with memory below 2^144', bkw(4352, memory=144))
    show('BKW, with 256 more bits', bkw(4352 + 256))

    n, k, w = ONE_SUM.values()
    print('The scheme')
    show('trying all messages', 130 + 7 + HASH)
    show('a failing ciphertext, at least', 117.7 + 24 + HASH)
    show("a given secret set, Prange's algorithm, tries", prange(n, k, w))
    show('a given secret set, lists', lists(n, k, w))
    show('one column of a ciphertext, guessing samples without noise, tries', -k * log2(1 - NOISE))
    show('other sets of rows with the same sum', other_sets(n, k))
