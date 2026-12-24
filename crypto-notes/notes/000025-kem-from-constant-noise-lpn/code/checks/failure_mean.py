"""The bound on the probability of a decryption failure, on average over keys.

Checks that the admissibility rule is monotone and counts the candidates, both in exact
arithmetic, and then evaluates the paper's bound in double precision.
"""
from itertools import combinations, product
from math import comb, factorial, log, log2, pi, sqrt
import numpy as np
from scipy.stats import binom

n, w, P, rho = 1371904, 27, 3456, 7 / 8
nu = 64 * P                                    # bits in a block
LEVELS = np.arange(1024)

# ---- The rule.  The classes 24 (global), 20 (coset) and 32 (deep) stand for infinity.
END = [1, 2, 3]                                # END[c] is the last rank of class c
while len(END) < 32:
    END.append(2 * END[-2])


def admissible(a):
    """Boolean array indexed by (c_{a+1}, ..., c_5)."""
    depth = 32 if a == 3 else 20
    *cs, c4, c5 = np.indices((25,) * (3 - a) + (depth + 1,) * 2)
    weight = lambda c: np.where(c < 2, 0, 38 + c + c ** 3 // 4500)
    e = [np.maximum(c, 1) for c in cs]
    top = np.max([0 * c4] + e, axis=0)
    e += [np.where(c > 0, np.maximum(top, c + 20), top) for c in (np.minimum(c4, c5), np.maximum(c4, c5))]
    s = sum(c * (c >= 2) for c in cs) + c4 + c5
    penalty = np.array([0, 37, 60, 86, 96, 96])[sum(1 * (x == 1) for x in e)]
    total = s + penalty + sum(map(weight, e)) + weight(e[-1])
    finite = np.all([c < 24 for c in cs] + [c4 < depth, c5 < depth], axis=0)
    return finite & ((s <= 5) | (total <= [253, 263, 258, 253][a]))


OK = [admissible(a) for a in range(4)]


def check_rule():
    for a in range(4):
        for axis in range(OK[a].ndim):         # lowering a class
            assert (np.diff(OK[a].astype(int), axis=axis) <= 0).all()
    for a in range(3):                         # deleting a global class 0
        assert (OK[a][0] <= OK[a + 1][..., :21, :21]).all()


def count_candidates():
    size = np.diff([0] + END + [END[-1]])      # number of ranks in each class
    pairs = [ok @ size[:ok.shape[-1]] @ size[:ok.shape[-1]] for ok in OK]
    total = 0
    for places in combinations(range(6), 3):
        for c in product(range(24), repeat=3):
            a = 0
            while a < 3 and places[a] == a and c[a] == 0:
                a += 1
            total += 3 * int(size[c[0]] * size[c[1]] * size[c[2]] * pairs[a][c[a:]])
    return total


# ---- Wrong symbols in one block.
LEAST = 2 * -(-8 * LEVELS // 3)                # least even score that is at least 16 level / 3
q = binom.sf((nu + LEAST) // 2 - 1, nu, 0.5) + 2.0 ** -218
q[0] = 1


def phi(d, t, star):
    """phi_d(t), or phi*_d(t) if star, at every level."""
    mu = 2.0 ** d * q

    def tuples(j):
        best = term = np.ones(1024)
        while 2 ** j <= t:
            term = term * mu / (t + 1 - 2 ** j)
            best, j = np.minimum(best, term), j + 1
        return best
    plain = np.minimum(tuples(0), mu / (mu + np.maximum(t - mu, 0) ** 2))
    share = 2.0 ** (d - 30)
    return (1 - share) * plain + share * tuples(1) if star else plain


def distribution(tails):
    """The distribution on 0, 1, ..., infinity whose tails are the running minima of the given bounds."""
    t = np.minimum.accumulate([np.ones(1024)] + tails + [np.zeros(1024)])
    return (t[:-1] - t[1:]).T


GLOBAL = [distribution([phi(30, t, s) + phi(20, 64, s) + phi(6, 4, s) for t in END[:24]]) for s in (0, 1)]
COSET = [distribution([phi(20, t, s) + phi(6, 4, s) for t in END[:20]]) for s in (0, 1)]
DEEP = [distribution([phi(20, t, s) for t in END[:32]]) for s in (0, 1)]


# ---- Six blocks.
def distinct_rows(a):
    """The distinct tables 'not admissible' in (c_4, c_5), and the table of each (c_{a+1}, ..., c_3)."""
    seen = {}
    index = [seen.setdefault(r.tobytes(), len(seen)) for r in ~OK[a].reshape(25 ** (3 - a), -1)]
    return np.array([np.frombuffer(r, bool) for r in seen], float).T, np.reshape(index, (25,) * (3 - a))


BAD = [distinct_rows(a) for a in range(4)]


def Omega(a, weight):
    """The sum Omega_a for an array of 1024 nonnegative weights.

    The sum is built from lambda_6 upwards.  Arrays come in pairs: the first has plain distributions
    only, and the second is summed over the ways to star one distribution.  Axis 0 is the last level.
    """
    def up(x):                                 # sum over lower levels, with half weight at a tie
        lower = np.concatenate([0 * x[:1], np.cumsum(x[:-1], axis=0)])
        return ((lower + x / 2).T * weight).T

    law = DEEP if a == 3 else COSET
    x5 = [up(up(weight)[:, None] * l) for l in law]
    outer = lambda l, x: (l[:, :, None] * x[:, None, :]).reshape(1024, -1) @ BAD[a][0]
    x4 = outer(law[0], x5[0]), outer(law[1], x5[0]) + outer(law[0], x5[1])

    def above(index):
        if index.ndim == 0:
            return x4[0][:, index], x4[1][:, index]
        plain, star = (up(np.stack(x, axis=1)) for x in zip(*map(above, index)))
        return (GLOBAL[0] * plain).sum(1), (GLOBAL[1] * plain + GLOBAL[0] * star).sum(1)

    plain, star = above(BAD[a][1])
    mu = 2.0 ** 30 * q
    psi = plain if a == 3 else np.where(6 * mu >= 1, plain, mu * ((a + 1) * plain + star))
    return 720 / factorial(a) * psi.sum()


# ---- The true symbol.
def kraw(b):
    old, new = 1, b
    for j in range(1, w):
        old, new = new, (n * b * new - j * old) / (n - j)
    return new


def deviation(u, kappa):
    l = log(comb(64, u)) + (kappa + u + 1) * log(2)
    return (2 * l / 3 + sqrt(4 * l * l / 9 + 2 * n * (1 - rho ** (2 * u)) * l)) / n


GRID = np.concatenate([[0], pi / 2 * 1.01 ** -np.arange(1200, -1, -1)])


def cdf(kappa, ones):
    """F(0), ..., F(1024) for a kappa-typical matrix with at most the given number of ones."""
    gamma = [1] + [comb(64, u) * rho ** u * max(rho ** u + deviation(u, kappa), 0.01) ** w for u in range(1, 65)]
    low = 64 * rho * kraw(1 - ones / (32 * n))
    assert low > 1
    x = 0.033                                  # the score wraps around
    assert P * log(np.cosh(x) ** 64 * np.polyval(gamma[::-1], np.tanh(x))) - 13654 * x < -150 * log(2)
    s = LEAST[1:] - 2
    s = s[s < P * low]
    x = (low / 64 - s / nu)[:, None]
    v1, v2 = np.sin(GRID[:-1]) ** 2, np.sin(GRID[1:]) ** 2
    C, S = np.sqrt(np.cosh(x) ** 2 - v1), np.sqrt(np.sinh(x) ** 2 + v2)
    first = np.sqrt(np.maximum(*[(np.cosh(x) - B * np.sinh(x)) ** 2 + (B * B - 1) * v2 for B in (low, gamma[1])]))
    ratio, rest = S / C, np.zeros_like(C)
    for u in range(64, 1, -1):
        rest += gamma[u]
        rest *= ratio
    log_G = 63 * np.log(C) + np.log(first + S * rest)
    bound = 2 / pi * np.exp(P * log_G + x * s[:, None]) @ np.diff(GRID) / -np.expm1(-2 * x[:, 0])
    F = np.concatenate([[0], 2.0 ** -150 + bound, np.ones(1024 - len(s))])
    return np.minimum.accumulate(F[::-1])[::-1]


def Delta(kappa, ones):
    weight = np.diff(cdf(kappa, ones))
    return sum(Omega(a, weight) for a in range(4))


if __name__ == "__main__":
    check_rule()
    print("the rule is monotone; candidates:", count_candidates())
    omega = lambda i: 4 * n + 1000 * i
    more = lambda i: binom.sf(omega(i), 64 * n, 1 / 16)
    main = 0
    for i in range(-5, 13):
        d = Delta(12, omega(i))
        main += ((1 if i == -5 else more(i - 1)) - more(i)) * d
        print(f"Delta(12, omega_{i}) = 2^{log2(d):.3f}", flush=True)
    d12, d30 = Delta(128, omega(12)), Delta(128, omega(30))
    print(f"weighted sum 2^{log2(main):.3f}")
    print(f"Delta(128, omega_12) = 2^{log2(d12):.3f}, Delta(128, omega_30) = 2^{log2(d30):.3f}")
    print(f"more than omega_12 ones 2^{log2(more(12)):.3f}, more than omega_30 ones 2^{log2(more(30)):.3f}")
    total = main + 2.0 ** -12 * d12 + more(12) * d30 + 2.0 ** -128 + more(30) + 2.0 ** -131
    print(f"mean failure probability at most 2^{log2(total):.3f}")
