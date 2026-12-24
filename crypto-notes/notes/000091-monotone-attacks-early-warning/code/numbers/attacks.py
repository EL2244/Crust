"""Evaluates published cost formulas of decoders on our problem, and compares them with the baseline.

Each iteration takes a new information set. The formulas are for errors of a fixed weight, so we average their success
probabilities over the weight of a sum of v errors. Most of them count an addition and a multiplication separately,
and we halve every count to get steps. The columns marked "free" charge nothing for Gaussian elimination, so they also
bound what can be gained by sharing it between iterations.

    Stern              Peters, ePrint 2009/589, as given in (3.3) and (3.8) of ePrint 2023/1865
    projective Stern   Carrier, Hatey and Tillich, ePrint 2023/1865, Theorem 5.4, with one inner iteration
    MitM-LA            Elbro and Santini, ePrint 2025/1523, Propositions 2 and 3
"""
from functools import cache
from math import comb, exp, expm1, lgamma, log1p, log2

q, n, r, t = 65521, 2**16, 2**15 + 24, 384
k = n - r

# Half of the chosen columns are unit vectors already. Prange's algorithm needs an LU decomposition of the rest.
LU = (r // 2)**3 / 3
# The other formulas compute the whole systematic form: (6) of ePrint 2025/1523, halved.
u = r * r / n
SYSTEMATIC_FORM = (r - 0.5) * (r - u) * (n + k - u - 1) / 2


@cache
def weights(v):
    """The distribution of the weight of a sum of v errors."""
    if v == 0:
        return {0: 1.0}
    new = {}
    for w, x in weights(v - 1).items():
        up, down = (n - w) / n * (1 - 1 / q), w / n / q
        for w2, y in (w + 1, up), (w, 1 - up - down), (w - 1, down):
            new[w2] = new.get(w2, 0) + x * y
    return {w: x for w, x in new.items() if x > 1e-30}


def ln_comb(a, b):
    return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)


@cache
def chance(v, listed, rest):
    """The probability that the support is a given set of `listed` positions and any subset of `rest` others."""
    return sum(x * exp(ln_comb(rest, w - listed) - ln_comb(n, w)) for w, x in weights(v).items() if w >= listed)


def check(v, listed):
    """The cost of discarding one false candidate."""
    return q / (q - 1) * max(v - listed + 1, 1) * listed * (1 + (q - 2) / (q - 1))


# Each decoder yields (operations other than elimination, success probability) for each choice of its parameters.

def prange(v):
    yield 2, chance(v, 0, r)


def stern(v):
    for p in 1, 2, 3:
        supports = comb(k // 2, p)
        size = supports * (q - 1)**p
        for l in range(1, 13):
            cost = l * (k / 2 - p + 1 + 2 * size) + check(v, 2 * p) * size**2 / q**l
            yield cost, supports**2 * chance(v, 2 * p, r - l)


def projective_stern(v):
    for p in 1, 2, 3:
        left, right = comb((k + 1) // 2, p), comb(k + 1 - (k + 1) // 2, p)
        L1, L2 = left * (q - 1)**(p - 1), right * (q - 1)**(p - 1)
        for l in range(1, 13):
            cost = l * (k + 2 * p - 1 + 2 * (L1 + L2)) + (2 * p + check(v, 2 * p)) * (q - 1) * L1 * L2 / q**l
            yield cost, left * right * chance(v, 2 * p, r - 1 - l)


def mitm_la(v):
    invertible = 1 - 1 / q - 1 / q**2
    for w0 in 1, 2, 3:
        for w in range(w0 + 1, 2 * w0 + 1):
            for l in range(w0, 13):
                m = k + 1 + l
                # Two vectors of weight w0 with a sum of weight w: i entries cancel, and j overlap without cancelling.
                shapes = [(i, 2 * w0 - 2 * i - w) for i in range(w0 + 1) if 2 * w0 - 2 * i >= w]
                R = sum(comb(w, j) * comb(w - j, (w - j) // 2) * (q - 2)**j * comb(m - w, i) * (q - 1)**i
                        for i, j in shapes)
                f = sum(comb(w0, i) * comb(w0 - i, j) * comb(m - w0, w + i - w0) * (q - 2)**j
                        * (q - 1)**(w + i - 2 * w0) for i, j in shapes) / comb(m, w0)
                L = comb(m, w0) * invertible * (1 - 1 / q)**w0
                collisions = L**2 / q**(l - w0)
                cost = w0**2 * (w0 + 1) * comb(m, w0) + 2 * (l - w0) * w0 * L + (2 * w0 + check(v, w) * f) * collisions
                survives = -expm1(R * log1p(-invertible * (q - 1) / q**w0))
                yield cost, comb(m, w) * chance(v, w, n - m) * survives


def best(decoder, v, elimination):
    """The logarithms of the least work factor, and of the steps in one iteration for it."""
    return min((log2((elimination + cost / 2) / p), log2(elimination + cost / 2)) for cost, p in decoder(v) if p > 0)


for v in range(t + 1):
    weights(v)
print("All figures are logarithms to base 2.\n")
print(f"steps in an LU decomposition   {log2(LU):.1f}")
print(f"steps for the systematic form  {log2(SYSTEMATIC_FORM):.1f}\n")
print("                    work factor at 384 errors           least work factor over 2^v, free")
print("decoder             charged  (iteration)   free         36 <= v <= 137   2 <= v <= 384")
free = {}
for name, decoder, elimination in (("Prange", prange, LU), ("Stern", stern, SYSTEMATIC_FORM),
                                   ("projective Stern", projective_stern, SYSTEMATIC_FORM),
                                   ("MitM-LA", mitm_la, SYSTEMATIC_FORM)):
    total, iteration = best(decoder, t, elimination)
    above = {v: best(decoder, v, 0)[0] - v for v in range(2, t + 1)}
    free[name] = above
    print(f"{name:<20}{total:<9.1f}{f'({iteration:.1f})':<14}{above[t] + t:<13.1f}"
          f"{min(above[v] for v in range(36, 138)):<17.1f}{min(above.values()):.1f}")

print("\nWork factor at v errors, free. The paper's figure draws the line 2^v for the known decoders.\n")
print(("v     " + "".join(f"{name:<18}" for name in free)).rstrip())
for v in range(32, t + 1, 32):
    print((f"{v:<6}" + "".join(f"{above[v] + v:<18.1f}" for above in free.values())).rstrip())
