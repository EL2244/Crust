"""Binomial coefficients in logarithmic form, and other small tools."""
from math import exp2, inf, lgamma, log, log2

HALF = log2(log(2))  # turns lg(mean cost) into lg(cost of success probability 1/2)


def lgC(n, k):
    """lg of the binomial coefficient."""
    if k < 0 or k > n:
        return -inf
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def lgsum(*terms):
    """lg of a sum, given the lg of each term."""
    top = max(terms)
    return top + log2(sum(exp2(x - top) for x in terms))


def least(holds, low, high):
    """The least integer in [low, high] that has a monotone property."""
    while low < high:
        middle = (low + high) // 2
        if holds(middle):
            high = middle
        else:
            low = middle + 1
    return low


def bias(n, w, t):
    """lg of the bias of a parity check of weight w < n/2 on t random errors."""
    before, now = 1.0, 1 - 2 * w / n
    for j in range(1, t):  # the recurrence of the Krawtchouk polynomials
        before, now = now, ((n - 2 * w) * now - j * before) / (n - j)
    return log2(abs(now))


def minimize(cost, start):
    """Local search over positive parameters, one at a time."""
    point, best, step = list(start), cost(start), 2.0
    while step > 1.02:
        moved = False
        for i in range(len(point)):
            for factor in (step, 1 / step):
                trial = point[:i] + [point[i] * factor] + point[i + 1:]
                value = cost(trial)
                if value < best - 1e-4:
                    point, best, moved = trial, value, True
        if not moved:
            step **= 0.5
    return best, point
