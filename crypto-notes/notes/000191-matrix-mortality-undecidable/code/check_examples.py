"""Checks the paper's two numerical examples in exact arithmetic."""
from fractions import Fraction
from math import prod


def product(*matrices):
    result = matrices[0]
    for m in matrices[1:]:
        result = [[sum(x * y for x, y in zip(row, col)) for col in zip(*m)] for row in result]
    return result


def power(m, n):
    """The n-th power of m, for n >= 1."""
    if n == 1:
        return m
    half = power(m, n // 2)
    return product(half, half, m) if n % 2 else product(half, half)


def check_walk():
    """The machine with one rule, which increments the first counter, on input 0."""
    x_in, y_rule, x_halt, down, right, left = range(6)
    phase = [0, 0, 0, 1, 2, 3]
    primes = [83, 89, 97, 101]

    def mu(z):
        return prod(Fraction(p) ** (8 * (z[0] + j * z[1])) for j, p in enumerate(primes, 1))

    def kappa(i):
        return 2 ** (3 - i) * prod(primes) ** (4 + i)

    def U(s):
        return [[1 - 16 * s, 16 * s], [-16 * s, 1 + 16 * s]]

    def g(source, target, step, mark):
        before, after = kappa(phase[source]), kappa(phase[target])
        return [[after * mu(step) / before, after * mark], [0, 1]]

    # An edge is (source, target, step, mark).
    first = (x_in, x_in, (0, 1), 17)
    last = (left, left, (-7, 1), -1)
    inner = [(x_in, y_rule, (7, -1), 16)]
    inner += [(y_rule, y_rule, (-1, 2), 0)] * 6
    inner += [(y_rule, x_halt, (-1, 2), 16), (x_halt, down, (0, 1), 0)]
    inner += [(down, down, (0, -1), -16 if y in (14, 1) else 0) for y in range(14, -1, -1)]
    inner += [(down, right, (0, 0), 0)]
    inner += [(right, right, (1, 0), -16 if x == 7 else 0) for x in range(1, 8)]
    inner += [(right, left, (0, 0), 0)]
    assert len(inner) == 33

    W = product(*(product(U(e[1]), g(*e), U(-e[0])) for e in reversed(inner)))
    P = product(g(*last), U(-left))
    Q = product(U(x_in), g(*first))
    assert product(P, W, Q) == [[kappa(3) * mu((0, 1)) / kappa(0), 0], [0, 1]]

    R = product(Q, [[0], [1]], [[1, 0]], P)
    assert product(R, W, R) == [[0, 0], [0, 0]] != product(R, R)
    print("The product W of the 33 inner edges equals T, and RWR = 0.")


K = 400


def factors(operations, alternating):
    """The powers (sign, alpha, beta, exponent) of the product for a list of triples (ratio, a, b)."""
    result = [(1, 0, 0, 1)]
    for j, (ratio, a, b) in enumerate(operations, 1):
        result.append((1, 6 * Fraction(ratio), 6, a))
        result.append((1, -6 / Fraction(ratio), -6, b))
        result.append(((-1) ** j if alternating else 1, 6 if j == len(operations) else 0, 0, 1))
    return result


def translation_part(powers):
    def lam(i, sign, alpha, beta):
        k = K * sign
        if i % 2:
            return [[1, k, alpha + k * beta], [0, 1, 2 * beta], [0, 0, 1]]
        return [[1, 0, 2 * beta], [k, 1, alpha + k * beta], [0, 0, 1]]

    m = product(*(power(lam(i, *factor), x) for i, (*factor, x) in enumerate(powers, 1)))
    return m[0][2], m[1][2]


def carries(powers, n):
    """The carries c_0, ..., c_{L+1} of (7.2), solved from the left, for the target 6n e_1.

    The translation part equals the target exactly when the last two are zero.
    """
    zero = (0, 0, 0, 0)
    padded = [zero] + powers + [zero]
    c = [0, 0]  # c_1 = -d_0, and d_0 = 0 since the first factor has beta = 0
    for i in range(1, len(powers) + 1):
        sign, alpha, _, x = padded[i]
        digit = padded[i - 1][2] * padded[i - 1][3] + alpha * x + padded[i + 1][2] * padded[i + 1][3]
        if i == 1:
            digit -= 6 * n
        c.append(c[i - 1] - sign * K * x * c[i] - digit)
    return c


def check_signs():
    values = [2, 4, 12, 4, 4, 2, 1]
    correct = factors([(Fraction(b, a), a, b) for a, b in zip(values, values[1:])], alternating=True)
    assert translation_part(correct) == (6 * values[0], 0)
    assert not any(carries(correct, values[0]))

    wrong = [(1, 1, 2), (1, 319603, 320402), (1, 802, 2)]
    assert translation_part(factors(wrong, alternating=False)) == (6, 0)
    assert translation_part(factors(wrong, alternating=True)) != (6, 0)
    print("The wrong exponents give the translation part (6, 0) only without the alternating signs.")

    c = carries(factors(wrong, alternating=False), 1)
    at_separators = c[4::3]
    assert at_separators == [-4794, 4794, 0] and c[-1] == 0
    print("With all signs +, the carries at the next separators are", ", ".join(map(str, at_separators)) + ".")


if __name__ == "__main__":
    check_walk()
    check_signs()
