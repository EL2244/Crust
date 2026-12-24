"""Constants of SwiftEC for P-521, which reaches the curve through an isogeny of degree 5.

A polynomial is the list of its coefficients modulo p, the constant term first."""
import functools
import itertools
from types import SimpleNamespace


def trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def add(f, g, p, k=1):
    """f + k g"""
    return trim([a + k * b for a, b in itertools.zip_longest(f, g, fillvalue=0)], p)


def mul(f, g, p):
    h = [0] * (len(f) + len(g))
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return trim(h, p)


def divide(f, g, p):
    """Quotient and remainder."""
    f, q, n, inverse = list(f), [], len(g) - 1, pow(g[-1], -1, p)
    for k in reversed(range(len(f) - n)):
        q.insert(0, f[k + n] * inverse % p)
        for i, b in enumerate(g):
            f[k + i] -= q[0] * b
    return q, trim(f[:n], p)


def power(f, e, m, p):
    """f^e modulo m"""
    r = [1]
    for bit in bin(e)[2:]:
        r = divide(mul(r, r, p), m, p)[1]
        if bit == "1":
            r = divide(mul(r, f, p), m, p)[1]
    return r


def gcd(f, g, p):
    while g:
        f, g = g, divide(f, g, p)[1]
    return f


def roots(f, p):
    """The roots of f in the field, in increasing order."""
    def split(f):
        if len(f) <= 2:
            return [-f[0] * pow(f[1], -1, p) % p] if len(f) == 2 else []
        for c in range(64):
            d = gcd(f, add(power([c, 1], (p - 1) // 2, f, p), [1], p, -1), p)
            if 1 < len(d) < len(f):
                return split(d) + split(divide(f, d, p)[0])
    return sorted(split(gcd(f, add(power([0, 1], p, f, p), [0, 1], p, -1), p)))


def five_division(a, b, p):
    """psi_5 = psi_4 psi_2^3 - psi_3^3 of y^2 = x^3 + a x + b."""
    g = [b, a, 0, 1]
    psi3 = [-a * a, 12 * b, 6 * a, 0, 3]
    sextic = [-8 * b * b - a**3, -4 * a * b, -5 * a * a, 20 * b, 5 * a, 0, 1]     # psi_4 / 4y
    return add(mul([32], mul(mul(g, g, p), sextic, p), p), mul(psi3, mul(psi3, psi3, p), p), p, -1)


def velu(a, b, x1, x2, p):
    """The isogeny whose kernel has the abscissas x1, x2: the image (a', b') and x -> x + M/K + N/K^2."""
    (v1, u1), (v2, u2) = ((6 * x * x + 2 * a, 4 * (x**3 + a * x + b)) for x in (x1, x2))
    K = mul([-x1, 1], [-x2, 1], p)
    M = trim([u1 + u2 - v1 * x2 - v2 * x1, v1 + v2], p)
    N = trim([u1 * x2 * x2 + u2 * x1 * x1 - (u1 + u2) * x1 * x2, (u1 - u2) * (x1 - x2)], p)
    return (a - 5 * (v1 + v2)) % p, (b - 7 * (u1 + u2 + x1 * v1 + x2 * v2)) % p, K, M, N


@functools.cache
def swiftec_constants(E):
    """The curve y^2 = x^3 + a x + b isogenous to E, the isogeny to E, and a point (X(u), Y(u)) of
    the conic X^2 + (3u^2 + 4a) Y^2 = -(u^3 + a u + b), with X quadratic and Y linear in u."""
    p = E.p
    a, b = velu(-3, E.b, *roots(five_division(-3, E.b, p), p), p)[:2]
    (K, M, N), = [v[2:] for x in itertools.combinations(roots(five_division(a, b, p), p), 2)
                  if (v := velu(a, b, *x, p))[:2] == (-3 * 5**4 % p, E.b * 5**6 % p)]
    # X = alpha u + beta + k h for h = 3u^2 + 4a.  First h has to divide (alpha u + beta)^2 + u^3 + a u + b,
    alpha = roots([-a * a, 0, -36 * b, 0, 48 * a], p)[0]
    beta = E.div(a, 6 * alpha)
    h, line = [4 * a, 0, 3], [beta, alpha]
    quotient, rest = divide(add(mul(line, line, p), [b, a, 0, 1], p), h, p)
    assert rest == []
    # then Y^2 = c0 + c1 u + c2 u^2 has to be a square; the coefficients are polynomials in k.
    c0, c1, c2 = [-quotient[0], -2 * beta, -4 * a], [-quotient[1], -2 * alpha], [0, 0, -3]
    k = roots(add(mul(c1, c1, p), mul(c0, c2, p), p, -4), p)[0]
    y1 = k * E.sqrt(-3)[1] % p
    X, Y = add(line, h, p, k), [E.div(c1[0] + c1[1] * k, 2 * y1), y1]
    assert add(add(mul(X, X, p), mul(h, mul(Y, Y, p), p), p), [b, a, 0, 1], p) == []
    return SimpleNamespace(a=a, b=b, X=X, Y=Y, K=K, M=M, N=N)
