"""The fourth-root map, for p = 15 mod 16: as written, its inverse, and three ways to compute it with fewer products."""
import functools
from types import SimpleNamespace

from derive import pad


@functools.cache
def constants(E):
    p, B, root_eta = E.p, E.div(E.b, 12), E.sqrt(E.ETA)[1]
    c = SimpleNamespace(B=B, BINV=E.div(1, B), K=E.div(-432, E.b**2), SQRT2=E.sqrt(2)[1])
    # The shorter programs leave the factor B out of q.  sign = 1 if B is a square, else -1, and w^2 = sign B.
    w, c.sign = pow(B * B, (p + 1) // 8, p), 1 if E.is_square(B) else -1
    c.KP = E.div(w, B)
    c.KM = c.KP * c.SQRT2 % p
    # The affine program scales x by 1 / ETA or 1 / gamma^2.
    gamma = 2 * c.sign * w
    omega = E.div(gamma, root_eta)
    c.H1, c.H2 = E.div(3 * E.X0**2 - 3, E.ETA**2), E.div(3 * E.X0, E.ETA)
    c.H0 = (1 - c.H1 * c.H2) % p                      # g(X0 + ETA U) = ETA^3 ((U^2 + H1)(U + H2) + H0)
    c.ETA3, c.X0 = E.ETA**3 % p, E.div(E.X0, E.ETA)
    c.X1, c.ETA = E.div(E.X1, gamma**2), E.div(E.ETA, gamma**2)
    c.W2, c.W3 = c.sign * omega**2 % p, omega**3 % p
    c.MP, c.MM = root_eta**3 % p, E.div(-c.SQRT2 * E.ETA**3, gamma**3)
    c.IP, c.IM = E.div(w, omega), E.div(-w, c.SQRT2)
    return c


def root(E, s, q):
    """ROOT: (sq, z, r) with z^2 = s if sq and -s otherwise, r^2 q = z, and q r a square."""
    p = E.p
    r = pow(s * q * q, (p - 7) // 8, p) * s * q % p
    z = r * r * q % p
    return z * z % p == s, z, r


def second(E, s):
    """Lines 3, 4, 6 and 7 without the sign: sq, z and the second point."""
    c = constants(E)
    l = 1 - s
    n, k = l * l + 16 * s, c.K * s * l
    sq, z, r = root(E, s, c.B * (n**3 + k * l**3))
    m, k, e = (1, 0, 1 + z) if sq else (l + 4 * z, k, c.SQRT2 * (1 - z) * (l + 4 * z))
    f = r * e
    return sq, z, E.affine((n * m * m + k * l) * f, m**3 - k, c.BINV * z * e * e * f)


def summands(E, u, v):
    v = v or 1
    x = E.X0 + E.ETA * u * u
    sq, z, P2 = second(E, E.g(x) * v * v % E.p)
    x, j = (x, 1) if sq else (E.X1 * u * u - E.ETA, u)
    return E.affine(x * j * v, z, j**3 * v), E.neg(P2) if u & 1 else P2


def written(E, u, v):
    return E.add(*summands(E, u, v))


def attempt(E, P, s, bit):
    """One try of the inverse, for a field element s and a bit: the pair (u, v), or None."""
    if s == 0:
        return None
    sq, z, P2 = second(E, s)
    P1 = E.add(P, P2 if bit else E.neg(P2))
    if P1 is None:
        return None
    x, y = P1
    U = E.div(x - E.X0, E.ETA) if sq else E.div(E.ETA, E.X1 - x)
    ok, u = E.sqrt(U)
    if not ok or (U == 0 and bit):
        return None
    u = u if u & 1 == bit else E.p - u
    return u, E.div(z, y if sq else y * u**3)


def invert(E, P, k, rng):
    """Bytes that the map sends to P, or None if k tries fail."""
    for _ in range(k):
        if pair := attempt(E, P, rng.randrange(E.p), rng.getrandbits(1)):
            return pad(E, pair, rng)


def start(E, u, v):
    c = constants(E)
    v, U = v or 1, u * u
    x = E.X0 + E.ETA * U
    s = E.g(x) * v * v % E.p
    l = 1 - s
    A = l * l
    n, k = A + 16 * s, c.K * (l - A)
    return c, v, U, x, s, l, n, k, n**3 + k * l * A


def shared(E, u, v):
    """The same function with common terms shared."""
    p = E.p
    c, v, U, x, s, l, n, k, q = start(E, u, v)
    r = pow(s * q * q, (p - 7) // 8, p) * s * q
    z = r * r * q
    sq = z * z % p == s
    r, z = -r if u & 1 else r, c.sign * z
    m, k, e, j = (1, 0, c.KP * (1 + z), v) if sq else (l + 4 * z, k, c.KM * (1 - z), u * v)
    x, U = (x, 1) if sq else (E.X1 * U - E.ETA, U)
    f = r * e * m
    return E.add(E.affine(x * j, z, U * j), E.affine((n * m * m + k * l) * f, m**3 - k, f**3 * q))


def forward(E, u, v):
    """The same function from the exponent (p + 1) / 8."""
    p = E.p
    c, v, U, x, s, l, n, k, q = start(E, u, v)
    r = pow(s * q * q, (p + 1) // 8, p)
    a = r * r
    sq = (a * a - s * q * q) % p == 0
    r, a = -r if u & 1 else r, c.sign * a
    m, k, j = (q, 0, v * q) if sq else (q - s * q + 4 * a, k * q * q, u * v * q)
    e = c.KP * (q + a) if sq else c.KM * (q + s * a + 3 * (s * q + a))
    x, U = (x, 1) if sq else (E.X1 * U - E.ETA, U)
    f = r * e
    return E.add(E.affine(x * j, a, U * j), E.affine((n * m * m + k * l) * q * f, (m**3 - k * q) * q * q, f**3))


def denominators(E, u, v):
    """For each branch, s a square or not, the terms h0, h1 of h0 + h1 z (times 1 - s in the second), which vanishes where
    the two points have the same abscissa, and a multiple of its norm that also covers the poles of the two points."""
    c = constants(E)
    U, v = u * u, v or 1
    s = c.ETA3 * ((U * U + c.H1) * (U + c.H2) + c.H0) * v * v % E.p
    e, x, N = 1 - s, U + c.X0, c.X1 * U - c.ETA
    A = e * e
    n, P = A + 16 * s, A * A - 256 * s * s + c.K * s * A
    hp = c.W2 * n - 8 * x * s, -4 * (x + x * s)
    hm = c.sign * U * P + 16 * N * (3 * (s**3 + s) + 10 * s * s), 8 * (c.sign * U * n - N * A)
    Dp = e * (hp[0]**2 - s * hp[1]**2)
    Dm = u * (s**3 + 1 + 15 * (s * s + s)) * (hm[0]**2 + s * A * hm[1]**2)
    return s, hp, hm, Dp, Dm


def almost(E, u, v):
    """Another function: the identity if u = 0, s^2 = 1, s^2 + 14 s + 1 = 0 or the two points are equal; else the sum."""
    s = E.g(E.X0 + E.ETA * u * u) * (v or 1)**2
    P1, P2 = summands(E, u, v)
    return E.add(P1, P2) if u * (s * s - 1) * (s * s + 14 * s + 1) % E.p and P1 != P2 else None


def inverse_in_power(E, u, v):
    """The function almost, in affine coordinates from the one power; (0, 0) stands for the identity."""
    p, c = E.p, constants(E)
    s, hp, hm, Dp, Dm = denominators(E, u, v)
    U, v = u * u, v or 1
    hv, e = ((U * U + c.H1) * (U + c.H2) + c.H0) * v, 1 - s
    A = e * e
    q = (A + 16 * s)**3 + c.K * s * A * A
    D = (Dp * Dm)**2 % p                              # D^4 is an eighth power, which leaves the root as it is
    Y = s * q * D**3
    rho = pow(Y * q * D, (p - 7) // 8, p)
    w = rho * Y
    r = w * q
    z = c.sign * r * w % p
    sq = z * z % p == s
    i = rho * (q * D)**2 * w * Dp * Dm                # +-1 / (z Dp Dm)
    r = -r if u & 1 else r
    if sq:
        Z, a0, a1, b0, b1 = 2 * (z + s), 1, z, hp[0], z * hp[1]
        i, Y2, N, u3, M, double = i * Dm * c.IP, r, U + c.X0, c.W3, c.MP, 1
    else:
        Z, a0, a1, b0, b1 = 2 * (z - s * s + 3 * (s * z - s)), 1 + 3 * s, s * z + 3 * z, hm[0], (z - s * z) * hm[1]
        Y2 = r * (e * A - 48 * s * e - c.K * s * e + 4 * z * (3 * A - 16 * s))
        i, N, u3, M, double = i * Dp * c.IM, c.X1 * U - c.ETA, u * U, c.MM, 2
    i, H, Zp = i * (a0 - a1) * (b0 - b1), b0 + b1, 2 * (a0 + a1)
    Q = double * Z * Zp
    S = hv * Zp * Q * M
    slope, J = (Y2 * u3 - S) * i, H * i
    T = z * J * J
    x1 = N * Q * T
    x = (slope * slope - H * T - 2 * x1) % p
    y = (slope * (x1 - x) - S * T * J) % p
    return E.affine(x, y, 1) if (x, y) != (0, 0) else None
