"""The maps that DERIVE is compared with."""
import functools
import hashlib
import itertools

from isogeny import roots, swiftec_constants

# RFC 9380, sections 8.3 and 8.4: the bytes L of hash_to_field, the hash function
SUITES = {"P-384": (72, hashlib.sha384), "P-521": (98, hashlib.sha512)}


def expand_message_xmd(H, message, dst, length):
    tag, size = dst + bytes([len(dst)]), H().digest_size
    b0 = H(bytes(H().block_size) + message + length.to_bytes(2, "big") + b"\0" + tag).digest()
    out, block = b"", bytes(size)
    for i in range(1, -(-length // size) + 1):
        block = H(bytes(a ^ b for a, b in zip(b0, block)) + bytes([i]) + tag).digest()
        out += block
    return out[:length]


def wide_elements(E, data):
    """The second half of hash_to_field: the expanded bytes as field elements."""
    L = SUITES[E.name][0]
    assert len(data) % L == 0
    return [int.from_bytes(data[i:i + L], "big") % E.p for i in range(0, len(data), L)]


@functools.cache
def sswu_z(E):
    """The constant Z by the rule of appendix H.2: -12 for P-384, -4 for P-521."""
    return next(Z for k in itertools.count(2) for Z in (k, -k)
                if not E.is_square(Z) and not roots([E.b - Z, -3, 0, 1], E.p) and E.is_square(E.g(E.div(E.b, -3 * Z))))


def sswu_candidates(E, u):
    Z = sswu_z(E)
    d = (Z * Z * u**4 + Z * u * u) % E.p
    x1 = E.div(E.b * (d + 1), 3 * d) if d else E.div(E.b, -3 * Z)
    return x1, Z * u * u * x1 % E.p


def sswu(E, u):
    """The simplified SWU map, section 6.6.2."""
    x1, x2 = sswu_candidates(E, u)
    x = x1 if E.is_square(E.g(x1)) else x2
    y = E.sqrt(E.g(x))[1]
    return E.affine(x, y if y & 1 == u & 1 else -y, 1)


def sswu_twice(E, u0, u1):
    return E.add(sswu(E, u0), sswu(E, u1))


def sswu_twice_almost(E, u0, u1):
    """Another function: the identity if the two elements have a candidate abscissa in common, chosen or not."""
    return None if set(sswu_candidates(E, u0)) & set(sswu_candidates(E, u1)) else sswu_twice(E, u0, u1)


def encode_to_curve(E, data):
    return sswu(E, *wide_elements(E, data))


def hash_to_curve(E, data):
    return sswu_twice(E, *wide_elements(E, data))


def total_branch(E, t):
    """The branch W = t^2 of DERIVE."""
    x = E.X0 + E.ETA * t * t
    sq, y = E.sqrt(E.g(x))
    if sq:
        return E.affine(x, -y if t & 1 else y, 1)
    return E.affine((E.X1 * t * t - E.ETA) * t, y, t**3)


def total_twice(E, t0, t1):
    return E.add(total_branch(E, t0), total_branch(E, t1))


def icart(E, t):
    """Icart's map at 3t, for p = 2 mod 3, with 1 in the place of t = 0."""
    t = t or 1
    rho = pow(2 * t * (1 - 4 * E.b * t**2 + 18 * t**4 - 27 * t**8), (2 * E.p - 1) // 3, E.p)
    return E.affine(rho + 6 * t**3, 3 * t * rho + 9 * t**4 - 1, 2 * t)


def sixth_root_sum(E, t, u):
    return E.add(icart(E, t), total_branch(E, u))


def sixth_root_almost(E, t, u):
    """Another function: the identity also where the two points are equal."""
    P, Q = icart(E, t), total_branch(E, u)
    return E.add(P, Q) if P != Q else None


def sixth_root(E, t, u):
    """sixth_root_sum from one power, for p = 11 mod 12."""
    p, t, U = E.p, t or 1, u * u
    x = E.X0 + E.ETA * U
    A = 2 * t * (1 - 4 * E.b * t**2 + 9 * (2 * t**4 - 3 * t**8))
    k = A * E.g(x)
    l = A * k
    z = pow(k * k * l, (p + 1) // 12, p)
    sq = (z**6 - k * k * l) % p == 0
    r, a = z * z if sq else -z * z, t * k
    w = 3 * t * t * a
    f, x, U, y = (l, x, 1, -z**3 if u & 1 else z**3) if sq else (-u * l, E.X1 * U - E.ETA, U, z**3)
    return E.add(E.affine(r + 2 * w, 3 * t * (r + w) - k, 2 * a), E.affine(f * x, y, f * U))


def sixth_root_inverse_in_power(E, t, u):
    """sixth_root_almost in affine coordinates from one power."""
    p, t, U, u1 = E.p, t or 1, u * u, u or 1
    T, x, N = t * t, E.X0 + E.ETA * U, E.X1 * U - E.ETA
    F, h = 1 - 4 * E.b * T + 9 * (2 * T**2 - 3 * T**4), E.g(x)
    ap, am = x - 3 * T, N - 3 * T * U
    Mp, Mm = (4 * T * ap**3 - F) % p, (4 * T * am**3 - F * U**3) % p    # 0 where the abscissas are equal
    zp, zm, Mp, Mm = Mp == 0, Mm == 0, Mp or 1, Mm or 1
    M = Mp * Mm * u1
    FM = F * M * M
    B = FM * 2 * t * M
    k = B * h % p
    l = B * k % p
    s = pow(k * k * l, (p - 11) // 12, p)
    G = k * k * s
    z2 = (G * l)**2
    j = z2 * G
    sq = (j * j - h) % p == 0
    ik = (s * z2)**2 * k * l
    i = FM * h * (ik if sq else -ik) % p
    xi, iM = z2 * ik * i, 2 * t * i
    iu = Mp * Mm * iM
    x1 = xi + 3 * T
    y1 = 3 * t * x1 - (1 + 9 * T * T) * M * i
    x2, y2 = (x, -j if u & 1 else j) if sq else (N * iu * iu, -j * iu**3)
    d, a, other = (1, ap, Mm) if sq else (U, am, Mp)
    slope = (y2 - y1) * (a * a + d * xi * (a + d * xi)) * d * other * 4 * T * u1 * iM
    x3 = slope * slope - x1 - x2
    return None if (zp if sq else zm) else E.affine(x3, slope * (x1 - x3) - y1, 1)


def two_symbols(E, m, s):
    """The first of three candidates N / D that is an abscissa; the identity where its denominator vanishes."""
    d, n = 1 + 3 * m * m, 1 - 3 * m * m
    H = 2 * d * n * (4 * n * n - 3 * d * d) + E.b * d**4       # d^4 g(2n / d)
    plus, minus, e = s * s + H, s * s - H, 144 * m * m * s * s
    for N, D in ((2 * d * n * e + plus**2, d * d * e), (-6 * m * minus - n * plus, d * plus), (6 * m * minus - n * plus, d * plus)):
        sq, y = E.sqrt(D * N * (N * N - 3 * D * D) + E.b * D**4)
        if sq:
            break
    return E.affine(D * N, -y if s & 1 else y, D * D) if D % E.p else None


def swiftec(E, u, t, sign):
    """SwiftEC on the isogenous curve, then the isogeny; the identity where a denominator vanishes."""
    c, p = swiftec_constants(E), E.p
    value = lambda f, x: sum(a * x**i for i, a in enumerate(f))
    slope = lambda f, x: sum(i * a * x**(i - 1) for i, a in enumerate(f) if i)
    h, X0, Y0 = 3 * u * u + 4 * c.a, value(c.X, u), value(c.Y, u)
    X, Y, Z = X0 * (h - t * t) - 2 * t * h * Y0, -Y0 * (h - t * t) - 2 * t * X0, h + t * t
    if Y * Z % p == 0:
        return None
    for n, D in ((u * Z * Z + 4 * Y * Y, Z * Z), (-X - u * Y, 2 * Y), (X - u * Y, 2 * Y)):
        sq, r = E.sqrt((n**3 + c.a * n * D * D + c.b * D**3) * D)
        if sq:
            break
    x, y = E.div(n, D), E.div(-r if sign else r, D * D)
    K, M, N, dK = value(c.K, x), value(c.M, x), value(c.N, x), slope(c.K, x)
    image = x * K * K + M * K + N                                       # over K^2
    derivative = K**3 + (c.M[1] * K + c.N[1]) * K - dK * (M * K + 2 * N)      # over K^3
    return E.affine(5 * image * K, y * derivative, 125 * K**3)
