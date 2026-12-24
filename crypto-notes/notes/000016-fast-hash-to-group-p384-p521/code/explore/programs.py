"""The maps of writeup/design-space.md: plain definitions and counted straight-line programs."""
from counted import Constant


# Definitions, on integers.

def icart(E, t):
    """Icart's map at u = 3t (a = -3, p = 2 mod 3, order prime to 3); t = 0 is read as 1."""
    p = E.p
    u = 3 * (t % p or 1)
    v = (3 * E.a - u**4) * E.inv(6 * u)
    x = pow(v * v - E.b - u**6 * E.inv(27), (2 * p - 1) // 3, p) + u * u * E.inv(3)
    return E.affine(x, u * x + v, 1)


def halves(E, u, v):
    """The two points (P1, P2) that the fourth-root map adds."""
    v = v % E.p or 1
    square, z, r = E.root(E.g(E.X0 + E.ETA * u * u) * v * v % E.p)
    return E.first(square, u, z * E.inv(v)), E.second(square, z, -r if E.odd(u) else r)


def invert_total(E, P, j):
    """The preimage of P under the total branch through its source j (0 or 1), or None."""
    if P is None:
        return None
    W = E.ETA * E.inv(E.X1 - P[0]) if j else (P[0] - E.X0) * E.inv(E.ETA)
    square, u = E.sqrt(W)
    if not square:
        return None
    return next((c for c in (u, -u % E.p) if E.total(c) == P), None)


def swu(E, Z, u):
    """The simplified SWU map of RFC 9380, section 6.6.2."""
    p = E.p
    d = (Z * Z * u**4 + Z * u * u) % p
    x = -E.b * E.inv(E.a) * (1 + E.inv(d)) if d else E.b * E.inv(Z * E.a)
    if E.chi(E.g(x)) == -1:
        x = Z * u * u * x
    y = E.sqrt(E.g(x))[1]
    return E.affine(x, y if E.odd(y) == E.odd(u) else -y, 1)


def swu_z(E):
    """The constant Z by the rule of RFC 9380, appendix H.2 (small fields)."""
    p = E.p
    for c in range(1, p):
        for Z in (c, -c):
            if (E.chi(Z) == -1 and (Z + 1) % p and all((E.g(x) - Z) % p for x in range(p))
                    and E.chi(E.g(E.b * E.inv(Z * E.a))) == 1):
                return Z


def conic_abscissae(E, m, s):
    """x1, x2, x3 of the two-symbol map (a = -3), with None for a pole."""
    p = E.p
    d = (1 + 3 * m * m) % p
    if d * m * s % p == 0:
        return None, None, None
    t, y0, s = (2 - 6 * m * m) * E.inv(d), -12 * m * E.inv(d), s * E.inv(d * d)
    X, Y = (s * s - E.g(t)) * E.inv(2 * s), (s * s + E.g(t)) * E.inv(-2 * y0 * s) % p
    if Y == 0:
        return None, None, t % p
    w = X * E.inv(Y)
    return (w - t) * E.inv(2) % p, (-w - t) * E.inv(2) % p, (t + 4 * Y * Y) % p


def two_symbols_x(E, m, s):
    """The first of x3, x2, x1 that is an abscissa (None for the identity)."""
    x1, x2, x3 = conic_abscissae(E, m, s)
    return next(x for x in (x3, x2, x1) if x is None or E.chi(E.g(x)) == 1)


# Counted programs; F is a counted.Field.

def icart_radicand(F, t):
    t = F.cmov(t, 1, t.equals(0))
    T = t.sq()
    T2 = T.sq()
    return t, T, T2, 2 * t * (1 - 4 * (T * F.b) + 18 * T2 - 27 * T2.sq())


def sixth_root(F, t, u):
    t, u = F(t), F(u)
    t, T, _, A = icart_radicand(F, t)
    U = u.sq()
    x = F.X0 + U * F.ETA
    k = A * F.g(x)
    l = A * k
    c = k.sq() * l
    z = c.power((F.p + 1) // 12)
    z2 = z.sq()
    z3 = z2 * z
    sq = z3.sq().equals(c)
    r, i = F.cneg(z2, not sq), t * k
    w = 3 * (T * i)
    f = l * F.cmov(-u, 1, sq)
    return F.add((r + 2 * w, 3 * (t * (r + w)) - k, 2 * i),
                 (f * F.cmov(U * F.X1 - F.ETA, x, sq), F.cneg(z3, sq and u.odd()), f * F.cmov(U, 1, sq)))


def radicands(F, u, v):
    """Lines 1 to 3 of the fourth-root map, with q/B in place of q."""
    v = F.cmov(v, 1, v.equals(0))
    U = u.sq()
    x = F.X0 + U * F.ETA
    s = F.g(x) * v.sq()
    l = 1 - s
    L = l.sq()
    n = L + 16 * s
    k = (l - L) * F.K
    kl = k * l
    return v, U, x, s, l, n, k, kl, n.sq() * n + kl * L


def shared_halves(F, u, v, U, x, l, n, k, kl, q, sq, z, r):
    """Lines 5 to 7 with shared products, from ROOT(s, q/B) = (sq, SIGN*z, r/KAPPA)."""
    r = F.cneg(r, u.odd())
    z = z if F.SIGN == 1 else -z
    m = F.cmov(l + 4 * z, 1, sq)
    mm = m.sq()
    f = r * ((1 + F.cneg(z, not sq)) * m) * F.cmov(F.KAPPA2, F.KAPPA, sq)
    j = F.cmov(u, 1, sq) * v
    return ((F.cmov(U * F.X1 - F.ETA, x, sq) * j, z, F.cmov(U, 1, sq) * j),
            ((n * mm + F.cmov(kl, 0, sq)) * f, mm * m - F.cmov(k, 0, sq), f.sq() * f * q))


def fourth_root_shared(F, u, v):
    u, v = F(u), F(v)
    v, U, x, s, l, n, k, kl, q = radicands(F, u, v)
    sq_ = s * q
    r = (sq_ * q).power(F.E.k4 - 1) * sq_
    z = r.sq() * q
    return F.add(*shared_halves(F, u, v, U, x, l, n, k, kl, q, z.sq().equals(s), z, r))


def twelfth_root(F, t, u, v):
    t, u, v = F(t), F(u), F(v)
    t, T, T2, A = icart_radicand(F, t)
    v, U, x, s, l, n, k, kl, q = radicands(F, u, v)
    sq_ = s * q
    c = sq_ * q
    cc, AA = c.sq(), A.sq()
    D = AA.sq() * (AA * A) * cc                      # A^7 c^2
    h = (D * (A * c)).power((F.p - 23) // 24) * D    # +-1/(rho w^3)
    i = h.sq() * h * (A * cc)                        # +-1/w
    z = sq_ * i.sq()                                 # +-z
    sq = z.sq().equals(s)
    r, z = z * i, F.cneg(z, not sq)
    j = F.cneg(h * i * c, not sq)                    # 1/rho
    tj = t * j
    P1, P2 = shared_halves(F, u, v, U, x, l, n, k, kl, q, sq, z, r)
    P3 = 1 + 6 * (T * tj), 3 * t + (9 * T2 - 1) * j, 2 * tj
    return F.add(P1, P2), F.add(P3, P2)


def two_symbols(F, m, s, x_only=False):
    m, s = F(m), F(s)
    mm, ss = m.sq(), s.sq()
    d, n = 1 + 3 * mm, 1 - 3 * mm
    dn, dd = d * n, d.sq()
    H = 2 * (dn * (4 * n.sq() - 3 * dd)) + dd.sq() * F.b        # d^4 g(t)
    plus, minus, e = ss + H, ss - H, 144 * (mm * ss)
    N3, D3, D = 2 * (dn * e) + plus.sq(), dd * e, d * plus
    i, j = 6 * (m * minus), n * plus
    N1, N2 = i - j, -i - j

    def radicand(N, D, DD, bD4):                                 # D^4 g(N/D)
        DN = D * N
        return DN, DN * (N.sq() - 3 * DD) + bD4

    DD3, DD = D3.sq(), D.sq()
    bD4 = DD.sq() * F.b
    (X3, R3), (X2, R2) = radicand(N3, D3, DD3, DD3.sq() * F.b), radicand(N2, D, DD, bD4)
    third, second = R3.is_square(), R2.is_square()
    if x_only:
        return F.cmov(F.cmov(N1, N2, second), N3, third), F.cmov(D, D3, third)
    X1, R1 = radicand(N1, D, DD, bD4)
    X, R = (F.cmov(F.cmov(a, b, second), c, third) for a, b, c in ((X1, X2, X3), (R1, R2, R3)))
    Z = F.cmov(DD, DD3, third)
    y = F.cneg(R.power((F.p + 1) // 4), s.odd())
    return X, F.cmov(y, 1, Z.equals(0)), Z


def line3(F, s):
    l = 1 - s
    L = l.sq()
    n, k = L + 16 * s, (s * l) * F.K
    return l, n, k, (n.sq() * n + k * (L * l)) * F.B


def lines_4_6_7(F, s, negate):
    """ROOT and the point P2 as printed, with r negated if asked."""
    l, n, k, q = line3(F, s)
    sq_ = s * q
    r = (sq_ * q).power(F.E.k4 - 1) * sq_
    z = r.sq() * q
    sq = z.sq().equals(s)
    r = F.cneg(r, negate)
    m, k = F.cmov(l + 4 * z, 1, sq), F.cmov(k, 0, sq)
    e = F.cmov((1 - z) * F.SQRT2, 1 + z, sq) * m
    f, mm = r * e, m.sq()
    return sq, z, ((n * mm + k * l) * f, mm * m - k, ((z * e.sq()) * F.BINV) * f)


def fourth_root_printed(F, u, v):
    u, v = F(u), F(v)
    v = F.cmov(v, 1, v.equals(0))
    U = u.sq()
    x = F.X0 + U * F.ETA
    sq, z, P2 = lines_4_6_7(F, F.g(x) * v.sq(), u.odd())
    j = F.cmov(u, 1, sq)
    f = j * v
    return F.add((F.cmov(U * F.X1 - F.ETA, x, sq) * f, z, j.sq() * f), P2)


def fourth_root_forward(F, u, v):
    """The exponent (p+1)/8, with z kept as the fraction a/q."""
    u, v = F(u), F(v)
    v, U, x, s, l, n, k, _, q = radicands(F, u, v)
    sq_, qq = s * q, q.sq()
    c = s * qq
    w = c.power(F.E.k4)
    a = w.sq()
    sq = a.sq().equals(c)
    a, w = (a if F.SIGN == 1 else -a), F.cneg(w, u.odd())
    m = F.cmov(q - sq_ + 4 * a, q, sq)
    mm, kq = m.sq(), F.cmov(k, 0, sq) * qq
    f = w * F.cmov(q + s * a + 3 * (sq_ + a), q + a, sq) * F.cmov(F.KAPPA2, F.KAPPA, sq)
    j = F.cmov(u, 1, sq) * v * q
    return F.add((F.cmov(U * F.X1 - F.ETA, x, sq) * j, a, F.cmov(U, 1, sq) * j),
                 ((n * mm + kq * l) * q * f, (mm * m - kq * q) * qq, f.sq() * f))


def odd_first(F, t, v):
    """First point from the odd curve itself; no parity."""
    t, v = F(t), F(v)
    T = t.sq()
    _, n, _, q = line3(F, T)
    sq, z, P2 = lines_4_6_7(F, t * q * v.sq(), False)
    t = F.cneg(t, not sq)
    h = T + t
    f = h * v
    return F.add((n * f, F.cmov(z, 1, z.equals(0)), ((h * (1 + t)) * F.BINV) * f), P2)


def swu_first(F, u, v):
    """First point from simplified SWU with Z = -1."""
    u, v = F(u), F(v)
    T = -u.sq()
    T2 = T.sq()
    d = T2 + T
    n = (4 * (d + 1)) * F.B
    sq, z, P2 = lines_4_6_7(F, d * (n.sq() * n - d.sq() * F.b) * v.sq(), u.odd())
    f = v * (T + 1)
    return F.add((n * f * F.cmov(u, T, sq), F.cmov(z, 1, z.equals(0)), f * (T + 1) * F.cmov(u, T2, sq)), P2)


def fourth_root_affine(F, u, v):
    """Affine output from the same power; (0, 0) where a norm below vanishes."""
    E = F.E
    half_b = Constant(E.B * E.inv(2), F)
    c_plus = Constant(E.B * F.SIGN * E.inv(int(F.KAPPA)), F)
    c_minus = Constant(int(half_b) * F.SIGN * E.inv(int(F.KAPPA2)), F)
    u, v = F(u), F(v)
    v = F.cmov(v, 1, v.equals(0))
    U = u.sq()
    x, x_ = F.X0 + U * F.ETA, U * F.X1 - F.ETA
    hv = F.g(x) * v
    s = hv * v
    l = 1 - s
    l2 = l.sq()
    l3, l4 = l * l2, l2.sq()
    sl, sl2 = l - l2, l2 - l3
    s2 = s - sl
    s3 = s2 - sl + sl2
    n, k, kl = l2 + 16 * s, sl * F.K, sl2 * F.K
    q = l2 * (l4 + 48 * sl2 + 3 * (256 * s2) + kl) + 16 * (256 * s3)
    # With e = e0 + e1 z and H = h0 + h1 z, x2 - x1 = H/(j^2 z e^2); their norms do not need z.
    xs, BU, t = x * s, U * half_b, 2 * (3 * (s3 + s) + 10 * s2)
    p0, p1 = n * F.B - 2 * xs, -(x + xs)
    m0, m1 = BU * (l4 - 256 * s2 + kl) + x_ * t, 8 * (BU * n) - x_ * l2                 # h1 = l*m1
    Dp = l * (p0.sq() - s * p1.sq())
    Dm = u * (s3 + 1 + 15 * (s2 + s)) * (m0.sq() + sl2 * m1.sq())
    D1 = Dp * Dm
    D = D1.sq()
    qD = q * D
    i = s * D.sq() * qD
    rho = (i * qD).power(E.k4 - 1)
    r = rho * i
    w = r * q
    z = r * w
    sq = z.sq().equals(s)
    i = F.cneg(rho * qD.sq() * r * D1, sq == (F.SIGN == -1))                             # 1/(z D1)
    w, z = F.cneg(w, u.odd()), (z if F.SIGN == 1 else -z)
    lz = l * z
    l2z, sz = l * lz, z - lz
    e0, e1 = F.cmov(1 + 3 * s, 1, sq), F.cmov(sz + 3 * z, z, sq)
    h0, h1 = F.cmov(m0, p0, sq), F.cmov(lz, z, sq) * F.cmov(m1, p1, sq)
    e, H = e0 + e1, h0 + h1
    i = i * F.cmov(Dp, Dm, sq) * ((e0 - e1) * (h0 - h1))                                 # 1/(j z e H)
    zee = F.cmov(l * l2z - t, z + sz + 2 * s, sq)                                        # z e^2
    Y = F.cmov(l3 - 48 * sl - k + 12 * l2z - 64 * sz, 1, sq)
    y1 = F.cneg(hv * e * zee, not sq)
    slope = (w * Y * F.cmov(u * U, 1, sq) * F.cmov(c_minus, c_plus, sq) - y1) * i
    J = H * i
    zJJ = z * J.sq()
    x1 = F.cmov(x_, x, sq) * zee * zJJ
    x3 = slope.sq() - H * zJJ - 2 * x1
    return x3, slope * (x1 - x3) - y1 * (zJJ * J)


def derive(F, s, t):
    s, t = F(s), F(t)
    W = -s.sq()
    good = F.g(F.X0 + W * F.ETA).is_square()
    r, W = F.cmov(t, s, good), F.cmov(t.sq(), W, good)
    x = F.X0 + W * F.ETA
    A = F.g(x)
    y = A.power((F.p + 1) // 4)
    sq = y.sq().equals(A)
    other = not sq or (good and s.odd())
    return F.cmov(x, (W * F.X1 - F.ETA) * r, other), F.cneg(y, sq and t.odd()), F.cmov(1, W * r, other)


def total(F, t):
    t = F(t)
    W = t.sq()
    x = F.X0 + W * F.ETA
    A = F.g(x)
    y = A.power((F.p + 1) // 4)
    sq = y.sq().equals(A)
    return F.cmov((W * F.X1 - F.ETA) * t, x, sq), F.cneg(y, sq and t.odd()), F.cmov(W * t, 1, sq)


def total_twice(F, u, v):
    return F.add(total(F, u), total(F, v))
