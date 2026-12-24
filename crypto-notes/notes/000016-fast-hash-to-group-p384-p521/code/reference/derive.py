"""DERIVE, its equivalent forms and its inverse. The forms take the mixed pair (s, t)."""


def mix(E, h0, h1):
    s = (h0 + h1) % E.p
    return s, (s + h1) % E.p


def unmix(E, s, t):
    h1 = (t - s) % E.p
    return (s - h1) % E.p, h1


def derive(E, data, form=None):
    return (form or form_b)(E, *mix(E, *E.elements(data)))


def finish(E, s, t, good, r, W, x, sq, y):
    """Lines 4 and 5."""
    if sq and t & 1:
        y = -y
    other = not sq or (good and s & 1)
    return E.affine((E.X1 * W - E.ETA) * r, y, W * r) if other else E.affine(x, y, 1)


def form_a(E, s, t):
    """Two roots."""
    xs, xt = E.X0 - E.ETA * s * s, E.X0 + E.ETA * t * t
    (good, ys), (sq, yt) = E.sqrt(E.g(xs)), E.sqrt(E.g(xt))
    if good:
        return finish(E, s, t, good, s, -s * s, xs, True, ys)
    return finish(E, s, t, good, t, t * t, xt, sq, yt)


def form_b(E, s, t):
    """Symbol and root: DERIVE as written."""
    good = E.is_square(E.g(E.X0 - E.ETA * s * s))
    r, W = (s, -s * s) if good else (t, t * t)
    x = E.X0 + E.ETA * W
    return finish(E, s, t, good, r, W, x, *E.sqrt(E.g(x)))


def root_and_inverse(E, r, W):
    """For W = +-r^2: x, the results sq and y of SQRT(g(x)), and 1 / r^2 if r is not 0, from one power."""
    x = E.X0 + E.ETA * W
    A, D = E.g(x), r * r or 1
    G = pow(A * D * D, (E.p - 3) // 4, E.p)
    y = A * D * G
    i = y * G
    sq = i * D % E.p == 1
    return x, sq, y, i if sq else -i


def finish_affine(E, s, t, good, r, x, sq, y, i):
    j = -i if good else i                             # 1 / W
    y = -y if sq and t & 1 else y
    other = not sq or (good and s & 1)
    return E.affine(E.X1 - E.ETA * j, y * j * i * r, 1) if other else E.affine(x, y, 1)


def form_c(E, s, t):
    """Symbol and root, with affine output from the same power."""
    good = E.is_square(E.g(E.X0 - E.ETA * s * s))
    r, W = (s, -s * s) if good else (t, t * t)
    return finish_affine(E, s, t, good, r, *root_and_inverse(E, r, W))


def form_ac(E, s, t):
    """Two roots, with affine output from the same powers."""
    first, second = root_and_inverse(E, s, -s * s), root_and_inverse(E, t, t * t)
    good = first[1]
    return finish_affine(E, s, t, good, *((s, *first) if good else (t, *second)))


def form_c_gcd(E, s, t):
    """Affine output; the symbol and the inverse are those of one element."""
    s1, t1 = s or 1, t or 1
    F = E.g(E.X0 - E.ETA * s * s) * s1 * t1
    D = F * s1 * t1
    good = E.is_square(D)
    i = E.div(F * (t1 if good else s1), D)            # 1 / r, if r is not 0
    x = E.X0 + E.ETA * (-s * s if good else t * t)
    sq, y = E.sqrt(E.g(x))
    y = -y if sq and t & 1 else y
    j = -i * i if good else i * i
    other = not sq or (good and s & 1)
    return E.affine(E.X1 - E.ETA * j, y * j * i, 1) if other else E.affine(x, y, 1)


def form_d(E, s, t):
    """The abscissa alone, from two symbols."""
    good = E.is_square(E.g(E.X0 - E.ETA * s * s))
    sq = E.is_square(E.g(E.X0 + E.ETA * t * t))
    W = -s * s if good else t * t
    other = s & 1 if good else not sq
    return E.div(E.X1 * W - E.ETA, W) if other else (E.X0 + E.ETA * W) % E.p


def attempt(E, P, c, z):
    """TRY: the pair (s, t) for the bit c and the field element z, or None."""
    p, (x, y) = E.p, P
    W = E.div(E.ETA, E.X1 - x) if c else E.div(x - E.X0, E.ETA)
    sq, r = E.sqrt(W)
    if sq and W:
        keep = E.is_square(y) if c else r & 1 != E.is_square(y)
        return None if E.is_square(E.g(E.X0 - E.ETA * z * z)) else (z, r if keep else p - r)
    s = r if r & 1 == c else p - r
    return (s, z) if z & 1 != E.is_square(y * W * s if c else y) else None


def pad(E, elements, rng):
    """The elements as bytes, with random bits above the length of p."""
    bits = E.p.bit_length()
    return b"".join(E.bytes(a | rng.getrandbits(8 * E.L - bits) << bits) for a in elements)


def invert(E, P, k, rng):
    """Bytes that DERIVE maps to P, or None if P is the identity or k tries fail."""
    for _ in range(k if P else 0):
        if pair := attempt(E, P, rng.getrandbits(1), rng.randrange(E.p)):
            return pad(E, unmix(E, *pair), rng)
