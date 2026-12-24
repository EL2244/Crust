"""The tables of constants and the round counts of the paper, from the formulas of its lemmas.

Each computed value is printed beside the rounded one in the paper, and the program stops if the rounding
goes the wrong way. Words have q = 2^b values, and a column has a words.
"""
from math import ceil, e, inf, log, log2, sqrt


def at_most(name, value, printed):
    print(f"  {name:<14}{value:12.6f} <= {printed}")
    assert value <= printed


def at_least(name, value, printed):
    print(f"  {name:<14}{value:12.6f} >= {printed}")
    assert value >= printed


def phi(alpha, c):
    """Lemma "Two projections", part (e)."""
    y = c * (1 - alpha**2) / 2
    return y + sqrt(alpha**2 + y**2)


def eta_squared(beta, l1, l2):
    """Lemma "Affine group and an alternating group"."""
    q = 2**beta
    zeta = 3 / q + (2 ** (-l1 / 2) + sqrt(3 * (1 - 2**-l1) / (q * (2**l2 - 1)))) ** 2
    return zeta + (1 - zeta) / (q - 3)


def nu(a, b):
    """Lemma "Input and output columns"."""
    q = 2**b
    return 1 - (1 - (3 if a % 2 else 2) / sqrt(q)) * (1 - 1.5 / q)


def rounds_per_halving(kappa):
    """Proposition "Number of rounds", part (d)."""
    return 4 * log(2) / log(1 + kappa / 2)


def theta(b, t=inf):
    """Lemma "One word"."""
    q = 2**b
    theta0 = sqrt(1 / q + (1 - 1 / q) / sqrt(sqrt(q) - 1))
    return min(1 / sqrt(q) + t / q, theta0)


# A column with any S-box

def eta0_squared(a, b):
    return eta_squared(b, b // 2, b // 2) if a == 2 else eta_squared(b, b, b)


def mu_k(b, monotone):
    """Lemma "Bound on mu", part (a). The monotone bounds hold for all larger b as well."""
    q, w = 2**b, b // 2
    if monotone:
        omega = 1 / (sqrt(q) - 1), sqrt(2 * q) / (q - 1), 1 / sqrt(q)
    else:
        omega = 1 / (2 ** (b - w) - 1), 2 ** (b - w) / (q - 1), (2**w - 1) / (q - 1)
    return sqrt(1 - (1 - 4 / q - 1 / sqrt(q)) * (1 - omega[0]) * (1 - omega[1]) * (1 - omega[2]) / 2)


def mu_field_linear(a, b):
    """Lemma "Bound on mu", part (b)."""
    q = 2**b
    eps_squared = sqrt(3 * q**3) / (q - 1) ** 2
    eta1_squared = 2 / ((q - 1) * (1 - 1 / sqrt(q)))
    return sqrt(1 - (1 - eps_squared) * (1 - 2 * eta1_squared) * (1 - eta0_squared(a, b)))


def c_any(one_minus_mu, a, b):
    return 8 * log(2) / (one_minus_mu * (1 - nu(a, b))) + 2 * log(2)


def any_sbox():
    print("General S-boxes")
    at_most("eta^2(4;2,2)", eta_squared(4, 2, 2), 0.7239)
    for b, printed in (4, 0.778), (5, 0.693), (8, 0.511):
        at_most(f"theta0, b={b}", theta(b), printed)
    for b, monotone, gap, c in (4, False, 0.0501, 890), (5, True, 0.087, 890), (10, True, 0.2465, 27):
        at_least(f"1-mu_K, b={b}", 1 - mu_k(b, monotone), gap)
        for a in 2, 3:
            at_most(f"c, a={a}", c_any(gap * (1 - eta0_squared(a, b)), a, b), c)
    for a, b, x, y in (2, 4, 0.2761, 0.4531), (3, 4, 0.6315, 0.2265), (2, 10, 0.9614, 0.9361), (3, 10, 0.9950, 0.9049):
        print(f"General S-boxes, a={a}, b={b}")
        at_least("1-eta0^2", 1 - eta0_squared(a, b), x)
        at_least("1-nu", 1 - nu(a, b), y)
    print("General S-boxes, matrices over the field, b=10")
    for a, printed in (2, 0.3073), (3, 0.2506):
        at_most(f"mu, a={a}", mu_field_linear(a, 10), printed)
        at_most("c", c_any(1 - printed, a, 10), 10)


# A column with inversion followed by an affine map

def row(a, b, t, printed, every_a=False):
    """One row of the table in the proof. Each entry is computed from the rounded entries before it."""
    q = 2**b
    print(f"Inversion and an affine map, a{'>=' if every_a else '='}{a}, b={b}, t<={t}")
    th, omega, s2, mu2, lam, n, *last = printed
    p1 = min((2 * t - 2) / q, 1 / 2 + 1 / (2 * q))
    if a == 2:
        s0 = (1 + sqrt(6) * q**0.75) / (q + 1)
        omega_squared = (1 + sqrt(p1 + 2 / (q - 1))) / 2
    else:
        s0 = (4 + 2 * sqrt(3 / q)) / (q - 1)
        omega_squared = q ** (a / 2) / ((q - 1) ** (a - 1) - 1) + sqrt(p1 + 6 / (q - 2))
    at_most("theta", theta(b, t), th)
    at_most("omega", sqrt(omega_squared), omega)
    at_most("s2", s0 * (e if every_a else (1 - 1 / q) ** -a), s2)
    at_most("mu2", omega + s2 / omega, mu2)
    at_most("Lambda", phi(th, mu2), lam)
    at_most("nu", nu(a, b), n)
    if last:
        at_least("kappa", (1 - n) * (1 - lam**2), last[0])
        at_most("c", rounds_per_halving(last[0]), last[1])


def inversion():
    row(3, 10, inf, (0.4248, 0.8620, 0.0110, 0.8748, 0.9144, 0.0951, 0.1482, 39), every_a=True)
    row(2, 24, inf, (0.1251, 0.9239, 0.0383, 0.9654, 0.9665, 0.0005, 0.0658, 86))
    row(4, 8, inf, (0.5110, 0.8538, 0.0168, 0.8735, 0.9271, 0.1302, 0.1221, 47))
    row(4, 8, 16, (0.1250, 0.6158, 0.0168, 0.6431, 0.6569, 0.1302, 0.4944, 13))
    row(4, 8, 4, (0.0782, 0.4700, 0.0168, 0.5058, 0.5146, 0.1302))
    at_most("rho", sqrt(0.1302**2 + 2 * 0.5146**2), 0.7394)
    at_most("c", 3 / -log2(0.7394), 7)


def aes():
    print("AES, from the spectral gap of its S-box")
    at_most("mu", mu_field_linear(4, 8), 0.3767)
    at_most("c/gamma", c_any(1 - 0.3767, 4, 8) / (1 - (1 - 4 / 256) ** 2), 375)
    print("AES, three inputs")
    at_most("Lambda", phi(theta(8, 3), 0.3767), 0.3888)
    at_most("rho", sqrt(0.1302**2 + 2 * 0.3888**2), 0.5651)
    print("AES, rounds for relative error 2^-128")
    print("  t = 3:  ", 3 * ceil(128 * 3 / -log2(0.5651)))
    print("  t = 4:  ", 3 + 7 * 128 * 4)
    print("  t = 16: ", 3 + 13 * 128 * 16)
    print(f"  every t: {47 * 128} t + 3")


if __name__ == "__main__":
    any_sbox()
    inversion()
    aes()
