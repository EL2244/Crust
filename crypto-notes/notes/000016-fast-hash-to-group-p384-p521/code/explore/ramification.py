"""Symbolic identities behind writeup/proofs.md, section 3 (ramification and collisions).

Abscissas are scaled by B: x = B*xi, so that g(x) = B^3*(xi^3 + K*xi - 4K).
"""
import random

from sympy import cancel, diff, expand, factor, fraction, rem, resultant, symbols, together

from curves import P256, P384, P521, small_curves

z, mu, K, t, U, U2, d = symbols("z mu K t U U2 d")


def check(name, expression):
    assert cancel(together(expression)) == 0, name
    print("ok ", name)


def cubic(xi):
    return xi**3 + K * xi - 4 * K


def q(s):                                    # q/B
    return ((1 - s) ** 2 + 16 * s) ** 3 + K * s * (1 - s) ** 4


# The square branch.
xi_plus = (z**4 + 14 * z**2 + 1) / (z * (1 + z) ** 2)
check("xi+ - 4 = (1-z)^4 / (z(1+z)^2)", xi_plus - 4 - (1 - z) ** 4 / (z * (1 + z) ** 2))
check("xi+ + 12 = (z^2+6z+1)^2 / (z(1+z)^2)", xi_plus + 12 - (z * z + 6 * z + 1) ** 2 / (z * (1 + z) ** 2))
check("cubic(xi+) = z q(z^2) / (z^2 (1+z)^3)^2", cubic(xi_plus) - z * q(z * z) / (z * z * (1 + z) ** 3) ** 2)
check("cubic(4) = 64, cubic(-12) = -16(K+108)", (cubic(4) - 64) ** 2 + (cubic(-12) + 16 * (K + 108)) ** 2)
xi_U = (U * U + 12) / (U + 2)
check("xi+ = (U^2+12)/(U+2), U = z + 1/z", xi_plus - xi_U.subs(U, z + 1 / z))
check("xi+(U) - xi+(U') factors", xi_U - xi_U.subs(U, U2)
      - (U - U2) * ((U + 2) * (U2 + 2) - 16) / ((U + 2) * (U2 + 2)))
z_of_t = (t - 1) / (t + 1)
check("U + 2 = 4t^2/(t^2-1), z = (t-1)/(t+1)", z_of_t + 1 / z_of_t + 2 - 4 * t * t / (t * t - 1))
check("(t+1)^12 q(z^2) = 256(16(d+1)^3 + K d^2), d = t^4 - t^2",
      (t + 1) ** 12 * q(z_of_t**2) - (256 * (16 * (d + 1) ** 3 + K * d * d)).subs(d, t**4 - t * t))

# The other branch.
s, l, m = -z * z, 1 + z * z, z * z + 4 * z + 1
xi_minus = ((l * l + 16 * s) * m * m + K * s * l * l) / (2 * z * (1 - z) ** 2 * m * m)
top, bottom = 16 * (mu + 1) * (mu - 1) ** 3 + K * mu * mu, 4 * mu * (mu + 2) * (mu - 1) ** 2
xi_mu, Y = top / bottom, 16 * (1 - mu) ** 3 + K * mu * mu
check("xi- in mu = -4z/(1+z^2)", xi_minus - xi_mu.subs(mu, -4 * z / l))
check("16(m^3 - K s l) = l^3 Y(mu)", 16 * (m**3 - K * s * l) - l**3 * Y.subs(mu, -4 * z / l))
check("cubic(xi-) = z q(-z^2) (m^3 - K s l)^2 / (8 z^4 (1-z)^6 m^6)",
      cubic(xi_minus) - z * q(s) * (m**3 - K * s * l) ** 2 / (8 * z**4 * (1 - z) ** 6 * m**6))
check("d xi/d mu = -(mu^2+mu+1) Y / (2 mu^2 (mu+2)^2 (mu-1)^3)",
      diff(xi_mu, mu) + (mu * mu + mu + 1) * Y / (2 * mu**2 * (mu + 2) ** 2 * (mu - 1) ** 3))
print("    numerator and Y at mu = 0, 1, -2:",
      [(factor(top.subs(mu, c)), factor(Y.subs(mu, c))) for c in (0, 1, -2)])
check("xi(2) = (K+12)/8", xi_mu.subs(mu, 2) - (K + 12) / 8)
check("xi(w) = -K(1-w)/36 - 4w^2 for w^2+w+1 = 0",
      rem(expand(top + (K * (1 - mu) / 36 + 4 * mu * mu) * bottom), mu * mu + mu + 1, mu))
check("xi(2) = xi(w) or xi(w^2) only if 7(K^2+432) = 0",
      resultant(expand(9 * (K + 12) + 2 * K * (1 - mu) + 288 * mu * mu), mu * mu + mu + 1, mu) - 147 * (K * K + 432))
check("K = -144: 8 - xi = 4(mu^2+mu+1)^2 / (mu(mu+2)(mu-1)^2)",
      8 - xi_mu.subs(K, -144) - 4 * (mu * mu + mu + 1) ** 2 / (mu * (mu + 2) * (mu - 1) ** 2))
check("s^6 q(1/s) = q(s)", t**6 * q(1 / t) - q(t))

# The closed forms are lines 6 and 7 of the map, for p = 7 and p = 3 mod 8.
rng = random.Random(16)
ratio = {True: fraction(xi_plus), False: fraction(xi_minus)}
for E in [P256, P384, P521, *small_curves([1019, 1031, 1039, 1051], rng, a=None, prime_order=False)]:
    p = E.p
    for _ in range(40):
        square, z0, r = E.root(rng.randrange(2, p - 1))
        zz = z0 if square or p % 8 == 7 else -z0
        num, den = (int(f.subs({z: zz, K: E.K})) % p for f in ratio[square])
        w = E.q(z0 * z0 if square else -z0 * z0) * r
        if square:
            y = E.B * w * E.inv(z0**2 * (1 + z0) ** 3)
        else:
            m0 = zz * zz + 4 * zz + 1
            y = E.B * w * (m0**3 + E.K * zz * zz * (1 + zz * zz)) * E.inv(z0**2 * (E.SQRT2 * (1 - zz) * m0) ** 3)
        assert E.second(square, z0, r) == (E.B * num * E.inv(den) % p, y % p)
    print("ok  closed forms on", E.name, " p mod 16 =", p % 16)
