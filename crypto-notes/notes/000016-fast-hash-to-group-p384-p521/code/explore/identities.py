"""The polynomial identities of writeup/proofs.md, sections 1.1 and 2.1 to 2.2, checked symbolically."""
from sympy import I, cancel, discriminant, expand, factor, im, re, symbols, together


def zero(name, expression):
    assert cancel(together(expression)) == 0, name
    print("holds:", name)


# Section 1.1. Every curve with a square discriminant, in terms of x0 and eta.
x0, eta, W, lam = symbols("x0 eta W lam")
a = -3 * (x0**2 + x0 * eta + eta**2)
b = (x0**2 + x0 * eta + eta**2) * (2 * x0 + eta)
g = lambda x: x**3 + a * x + b
c = lambda W: W**3 - lam * W**2 + (lam - 3) * W + 1
zero("eta^2 = (-4a^3 - 27b^2)/(9a^2)", eta**2 - (-4 * a**3 - 27 * b**2) / (9 * a**2))
zero("x0 = -3b/(2a) - eta/2", x0 + 3 * b / (2 * a) + eta / 2)
zero("g(x0 + eta W) = eta^3 c(W)", g(x0 + eta * W) - eta**3 * c(W).subs(lam, -3 * x0 / eta))
zero("c(1 - 1/W) = -c(W)/W^3", c(1 - 1 / W) + c(W) / W**3)
zero("disc c = (lam^2 - 3 lam + 9)^2", discriminant(c(W), W) - (lam**2 - 3 * lam + 9) ** 2)
f = lambda W: W * (1 - W) * c(W)
zero("W(1-W)c(W) is invariant up to W^6", f(1 - 1 / W) - f(W) / W**6)

# Section 2.1. The radicand, with a = K B^2 and b = -4 K B^3.
B, K, s, u = symbols("B K s u")
z = symbols("z", real=True)
g = lambda x: x**3 + K * B**2 * x - 4 * K * B**3
q = lambda s: B * (((1 - s) ** 2 + 16 * s) ** 3 + K * s * (1 - s) ** 4)
zero("64 B^2 q = l^6 g(4Bn/l^2)",
     64 * B**2 * q(s) - (1 - s) ** 6 * g(4 * B * ((1 - s) ** 2 + 16 * s) / (1 - s) ** 2))
zero("g(-12B) = -16 B^3 (K + 108)", g(-12 * B) + 16 * B**3 * (K + 108))
zero("4a^3 + 27b^2 = 4 K^2 B^6 (K + 108)",
     4 * (K * B**2) ** 3 + 27 * (4 * K * B**3) ** 2 - 4 * K**2 * B**6 * (K + 108))
print("disc q/B =", factor(discriminant(expand(q(s) / B), s)))

# Section 2.2. The square branch: x = B*xp, y = B*w*yp on w^2 = z q(z^2).
xp = lambda z: (z**4 + 14 * z**2 + 1) / (z * (1 + z) ** 2)
yp = lambda z: 1 / (z**2 * (1 + z) ** 3)
zero("F+ lies on E", B**2 * z * q(z**2) * yp(z) ** 2 - g(B * xp(z)))
swu = lambda u: 4 * (1 + 1 / (u**4 - u**2))
zero("x(F+) is the first simplified SWU abscissa at (1+z)/(1-z)", xp(z) - swu((1 + z) / (1 - z)))
zero("z -> -z gives the second abscissa", xp(-z) + (u**2 * swu(u)).subs(u, (1 + z) / (1 - z)))

# The other branch. Q = F+(iz, zeta w), zeta = (1 + i)/sqrt2; lengths in units of B and B*w/sqrt2.
l, m, mbar = 1 + z**2, z**2 + 4 * z + 1, z**2 - 4 * z + 1
n, k = m * mbar, -K * z**2 * l
xq = -I * n * (1 - I * z) ** 2 / (z * l**2)
yq = -(1 + I) * (1 - I * z) ** 3 / (z**2 * l**3)
zero("x(Q)", xq - xp(I * z))
zero("y(Q)", yq - (1 + I) * yp(I * z))
slope = cancel(im(expand(yq * z**2 * l**3)) / im(expand(xq * z * l**2)) / (z * l))
zero("slope = w/(z l e)", slope - 1 / (z * l * m * (1 - z)))
zero("the chord meets y = 0 at B m/z",
     re(expand(xq * z * l**2)) / (z * l**2) - re(expand(yq * z**2 * l**3)) / (z**2 * l**3) / slope - m / z)
D = 2 * z * (1 - z) ** 2 * m**2
xm = (n * m**2 + k * l) / D
zero("x(F-)", slope**2 * z * q(-z**2) / (2 * B) + 4 * n / l**2 - xm)
zero("y(F-)", slope * (m / z - xm) - (m**3 - k) / (2 * z**2 * (1 - z) ** 3 * m**3))
X = n * m**2 + k * l
zero("F- lies on E", (m**3 - k) ** 2 * (n**3 + k * l**3) - (X**3 + K * X * D**2 - 4 * K * D**3))
