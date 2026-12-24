"""The fourth-root map: one power gives a point on each of two curves, and both cover E."""
from collections import Counter
from draw import *
from curves import Curve
from fourth_root import constants, root, second, summands

# The equations and maps of the picture on a small curve, and the degrees as its largest fibres.
p = 1039
E = next(Curve("toy", p, b, None) for b in range(1, p) if all((x**3 - 3 * x + b) % p for x in range(p)))   # odd order
B, K = constants(E).B, constants(E).K
q = lambda s: B * (((1 - s)**2 + 16 * s)**3 + K * s * (1 - s)**4) % p
fibres = {(curve, sq): Counter() for curve in (1, 2) for sq in (True, False)}
for u in range(1, p):
    x = (E.X0 + E.ETA * u * u) % p
    for v in (1, p - 1):
        sq, z, _ = root(E, E.g(x), q(E.g(x)))
        y = E.div(z, v)
        P1 = (x, y) if sq else ((E.X1 - E.div(E.ETA, u * u)) % p, E.div(y, u**3))
        assert y * y % p == (E.g(x) if sq else -E.g(x) % p) and P1 == summands(E, u, v)[0]
        fibres[1, sq][P1] += 1
for t in range(1, p):
    sq, z, r = root(E, t, q(t))
    assert (q(t) * r)**2 % p == z * q(z * z if sq else -z * z) % p
    fibres[2, sq].update([second(E, t)[2], E.neg(second(E, t)[2])])
degree = {k: max(v.values()) for k, v in fibres.items()}
assert list(degree.values()) == [2, 2, 4, 8]


def surface(s, x, y, w, h, holes, colour, wash):
    """A closed surface drawn as an oval, with holes[i] handles in row i."""
    s.rect(x - w / 2, y - h / 2, w, h, fill=wash, stroke=colour, sw=2, r=h / 2)
    for i, n in enumerate(holes):
        for j in range(n):
            cx, cy = x + 34 * (j - (n - 1) / 2), y + 22 * (i - (len(holes) - 1) / 2) - 2
            s.path(f"M{cx - 8},{cy + 2.6} Q{cx},{cy - 5} {cx + 8},{cy + 2.6} Q{cx},{cy + 7.4} {cx - 8},{cy + 2.6}",
                   color=colour, w=1.4, fill="white")
            s.path(f"M{cx - 12},{cy} Q{cx},{cy + 10} {cx + 12},{cy}", color=colour, w=1.8)


s = SVG(540, 0, "From the input (u, v) one power gives z and w with z squared equal to plus or minus s and w squared equal to "
        "z q(s). Then (u, z/v) lies on a curve of genus 2 and (z, w) on a curve of genus 6. If s is a square they cover the "
        "elliptic curve E with degrees 2 and 4, and otherwise their quadratic and quartic twists cover E with degrees 2 and 8. "
        "The output is the sum of the two images, P1 + P2.")
y = s.title("The geometry of the fourth-root map",
            "One power gives a point on each of two curves. Both cover $E$,\nand the output is the sum of the two images.")
left, mid, right = 90, 265, 446

y += 38
s.rich(mid, y, "$x = x_0 + ηu^2,   s = g(x)·v^2$", size=16, anchor="middle")
arrow(s, (mid, y + 9), (mid, y + 32), SUB, w=1.6, head=7)
s.rect(mid - 96, y + 34, 192, 58, fill=P["g1"], r=8)
s.text(mid, y + 57, "one power", size=15.5, bold=True, color="white", anchor="middle")
s.math(mid, y + 80, "z^2 = ±s,   w^2 = z·q(s)", size=17, color="#ffffff", anchor="middle")
for x, side, colour, point in ((left, -1, ORANGE, "(u, y),  y = z/v"), (right, 1, GREEN, "(z, w)")):
    s.path(f"M{mid + side * 99},{y + 74} H{x - side * 12} Q{x},{y + 74} {x},{y + 86} V{y + 110}", color=colour, w=2.4)
    arrow(s, (x, y + 108), (x, y + 130), colour)
    s.math(mid + side * 168, y + 63, point, size=16.5, color=colour, anchor="middle")

y += 168
rows = (("$s$ is a square", "y^2 = g(x_0 + ηu^2)", "$(x, y)$", "w^2 = z·q(z^2)", True, "simplified\nSWU"),
        ("$s$ is not a square", "y^2 = −g(x_0 + ηu^2)", "$(x′, y/u^3)$", "w^2 = z·q(−z^2)", False, "its trace\nfrom $F_p(i)$"))
for i, (case, curve1, map1, curve2, sq, map2) in enumerate(rows):
    c = y + 196 * i
    s.rich(mid, c - 42, case, size=16, bold=True, anchor="middle")
    surface(s, left, c, 104, 62, (2,), ORANGE, P["orangeWash"])
    surface(s, right, c, 136, 66, (3, 3), GREEN, P["greenWash"])
    surface(s, mid, c, 56, 46, (1,), INK, P["wash"])
    s.math(left, c + 55, curve1, size=16, anchor="middle")
    s.math(right, c + 55, curve2, size=16, anchor="middle")
    s.math(mid, c + 46, "E", size=17, anchor="middle")
    s.math(mid, c + 72, "{%s|P_1} + {%s|P_2}" % (ORANGE, GREEN), size=17, anchor="middle", bold=True)
    for a, b, colour, d, text in ((left + 57, mid - 33, ORANGE, degree[1, sq], map1), (right - 73, mid + 33, GREEN, degree[2, sq], map2)):
        arrow(s, (a, c), (b, c), colour)
        s.text((a + b) / 2, c - 10, f"degree {d}", size=14.5, color=colour, bold=True, anchor="middle")
        s.rich((a + b) / 2, c + 21, text, size=14, color=SUB, anchor="middle", lh=1.2)
for x, side, colour, text in ((left, 1, ORANGE, "quadratic twist\n$y ↦ iy$"),
                              (right, -1, GREEN, "quartic twist\n$(z, w) ↦ (iz, √i·w)$")):
    arrow(s, (x, y + 76), (x, y + 66), colour, w=1.8)
    arrow(s, (x, y + 78), (x, y + 158), colour, w=1.8, dash="2 4")
    s.rich(x + side * 12, y + 110, text, size=14.5, color=SUB, anchor="start" if side > 0 else "end")

y += 196 + 92
s.rule(y)
for x, anchor, colour, head, text in ((24, "start", ORANGE, "genus 2: the total branch", "Weil's bound on character sums"),
                                      (516, "end", GREEN, "genus 6: an odd radicand", "Parseval: few collisions")):
    s.text(x, y + 26, head, size=15.5, bold=True, color=colour, anchor=anchor)
    s.text(x, y + 47, text, size=14.5, color=SUB, anchor=anchor)
y = s.rich(24, y + 78, "In each case $(u, v)$ amounts to a point of the first curve and an\nindependent $z$, so character sums over the output factor.\n"
           "$E$: $y^2 = g(x)$;  $x′ = x_1 − η/u^2$;  $q$ has degree 6;  $i^2 = −1$;\n"
           "the parity of $u$ sets the sign of $w$.",
           size=15.5, color=SUB, lh=1.35)
s.h = int(y + 22)
save(s, "fourth-root")
