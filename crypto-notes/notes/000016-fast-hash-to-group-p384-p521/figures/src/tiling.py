"""The tiling: the two kinds of arrow x -> x', the four kinds of orbit, and the two sources of a point."""
from draw import *
from curves import Curve

# The statements of the picture on two small curves of odd order; small-curve.py counts the inputs.
for p, b in ((47, 22), (31, 15)):
    E = Curve("toy", p, b, None)
    good = lambda W: E.is_square(E.g(E.X0 + E.ETA * W))
    step = lambda W: (1 - E.div(1, W)) % p
    N = 1 + 2 * sum(map(good, range(p)))
    for W in range(2, p):
        assert E.g(E.X1 - E.div(E.ETA, W)) == E.div(-E.g(E.X0 + E.ETA * W), W**3)
        assert (good(W) != good(step(W))) == E.is_square(W)
        assert step(step(step(W))) == W and W * step(W) * step(step(W)) % p == p - 1
    assert sum(step(W) == W for W in range(2, p)) == (2 if p % 3 == 1 else 0)
    assert sum(not good(-u * u) for u in range(p)) == (p - 1) // 2 + p + 1 - N

s = SVG(540, 0, "Each value W gives an arrow from x to x prime. If W is minus a square (blue), both ends are on the curve or "
        "neither is; if W is a square (orange), exactly one is. The arrows close up in triangles of four kinds: three blue "
        "arrows with all corners on the curve or none, or one blue and two orange arrows with two corners on the curve or one. "
        "Every point lies on two arrows; a blue arrow brings (p plus or minus 1)/2 inputs and an orange one (p - 1)/2 + tau. "
        "The orbit of W = 0 is special, and on P-521 two arrows are loops.")
y = s.title("How two branches tile the curve",
            "Each $W ≠ 0$ is an arrow from $x = x_0 + ηW$ to $x′ = x_1 − η/W$, and\n"
            "$g(x′) = −g(x)/W^3$. Filled: an abscissa of the curve $y^2 = g(x)$.")

# The two kinds of arrow and what DERIVE does with them.
y += 20
for x, colour, wash, head, rows in (
        (24, BLUE, P["blueWash"], '$W = −s^2$: both or neither', ((1, 1, "good: $s$ picks one"), (0, 0, "not good: use $t$"))),
        (278, ORANGE, P["orangeWash"], '$W = t^2$: exactly one', ((1, 0, "return $x$"), (0, 1, "return $x′$")))):
    s.rect(x, y, 238, 112, fill=wash, r=8)
    s.rich(x + 14, y + 26, head, size=16, bold=True, color=colour)
    for i, (tail, tip, text) in enumerate(rows):
        a, b = (x + 24, y + 54 + 34 * i), (x + 84, y + 54 + 34 * i)
        arrow(s, a, b, colour, gap=13)
        abscissa(s, a, tail)
        abscissa(s, b, tip)
        s.rich(x + 104, a[1] + 5, text, size=15)

# The map has order 3, and the three values of W in an orbit multiply to -1: one or three of them are non-squares.
y += 112 + 36
s.text(24, y, "The arrows close up in threes", size=17, bold=True)
s.rich(24, y + 23, "The three values of $W$ multiply to $−1$, so one or three are blue.", size=15.5, color=SUB)
y += 52
for i, on in enumerate(((1, 1, 1), (1, 0, 1), (0, 1, 0), (0, 0, 0))):
    c = corners(24 + 61 + 123 * i, y, 76)
    for k in range(3):
        arrow(s, c[k], c[(k + 1) % 3], BLUE if on[k] == on[(k + 1) % 3] else ORANGE, gap=13)
    for k in range(3):
        abscissa(s, c[k], on[k])

# A point has one incoming and one outgoing arrow.
y += 66 + 50
s.text(24, y, "Every point lies on two arrows", size=17, bold=True)
s.rich(24, y + 23, "Each arrow brings it about $p/2$ of the $p^2$ inputs $(s, t)$.", size=15.5, color=SUB)
y += 62
count = {BLUE: "(p ± 1)/2", ORANGE: "(p − 1)/2 + τ"}
s.rich(104, y - 6, "as $x′$", size=14.5, color=SUB, anchor="middle")
s.rich(184, y - 6, "as $x$", size=14.5, color=SUB, anchor="middle")
s.text(268, y - 6, "inputs per point", size=14.5, color=SUB)
y += 16
for i, (left, right) in enumerate(((BLUE, BLUE), (BLUE, ORANGE), (ORANGE, BLUE), (ORANGE, ORANGE))):
    a, b, c = (64, y + 32 * i), (144, y + 32 * i), (224, y + 32 * i)
    arrow(s, a, b, left, gap=13)
    arrow(s, b, c, right, gap=13)
    for at, on, r in ((a, left == BLUE, 6), (b, True, 10), (c, right == BLUE, 6)):
        abscissa(s, at, on, r)
    s.math(268, b[1] + 6, "{%s|%s}  +  {%s|%s}" % (left, count[left], right, count[right]), size=17)
y += 32 * 3 + 40
y = s.rich(24, y, "Blue: $s$ is determined and $t$ is any value of one parity.\n"
           "Orange: $t$ is determined and $s$ is any value that is not good;\n"
           "there are $(p − 1)/2 + τ$ of them, with $τ$ the trace of the curve.\n"
           "Special orbits: that of $W = 0$, and on P-521 two loops.", size=15.5, color=SUB, lh=1.35)
s.h = int(y + 22)
save(s, "tiling")
