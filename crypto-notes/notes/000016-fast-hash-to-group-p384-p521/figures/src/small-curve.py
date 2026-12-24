"""DERIVE on a whole curve over F_47: the orbits on the x-line, and every point's preimages by source."""
from collections import Counter
from draw import *
from curves import Curve
from derive import form_b

p, b = 47, 22
G = Curve("toy", p, b, None)
on = lambda x: x is not None and G.is_square(G.g(x))
points = [(x, y) for x in range(p) for y in range(p) if (y * y - G.g(x)) % p == 0]
N = len(points) + 1
tau = p + 1 - N

# All p^2 inputs through the reference code, sorted by the arrow that they use: its colour and the end that is returned.
hits = Counter()
for S in range(p):
    for T in range(p):
        good = on(G.X0 - G.ETA * S * S)
        x = (G.X0 + G.ETA * (-S * S if good else T * T)) % p
        Q = form_b(G, S, T)
        hits[Q, "x" if Q[0] == x else "x'", BLUE if good else ORANGE] += 1
sources = {Q: [(c, hits[Q, end, c]) for end in ("x", "x'") for c in (BLUE, ORANGE) if hits[Q, end, c]] for Q in points}
total = {Q: sum(n for _, n in v) for Q, v in sources.items()}
P0 = form_b(G, 0, 0)
assert all(n in ({(p - 1) // 2, (p + 1) // 2} if c == BLUE else {(p - 1) // 2 + tau}) for v in sources.values() for c, n in v)
assert all(len(v) == (3 if Q == P0 else 2) for Q, v in sources.items()) and sum(total.values()) == p * p

# The orbits of x -> x'; None is the point at infinity of the line.
W = lambda x: (x - G.X0) * pow(G.ETA, -1, p) % p
step = lambda x: G.X1 if x is None else None if x == G.X0 else (G.X1 - G.ETA * pow(W(x), -1, p)) % p
orbits, seen = [], {None, G.X0, G.X1}
for x in range(p):
    if x not in seen:
        o = [x, step(x), step(step(x))]
        seen |= set(o)
        while on(o[0]) != on(o[2]):                                   # a lone blue arrow goes to the base
            o = o[1:] + o[:1]
        orbits.append(o)
orbits.sort(key=lambda o: -sum(map(on, o)))
orbits.append([G.X0, None, G.X1])

kinds = {}
for Q in points:
    kinds.setdefault("P0" if Q[0] == P0[0] else sum(c == ORANGE for c, _ in sources[Q]), []).append(Q)
kinds["P0"].sort(key=total.get)
span = lambda v: sorted({total[Q] for Q in v})
s = SVG(540, 0, f"The curve y^2 = x^3 - 3x + {b} over F_{p}, of order {N}. Above, the {p + 1} points of the x-line in "
        f"{len(orbits)} triangles with blue and orange arrows. Below, one bar for each of the {N - 1} finite points, split by "
        f"source: {span(kinds[0])[0]} to {span(kinds[0])[-1]} preimages from two blue arrows, {span(kinds[1])[0]} or "
        f"{span(kinds[1])[-1]} from one of each colour, {span(kinds[2])[0]} from two orange arrows, {span(kinds['P0'])[0]} for minus P0 and {total[P0]} for P0.")
y = s.title("A small curve, whole",
            f"$y^2 = x^3 − 3x + {b}$ over $F_{{{p}}}$, of order $N = {N}$, so $τ = {tau}$;\n$η = {G.ETA}$, $x_0 = {G.X0}$, $x_1 = {G.X1}$.")
s.rich(24, y + 38, f"The {p} values of $x$ and $∞$, in {len(orbits)} orbits", size=17, bold=True)
s.rich(24, y + 61, "Filled: on the curve. Arrows $x → x′$: blue for $W = −s^2$, orange for $W = t^2$.", size=15, color=SUB)
y += 90
for i, o in enumerate(orbits):
    c = corners(24 + 61 + 123 * (i % 4), y + 104 * (i // 4), 76)
    for k, x in enumerate(o):
        a, z = c[k], c[(k + 1) % 3]
        if x is None:
            arrow(s, a, z, P["g3"], gap=16, w=1.6, dash="3 4")         # no input has W at infinity
        elif W(x) == 0:
            arrow(s, a, z, BLUE, gap=16, shift=-4.5)                   # s = 0
            arrow(s, a, z, ORANGE, gap=16, shift=4.5)                  # t = 0
        else:
            assert G.is_square(W(x)) == (on(x) != on(step(x)))
            arrow(s, a, z, ORANGE if G.is_square(W(x)) else BLUE, gap=16)
    for k, x in enumerate(o):
        if x is None:
            s.math(c[k][0], c[k][1] + 6, "∞", size=22, color=SUB, anchor="middle")
        else:
            abscissa(s, c[k], on(x), r=13, label=x)
y += 104 * 4 + 4
s.rule(y - 14)
s.rich(24, y + 16, f"The {p * p} inputs $(s, t)$ over the {N - 1} finite points", size=17, bold=True)
s.rich(24, y + 39, "A bar for each point: below, its inputs as $x$; above, as $x′$.", size=15.5, color=SUB)

k, base, x, bar = 1.9, y + 205, 48, 9.6
for v in (0, 25, 50):
    s.line(44, base - k * v, 516, base - k * v, color=P["rule"])
    s.text(40, base - k * v + 5, v, size=13.5, color=SUB, anchor="end")
for kind in (0, 1, 2, "P0"):
    start, last = x, None
    for Q in kinds[kind]:
        if Q[0] != last:
            x += 2 * (last is not None)
            pair = sum(R[0] == Q[0] for R in kinds[kind])
            s.text(x + pair * bar / 2 - .5, base + 17, Q[0], size=13.5, color=SUB, anchor="middle")
        last, top = Q[0], base
        for colour, n in sources[Q]:
            top -= k * n
            s.rect(x, top, bar - 1, k * n - 1, fill=colour)
        x += bar
    lo, hi = span(kinds[kind])[0], span(kinds[kind])[-1]
    label = f"{lo}" if lo == hi else f"{lo} or {hi}" if hi == lo + 1 else f"{lo} to {hi}"
    if kind == "P0":
        s.rich(x - bar - 6, base - k * hi + 11, f"$P_0$: {hi}", size=15, bold=True, anchor="end")
    else:
        s.bracket(start, x - 1, base - k * hi - 4, label, up=True, size=15, color=INK)
    x += 9
y = s.rich(24, base + 48, f"Labels give $x$; a pair of bars is $(x, ±y)$. Uniform would be $p^2/N = {p * p / N:.1f}$.\n"
           "At $x_0$, $W = 0$ arises from $s = 0$ and from $t = 0$: a third source for $P_0$.\n"
           "The identity, above $∞$, is never returned.", size=15, color=SUB, lh=1.35)
s.h = int(y + 22)
save(s, "small-curve")
