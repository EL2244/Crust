"""Writes the figure of the cubic through four pairs of points.

Both ../tex/fig-pairs.tex and ../figures/pairs.svg come from the coordinates
computed here.  Each panel is a box of width W and height H.
"""
from math import cos, hypot, radians, sin
from pathlib import Path

W, H, GAP, STEP = 7.0, 4.4, 0.5, 0.05
MONOMIALS = [(i, j) for i in range(4) for j in range(4 - i)]


def line(x):
    return x, 0.9 + 0.35 * x


def ellipse(degrees):
    t, a = radians(degrees), radians(-12)
    u, v = 2.15 * cos(t), 1.3 * sin(t)
    return 2.9 + u * cos(a) - v * sin(a), 2.05 + u * sin(a) + v * cos(a)


WRONG = [ellipse(t) for t in (170, 285, 88, 352)] + [(5.9, 3.95)]
ON_LINE = [line(x) for x in (0.6, 2.3, 3.6, 5.2, 6.3)]
OFF_LINE = [(0.55, 1.5), (2.1, 1.15), (3.95, 2.6), (5.6, 2.0), (6.35, 3.05)]
# Eight points leave a two-dimensional space of cubics.  A ninth point picks
# the one to draw: on the ellipse on the left, and this one on the right.
NINTH = (3.0, 4.04909)


def cubics_through(points):
    """A basis of the cubics vanishing at the points, by Gaussian elimination."""
    rows = [[x**i * y**j for i, j in MONOMIALS] for x, y in points]
    pivots = []
    for c in range(len(MONOMIALS)):
        r = len(pivots)
        if r == len(rows):
            break
        best = max(range(r, len(rows)), key=lambda k: abs(rows[k][c]))
        if abs(rows[best][c]) < 1e-9:
            continue
        rows[r], rows[best] = rows[best], rows[r]
        rows[r] = [v / rows[r][c] for v in rows[r]]
        for k in range(len(rows)):
            if k != r:
                rows[k] = [v - rows[k][c] * w for v, w in zip(rows[k], rows[r])]
        pivots.append(c)
    basis = []
    for free in (c for c in range(len(MONOMIALS)) if c not in pivots):
        vec = [0.0] * len(MONOMIALS)
        vec[free] = 1.0
        for r, c in enumerate(pivots):
            vec[c] = -rows[r][free]
        norm = hypot(*vec)
        basis.append([v / norm for v in vec])
    return basis


def value(cubic, point):
    x, y = point
    return sum(c * x**i * y**j for c, (i, j) in zip(cubic, MONOMIALS))


def zero_set(cubic):
    """The arcs of the curve inside the box, by marching squares.

    Every second crossing of a grid line is kept, and the last.
    """
    nx, ny = round(W / STEP), round(H / STEP)
    f = {(i, j): value(cubic, (i * STEP, j * STEP))
         for i in range(nx + 1) for j in range(ny + 1)}
    follow = {}
    for i in range(nx):
        for j in range(ny):
            c = [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
            sides = [(c[k], c[(k + 1) % 4]) for k in range(4)]
            enter = [(p, q) for p, q in sides if f[p] > 0 >= f[q]]
            leave = [(q, p) for p, q in sides if f[q] > 0 >= f[p]]
            assert len(enter) == len(leave) <= 1, "two arcs in one cell"
            follow.update(zip(enter, leave))

    def crossing(p, q):
        s = f[p] / (f[p] - f[q])
        return tuple(STEP * (a + s * (b - a)) for a, b in zip(p, q))

    arcs = []
    for edge in sorted(set(follow) - set(follow.values())):
        arc = [crossing(*edge)]
        while edge in follow:
            edge = follow.pop(edge)
            arc.append(crossing(*edge))
        arcs.append(arc[::2] + arc[-1:])
    assert not follow, "closed loop"
    return arcs


def panels():
    """Title, pairs and curves of each panel, after checking the caption."""
    zero = lambda cubic, p: abs(value(cubic, p)) < 1e-9

    space = cubics_through(ON_LINE[:4] + WRONG[:4])
    on_line = all(zero(c, p) for c in space for p in [*map(line, range(8)), ON_LINE[4]])
    print("left: cubics through the four pairs, dimension", len(space))
    print("left: all of them vanish on the line and at the fifth pair:", on_line)
    (drawn,) = cubics_through(ON_LINE[:4] + WRONG[:4] + [ellipse(0)])
    oval = [ellipse(t) for t in range(0, 361, 4)]
    on_oval = all(zero(drawn, p) for p in oval)
    print("left: the cubic drawn is the line and the ellipse:", on_oval)
    assert space and on_line and on_oval

    space = cubics_through(OFF_LINE[:4] + WRONG[:4])
    print("right: cubics through the four pairs, dimension", len(space))
    (drawn,) = cubics_through(OFF_LINE[:4] + WRONG[:4] + [NINTH])
    if value(drawn, (0, 2)) < 0:
        drawn = [-c for c in drawn]
    arcs = zero_set(drawn)
    gap = min(hypot(x - p[0], y - p[1]) for arc in arcs for x, y in arc
              for p in (OFF_LINE[4], WRONG[4]))
    print("right: distance from the curve drawn to the fifth pair, %.1f" % gap)
    assert gap > 0.5

    return [
        ("One point of each pair is on a line", list(zip(ON_LINE, WRONG)),
         [[line(0), line(W)], oval]),
        ("Random pairs", list(zip(OFF_LINE, WRONG)), arcs),
    ]


def tikz(figure):
    out = [r"\begin{tikzpicture}[font=\small,line cap=round,line join=round]"]
    for n, (title, pairs, curves) in enumerate(figure):
        at = lambda p: "(%.3f,%.3f)" % (p[0] + n * (W + GAP), p[1])
        out.append(r"\draw[black!30] %s rectangle %s; \node[anchor=base] at %s {%s};"
                   % (at((0, 0)), at((W, H)), at((W / 2, H + 0.2)), title))
        for k, (p, q) in enumerate(pairs):
            colour = "orange!40" if k == 4 else "black!13"
            out.append(r"\draw[%s,line width=12pt] %s -- %s;" % (colour, at(p), at(q)))
        for curve in curves:
            out.append(r"\draw[blue!60!black,thick] %s;" % " -- ".join(map(at, curve)))
        for p in sum(pairs, ()):
            out.append(r"\fill %s circle (0.08);" % at(p))
        x, y = pairs[4][1]
        out.append(r"\node[anchor=base east,orange!60!black] at %s {fifth pair};"
                   % at((x - 0.2, y)))
    return "\n".join(out + [r"\end{tikzpicture}"]) + "\n"


def svg(figure):
    scale, left, top = 52, 8, 36
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 770 273" width="770" '
           'height="273" font-family="Helvetica,Arial,sans-serif" font-size="15">',
           '<rect width="100%" height="100%" fill="white"/>']
    for n, (title, pairs, curves) in enumerate(figure):
        x0 = left + scale * n * (W + GAP)
        at = lambda p: (x0 + scale * p[0], top + scale * (H - p[1]))
        out.append('<rect x="%.0f" y="%d" width="%.0f" height="%.0f" fill="none" stroke="#bbb"/>'
                   '<text x="%.0f" y="24" text-anchor="middle">%s</text>'
                   % (x0, top, scale * W, scale * H, x0 + scale * W / 2, title))
        for k, (p, q) in enumerate(pairs):
            colour = "#ffd199" if k == 4 else "#dddddd"
            out.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" '
                       'stroke-width="22" stroke-linecap="round"/>' % (*at(p), *at(q), colour))
        for curve in curves:
            out.append('<polyline fill="none" stroke="#1f5fa8" stroke-width="2" points="%s"/>'
                       % " ".join("%.1f,%.1f" % at(p) for p in curve))
        for p in sum(pairs, ()):
            out.append('<circle cx="%.1f" cy="%.1f" r="4.5"/>' % at(p))
        x, y = pairs[4][1]
        out.append('<text x="%.1f" y="%.1f" text-anchor="end" font-size="14" '
                   'fill="#9a5200">fifth pair</text>' % at((x - 0.3, y)))
    return "\n".join(out + ["</svg>"]) + "\n"


if __name__ == "__main__":
    note = Path(__file__).resolve().parent.parent
    figure = panels()
    (note / "tex" / "fig-pairs.tex").write_text(tikz(figure))
    (note / "figures" / "pairs.svg").write_text(svg(figure))
    print("wrote tex/fig-pairs.tex and figures/pairs.svg")
