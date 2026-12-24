#!/usr/bin/env python3
"""Draws the Rauzy gasket with the spiral (Figure 2) and the horn (Figure 3, front page).

Usage: python3 figures.py

Writes ../figures/horn.svg and the tikzpicture in ../tex/figure-gasket.tex and
../tex/figure-horn.tex, whose captions are kept.
"""
import math
from pathlib import Path

from horn import horn, linked

NOTE = Path(__file__).resolve().parent.parent
BETA = 1.839286755214161            # the real root of t^3 = t^2 + t + 1
SIDE = 6.8                          # side of the triangle of ratios, in cm
HEIGHT = SIDE * math.sqrt(3) / 2
SMALLEST = 0.0022                   # area of the smallest hole that is drawn, in cm^2
PIECES = 15                         # pieces of the spiral that are drawn
M, LIMIT = 5, 600                   # the horn


def write_picture(name, options, lines):
    path = NOTE / "tex" / name
    head, rest = path.read_text().split("\\begin{tikzpicture}")
    tail = rest.split("\\end{tikzpicture}")[1]
    body = "\n".join([f"\\begin{{tikzpicture}}[{options}]", *lines, "\\end{tikzpicture}"])
    path.write_text(head + body + tail)


# The gasket and the spiral. Ratios (x:y:z) are kept as integer triples.

def plane(p):
    """The position of (x:y:z) in the left panel."""
    x, y, z = p
    return SIDE * (x / 2 + z) / (x + y + z), HEIGHT * x / (x + y + z)


def enlarged(p):
    """The position of (x:y:z) in the right panel, three times as large."""
    a, b = plane(p)
    return 3 * a + 3.5, 3 * b - HEIGHT


def at(point):
    # The small shift makes exact ties round up and avoids -0.000.
    return "({:.3f},{:.3f})".format(*(c + 1e-9 for c in point))


def cycle(points):
    return "--".join(map(at, points)) + "--cycle;"


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def holes(a, b, c):
    """The central triangle of abc, which is forbidden, then those of the three corner
    triangles, where a step subtracts from the first, second or third entry."""
    ab, bc, ac = add(a, b), add(b, c), add(a, c)
    p, q, r = plane(ab), plane(bc), plane(ac)
    area = abs((q[0] - p[0]) * (r[1] - p[1]) - (r[0] - p[0]) * (q[1] - p[1])) / 2
    if area >= SMALLEST:
        yield p, q, r
        yield from holes(a, ab, ac)
        yield from holes(ab, b, bc)
        yield from holes(ac, bc, c)


def step(x, y, z):
    return y, z, x - y - z


def excess(p, j):
    """x - y - z at term j of the sequence P, P', P'', SP, SP', SP'', ..."""
    for _ in range(j // 3):
        p = step(*p)
    x, y, z = linked(*p)[j % 3]
    return x - y - z


def clip(polygon, form):
    """The part of a convex polygon where the linear form is at most 0."""
    result = []
    for p, q in zip(polygon, polygon[1:] + polygon[:1]):
        s, t = form(p), form(q)
        if s <= 0:
            result.append(p)
        if s * t < 0:
            result.append(tuple(abs(t) * a + abs(s) * b for a, b in zip(p, q)))
    return result


def incentre(p, q, r):
    weights = math.dist(q, r), math.dist(r, p), math.dist(p, q)
    return tuple(sum(w * v[i] for w, v in zip(weights, (p, q, r))) / sum(weights) for i in (0, 1))


def gasket():
    corners = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    fixed = BETA ** 2, BETA, 1
    # The ratios at which P, P' and P'' have no negative entry.
    quadrilateral = list(corners)
    for k in range(3):
        for i in range(3):
            quadrilateral = clip(quadrilateral, lambda p: -linked(*p)[k][i])
    start = quadrilateral.index(max(quadrilateral, key=lambda p: plane(p)[1]))
    quadrilateral = quadrilateral[start:] + quadrilateral[:start]

    yield "\\fill[black!55] " + cycle(map(plane, corners))
    yield "\\begin{scope}[every path/.style={fill=white,draw=black!55,line width=0.15pt}]"
    for hole in holes(*corners):
        yield "\\path " + cycle(hole)
    yield "\\end{scope}"
    yield "\\draw[blue!70!black,very thick] " + cycle(map(plane, quadrilateral))
    yield f"\\fill {at(plane(fixed))} circle (2pt);"
    for where, p in zip(("above", "below", "below"), corners):
        yield "\\node[{}] at {} {{$({}:{}:{})$}};".format(where, at(plane(p)), *p)

    colours = "blue!25", "orange!35", "black!5"
    labels = [("small", "P"), ("small", "P'"), ("small", "P''"),
              ("scriptsize", "SP"), ("scriptsize", "SP'"), ("tiny", "SP''")]
    remaining = quadrilateral
    for j in range(PIECES):
        piece = [enlarged(p) for p in clip(remaining, lambda p: excess(p, j))]
        remaining = clip(remaining, lambda p: -excess(p, j))
        yield f"\\filldraw[fill={colours[j % 3]},line width=0.2pt] " + cycle(piece)
        if j < len(labels):
            size, label = labels[j]
            yield f"\\node[font=\\{size}] at {at(incentre(*piece))} {{${label}$}};"
    yield "\\draw[blue!70!black,very thick] " + cycle(map(enlarged, quadrilateral))
    yield f"\\fill {at(enlarged(fixed))} circle (1.3pt);"
    for where, p in zip(("above", "left", "below", "above right=2pt and -14pt"), quadrilateral):
        lowest = (c // math.gcd(*p) for c in p)
        yield "\\node[{}] at {} {{$({}:{}:{})$}};".format(where, at(enlarged(p)), *lowest)


# The horn, seen along the y direction: x across, and z - x/beta^2 up.

def side_view():
    """The dots, and the last three points of the form P, P + e, P + 2e."""
    points = set(horn(M, LIMIT))
    x, y, z = max(p for p in points if {add(p, (0, 0, 1)), add(p, (0, 0, 2))} <= points)
    dots = sorted({(p[0], p[2]) for p in points})
    marked = [(x, z + j) for j in range(3)]
    return [[(x, z - x / BETA ** 2) for x, z in group] for group in (dots, marked)]


def horn_tikz(dots, marked):
    dots, marked = ([f"({x / 50:.2f},{0.42 * t:.2f})" for x, t in group] for group in (dots, marked))
    yield "\\draw (0,2.9)--(0,-2.9)--(12.3,-2.9) node[right] {$x$};"
    yield "\\draw[dashed] (0,0)--(12.3,0) node[right] {axis};"
    yield "\\foreach \\x in {0,100,...,600} \\draw (\\x/50,-2.9)--+(0,-0.08) node[below] {$\\x$};"
    yield "\\foreach \\t in {-6,-3,0,3,6} \\draw (0,0.42*\\t)--+(-0.08,0) node[left] {$\\t$};"
    yield "\\node[rotate=90] at (-1.1,0) {$z-x/\\beta^2$};"
    yield "\\draw[blue!70!black] plot[only marks,mark=*,mark size=0.45pt] coordinates {"
    for i in range(0, len(dots), 12):
        yield " ".join(dots[i:i + 12])
    yield "};"
    yield ("\\draw[orange!85!black,thick] plot[mark=*,mark size=1.8pt] coordinates {"
           + " ".join(marked) + "};")
    yield f"\\draw[orange!85!black] {marked[2]}--(6.4,1.6) node[right,black] {{$P$, $P+e$, $P+2e$}};"


def horn_svg(dots, marked):
    """The same points, placed across by the length x - m of the longest border."""
    dots, marked = ([(70 + 1.02 * (x - M), 160 - 21 * t) for x, t in group] for group in (dots, marked))
    yield ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 370" font-family="Helvetica, Arial,'
           ' sans-serif" font-size="15"><rect width="740" height="370" fill="white"/>')
    yield '<path d="M70 15V310H690" fill="none" stroke="#444"/>'
    yield '<path d="M70 160H692" stroke="#444" stroke-dasharray="5 4"/><text x="697" y="165">axis</text>'
    for length in range(0, LIMIT + 1, 100):
        a = 70 + 1.02 * length
        yield (f'<path d="M{a:.1f} 310v5" stroke="#444"/>'
               f'<text x="{a:.1f}" y="331" text-anchor="middle" font-size="13">{length}</text>')
    for t in range(-6, 7, 3):
        b, label = 160 - 21 * t, str(t).replace("-", "\u2212")
        yield (f'<path d="M70 {b}h-5" stroke="#444"/>'
               f'<text x="60" y="{b + 4}" text-anchor="end" font-size="13">{label}</text>')
    yield ('<text x="380" y="357" text-anchor="middle">length of the longest border</text>'
           '<text transform="translate(24 160) rotate(-90)" text-anchor="middle">'
           'shortest border, measured from the axis</text>')
    yield ('<g fill="#2f5fa8">'
           + "".join(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="1.5"/>' for a, b in dots) + '</g>')
    (a, low), _, (_, high) = marked
    yield (f'<path d="M{a:.1f} {low:.1f}V{high:.1f}" stroke="#d9600a" stroke-width="2"/>'
           + "".join(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="4.5" fill="#d9600a"/>' for _, b in marked))
    yield (f'<path d="M{a + 4:.1f} {high - 5:.1f}L{a + 70:.1f} 78" stroke="#d9600a"/>'
           f'<text x="{a + 75:.1f}" y="76" fill="#b34d05">three adjacent points</text></svg>')


if __name__ == "__main__":
    write_picture("figure-gasket.tex", "font=\\small,line join=round", gasket())
    view = side_view()
    write_picture("figure-horn.tex", "font=\\small", horn_tikz(*view))
    (NOTE / "figures" / "horn.svg").write_text("\n".join(horn_svg(*view)) + "\n", encoding="utf-8")
