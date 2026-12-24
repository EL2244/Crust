#!/usr/bin/env python3
"""Draws ../figures/rings.svg and writes ../tex/fig-angles.tex, a TikZ picture.

On the left of each figure is the tiling of the Poincare disc by triangles with angles 45, 60 and
60 degrees. On the right is the tiling of the sphere by eight triangles with three right angles.
"""
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager
from matplotlib.patches import Circle, Polygon

NOTE = Path(__file__).resolve().parent.parent
RIM, FAINT, FILL, DARK = "#555c66", "#a9b0ba", "#bcd4f0", "#1d3f73"
TITLES = "What the geometry sees", "What the code sees"


# The hyperbolic plane. Points are complex numbers in the unit disc.

def move(z, a):
    """The isometry that sends a to 0. Its inverse is move(., -a)."""
    return (z - a) / (1 - np.conj(a) * z)


def geodesic(a, b, n):
    """n points on the geodesic from a to b, which is straight once a is moved to 0."""
    return move(np.linspace(0, 1, n) * move(b, a), -a)


def reflect(z, a, b):
    """The mirror image of z in the geodesic through a and b."""
    u = move(b, a) / abs(move(b, a))
    return move(u * u * np.conj(move(z, a)), -a)


def first_triangle():
    """The triangle with 45 degrees at 0 and 60 degrees at the other two corners."""
    apex, base = np.pi / 4, np.pi / 3
    # The hyperbolic law of cosines for angles gives the length of the two equal sides.
    side = np.arccosh(np.cos(base) * (1 + np.cos(apex)) / (np.sin(apex) * np.sin(base)))
    r = np.tanh(side / 2)
    return [0j, r * np.exp(-1j * apex / 2), r * np.exp(1j * apex / 2)]


def tiling(first, radius=0.955):
    """The repeated mirror images of a triangle that have a corner within the radius."""
    def key(triangle):
        return complex(np.round(sum(triangle), 6))

    triangles, seen = [first], {key(first)}
    for a, b, c in triangles:
        for image in ([reflect(a, b, c), b, c], [a, reflect(b, a, c), c], [a, b, reflect(c, a, b)]):
            if key(image) not in seen and min(map(abs, image)) < radius:
                seen.add(key(image))
                triangles.append(image)
    return triangles


def edges_by_length(triangles):
    """The long, the medium and the short edges. The short ones lie near the rim."""
    edges = {complex(np.round(a + b, 6)): (a, b)
             for t in triangles for a, b in zip(t, t[1:] + t[:1])}
    return [[(a, b) for a, b in edges.values() if low < abs(a - b) <= high]
            for low, high in ((0.12, 2), (0.05, 0.12), (0, 0.05))]


def draw_tiling(ax, triangles):
    """The edges, with thinner lines for the shorter ones."""
    ax.add_patch(Circle((0, 0), 1, fill=False, ec=RIM, lw=0.9))
    for edges, width, n in zip(edges_by_length(triangles), (0.6, 0.4, 0.22), (8, 3, 2)):
        z = np.concatenate([np.append(geodesic(a, b, n), np.nan) for a, b in edges])
        ax.plot(z.real, z.imag, color=FAINT, lw=width, zorder=1)


def shade_triangle(ax, t, n, **style):
    z = np.concatenate([geodesic(a, b, n) for a, b in zip(t, t[1:] + t[:1])])
    ax.add_patch(Polygon(np.c_[z.real, z.imag], fc=FILL, ec=DARK, zorder=2, **style))


# The sphere. A point is (right, up, towards the reader), and the first two entries are drawn.

def axes_of_sphere(elevation, azimuth=38):
    """Three perpendicular unit vectors: two on the equator, then the north pole."""
    e, a = np.radians(elevation), np.radians(azimuth)
    return [np.array([-np.sin(a), -np.cos(a) * np.sin(e), np.cos(a) * np.cos(e)]),
            np.array([np.cos(a), -np.sin(a) * np.sin(e), np.sin(a) * np.cos(e)]),
            np.array([0, np.cos(e), np.sin(e)])]


def arc(u, v, angle, n):
    """n points on the great circle that starts at u and passes v after a quarter turn."""
    t = np.linspace(0, angle, n)[:, None]
    return np.cos(t) * u + np.sin(t) * v


def draw_circle(ax, points, chosen, color, width):
    """The chosen points of a great circle, solid in front and dashed behind."""
    x, y, depth = points.T
    front, back = depth > -1e-9, depth < -1e-9
    ax.plot(np.where(chosen & front, x, np.nan), y, color=color, lw=width)
    ax.plot(np.where(chosen & back, x, np.nan), y, color=color, lw=0.6, ls=(0, (2, 3)))


def south(north):
    """The points outside the northern half, and their neighbours so that the lines join up."""
    return ~north | np.roll(~north, 1) | np.roll(~north, -1)


# The figure of the README, drawn by Matplotlib.

def panels(labels):
    """Two panels side by side, each with a title above and a caption below."""
    fig, panel = plt.subplots(1, 2, figsize=(6.6, 3.75))
    fig.subplots_adjust(left=0, right=1, bottom=0, top=1, wspace=0.02)
    for ax, title, label in zip(panel, TITLES, labels):
        ax.set(xlim=(-1.2, 1.2), ylim=(-1.47, 1.32), aspect="equal")
        ax.axis("off")
        ax.text(0, 1.12, title, ha="center", va="bottom", fontsize=11, fontweight="bold")
        ax.text(0, -1.12, label, ha="center", va="top", fontsize=11)
    return fig, panel


def rings():
    """One ring of triangles around a vertex, shaded in each geometry."""
    fig, (left, right) = panels((
        "each triangle in rings of 6, 6 and 8:\nnegative curvature",
        "almost as free as in rings of 4:\npositive curvature"))

    triangles = tiling(first_triangle())
    ring = [t for t in triangles if abs(t[0]) < 1e-9]
    assert len(ring) == 8
    draw_tiling(left, triangles)
    for t in ring:
        shade_triangle(left, t, 12, lw=1.4, joinstyle="round")
    left.plot(0, 0, "o", color=DARK, ms=7, zorder=3)

    elevation = 38
    frame = axes_of_sphere(elevation)
    pole = frame[2]
    t = np.linspace(0, np.pi, 80)  # the northern half: the rim above, the equator below
    north = np.r_[np.c_[np.cos(t), np.sin(t)],
                  np.c_[-np.cos(t), -np.sin(np.radians(elevation)) * np.sin(t)]]
    right.add_patch(Polygon(north, fc=FILL, ec="none"))
    right.add_patch(Circle((0, 0), 1, fill=False, ec=RIM, lw=0.9))
    for u, v in zip(frame, frame[1:] + frame[:1]):
        points = arc(u, v, 2 * np.pi, 721)
        in_ring = points @ pole > -1e-9
        draw_circle(right, points, in_ring, DARK, 1.4)
        draw_circle(right, points, south(in_ring), FAINT, 0.9)
    right.plot(pole[0], pole[1], "o", color=DARK, ms=7, zorder=3)
    fig.savefig(NOTE / "figures" / "rings.svg", metadata={"Date": None, "Creator": None})


# The figure of the paper, written as TikZ. Lengths are in millimetres.

RADIUS, SHIFT, WIDTH, HEIGHT = 23.85, 29.55, 117, 63


def point(z):
    """A point of the unit disc, given as a complex number, as a TikZ coordinate."""
    return "({:g},{:g})".format(*(round(RADIUS * x, 2) + 0 for x in (z.real, z.imag)))


def curve(*z):
    """The rest of a cubic Bezier curve after its first point."""
    return "..controls{}and{}..{}".format(*map(point, z))


def geodesic_curve(a, b):
    """The circular arc from a to b. It leaves a in the direction of move(b, a)."""
    turn = move(b, a) / (b - a)
    turn /= abs(turn)
    step = (b - a) * 2 / (3 * (1 + turn.real))
    return curve(a + step * turn, b - step / turn, b)


def quarter_curve(u, v):
    """The quarter of a great circle from u to a perpendicular unit vector v."""
    u, v, k = complex(*u[:2]), complex(*v[:2]), 4 * (np.sqrt(2) - 1) / 3
    return curve(u + k * v, v + k * u, v)


def draw(style, paths, per_line=1):
    lines = [" ".join(paths[i:i + per_line]) for i in range(0, len(paths), per_line)]
    return f"\\draw[{style}]\n" + "\n".join(lines) + ";"


def panel(shift, title, label, body):
    return [f"\\begin{{scope}}[xshift={shift}mm]",
            f"\\draw[rim,line width=0.63pt] (0,0) circle[radius={RADIUS}];", *body,
            f"\\node[anchor=south,inner sep=0pt] at {point(1.08j)} {{\\bfseries {title}\\strut}};",
            f"\\node[anchor=north,inner sep=0pt] at {point(-1.1j)} {{{label}\\strut}};",
            "\\end{scope}"]


def angles():
    """One triangle, shaded in each geometry."""
    shaded = "dark,fill=shade,line width=1.1pt,line join=miter"

    first = first_triangle()
    first = [-1j * move(z, np.mean(first)) for z in first]  # centred, with the 45 degrees on top
    long, medium, short = edges_by_length(tiling(first))
    sides = zip(first, first[1:] + first[:1])
    left = [
        draw("faint,line width=0.42pt", [point(a) + geodesic_curve(a, b) for a, b in long]),
        draw("faint,line width=0.28pt",
             ["--".join(map(point, geodesic(a, b, 3))) for a, b in medium], 2),
        draw("faint,line width=0.15pt", [point(a) + "--" + point(b) for a, b in short], 3),
        draw(shaded, [point(first[0]), *(geodesic_curve(a, b) for a, b in sides), "--cycle"])]

    frame = axes_of_sphere(24)
    sides = list(zip(frame, frame[1:] + frame[:1]))
    front, back = [], []
    for u, v in sides:
        size = np.hypot(u[2], v[2])
        near, rim = (u[2] * u + v[2] * v) / size, (v[2] * u - u[2] * v) / size
        for half, middle in ((front, near), (back, -near)):
            half.append(point(complex(*rim[:2]))
                        + quarter_curve(rim, middle) + quarter_curve(middle, -rim))
    right = [
        draw("faint,line width=0.63pt", front),
        draw("faint,line width=0.42pt,line cap=butt,dash pattern=on 0.84pt off 1.26pt", back),
        draw(shaded, [point(complex(*frame[0][:2])),
                      *(quarter_curve(u, v) for u, v in sides), "--cycle"])]

    colors = (("rim", RIM), ("faint", FAINT), ("shade", FILL), ("dark", DARK))
    text = [
        r"\begin{tikzpicture}[x=1mm,y=1mm,font=\small,line cap=round,line join=round]",
        *(f"\\definecolor{{{name}}}{{HTML}}{{{code[1:].upper()}}}" for name, code in colors),
        f"\\useasboundingbox ({-WIDTH / 2},{-HEIGHT / 2}) rectangle ({WIDTH / 2},{HEIGHT / 2});",
        *panel(-SHIFT, TITLES[0], r"angles $45^\circ$, $60^\circ$ and $60^\circ$", left),
        *panel(SHIFT, TITLES[1], r"three angles of nearly $90^\circ$", right),
        r"\end{tikzpicture}%"]
    (NOTE / "tex" / "fig-angles.tex").write_text("\n".join(text) + "\n")


if __name__ == "__main__":
    # The lettering of the svg is set from TrueType outlines.
    fonts = font_manager.fontManager
    fonts.ttflist = [f for f in fonts.ttflist if not f.fname.endswith(".otf")]
    plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "svg.hashsalt": "rings"})
    rings()
    angles()
