#!/usr/bin/env python3
"""Draws the three clouds of points: figures/stripes.svg and tex/fig-stripes.tex.

Usage: python3 figures.py
"""
import random
from math import hypot
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
COUNT = 520    # points in each cloud
NOISE = 0.016  # standard deviation of the noise on each coordinate
BLUR = 0.3     # standard deviation of the extra noise in one direction

# The short vector is X = (2, 1). The stripes are orthogonal to it.
ACROSS = (2 / hypot(2, 1), 1 / hypot(2, 1))
ALONG = (-ACROSS[1], ACROSS[0])


def striped(rng):
    """Points modulo 1 with an integer inner product with X, plus Gaussian noise."""
    points = []
    for _ in range(COUNT):
        t = rng.random()
        points.append(((t + rng.gauss(0, NOISE)) % 1, (-2 * t + rng.gauss(0, NOISE)) % 1))
    return points


def blurred(points, direction, rng):
    """The same points, each moved by a Gaussian amount in the given direction."""
    moved = []
    for x, y in points:
        s = rng.gauss(0, BLUR)
        moved.append(((x + s * direction[0]) % 1, (y + s * direction[1]) % 1))
    return moved


def panels():
    """Title, caption, points and direction of blur for each cloud."""
    rng = random.Random(3)
    base = striped(rng)
    return [
        ("Striped points", "The attacker fails.", base, None),
        ("Blurred along the stripes", "It still fails.", blurred(base, ALONG, rng), ALONG),
        ("Blurred across them", "It succeeds.", blurred(base, ACROSS, rng), ACROSS),
    ]


def svg_arrow(cx, cy, dx, dy):
    """An arrow from (cx, cy) in the direction of the unit vector (dx, dy)."""
    bx, by = cx + 34 * dx, cy + 34 * dy
    head = [(cx + 48 * dx, cy + 48 * dy), (bx - 7 * dy, by + 7 * dx), (bx + 7 * dy, by - 7 * dx)]
    corners = " ".join(f"{x:.1f},{y:.1f}" for x, y in head)
    return [
        f'<line x1="{cx:.1f}" y1="{cy:.1f}" x2="{bx:.1f}" y2="{by:.1f}" stroke="#D55E00" stroke-width="3.5"/>',
        f'<polygon points="{corners}" fill="#D55E00"/>',
    ]


def svg(clouds):
    top, side = 36, 190
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="690" height="262" viewBox="0 0 690 262"'
        ' font-family="Helvetica, Arial, sans-serif" font-size="15" text-anchor="middle">',
        '<rect width="690" height="262" fill="white"/>',
    ]
    for i, (title, caption, points, direction) in enumerate(clouds):
        left = 20 + 230 * i
        cx, cy = left + side // 2, top + side // 2
        lines += [
            f'<text x="{cx}" y="24" font-weight="bold">{title}</text>',
            f'<text x="{cx}" y="250">{caption}</text>',
            f'<rect x="{left}" y="{top}" width="{side}" height="{side}" fill="none" stroke="#777777"/>',
        ]
        lines += [
            f'<circle cx="{left + side * x:.1f}" cy="{top + side * (1 - y):.1f}" r="1.5" fill="#1F5A8C"/>'
            for x, y in points
        ]
        if direction:
            dx, dy = direction
            lines += svg_arrow(cx, cy, dx, -dy) + svg_arrow(cx, cy, -dx, dy)
    return "\n".join(lines + ["</svg>", ""])


def tikz(clouds):
    lines = [r"\begin{tikzpicture}[font=\small,scale=3.7]"]
    for i, (title, caption, points, direction) in enumerate(clouds):
        lines += [
            rf"\begin{{scope}}[xshift={1.3 * i:.1f}cm]\draw[gray] (0,0) rectangle (1,1);",
            rf"\node[anchor=base] at (.5,1.06) {{{title}}};\node[anchor=base] at (.5,-.12) {{{caption}}};",
        ]
        for j in range(0, COUNT, 20):
            row = ",".join(f"{x:.3f}/{y:.3f}" for x, y in points[j:j + 20])
            lines.append(rf"\foreach \x/\y in {{{row}}} \fill[blue!55!black] (\x,\y) circle (0.2pt);")
        if direction:
            dx, dy = direction[0] / 4, direction[1] / 4
            lines.append(
                r"\draw[Stealth-Stealth,line width=1.8pt,orange!85!black]"
                f" ({.5 - dx:.3f},{.5 - dy:.3f}) -- ({.5 + dx:.3f},{.5 + dy:.3f});"
            )
        lines.append(r"\end{scope}")
    return "\n".join(lines + [r"\end{tikzpicture}", ""])


if __name__ == "__main__":
    clouds = panels()
    (NOTE / "figures" / "stripes.svg").write_text(svg(clouds))
    (NOTE / "tex" / "fig-stripes.tex").write_text(tikz(clouds))
