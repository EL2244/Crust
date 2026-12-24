"""Write the figures: figures/rounds.svg, tex/fig-rounds.tex and tex/fig-grid.tex.

Rounds: each panel has four bars, one per level. On the left a bit at one
level reads five bits of the level above, so the levels hold 1, 5, 25 and 125
points, placed at random. On the right it reads one.

Grid: two random patterns on a square, each constant on short runs in its own
direction, and their product.
"""

import random
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
LOOKUPS, LEVELS, SEED = 5, 4, 4
STEP, SHIFT = 1.25, 7.8  # distance between levels, and between the panels
WIDTH = [0.9, 0.45, 0.18]  # line width, in points, from each level to the next
RADIUS = [0.075, 0.075, 0.05, 0.02]
CHAIN = [11.3, 10.0, 12.0, 10.8]  # the single lookup at each level of the rounds


def bar(level):
    """Left and right end of a bar in the left panel."""
    return 0.4 + 0.2 * level, 6.2 - 0.2 * level


def tree():
    """Horizontal positions by level. Point i reads points 5i..5i+4 of the next level."""
    rng = random.Random(SEED)
    levels = [[3.5]]
    for level in range(1, LEVELS):
        n = LOOKUPS**level
        left, right = bar(level)
        cell = (right - left - 0.2) / n
        xs = [left + 0.1 + cell * (i + 0.5 + rng.uniform(-0.3, 0.3)) for i in range(n)]
        rng.shuffle(xs)
        levels.append(xs)
    return levels


def drawing():
    """Bars, lines grouped by width, and dots, in centimetres with y pointing up."""
    xs = tree()
    bars = [(bar(k)[0] + dx, bar(k)[1] + dx, STEP * k) for dx in (0, SHIFT) for k in range(LEVELS)]
    lines = []
    for k in range(LEVELS - 1):
        group = [(xs[k][i // LOOKUPS], STEP * k, x, STEP * (k + 1)) for i, x in enumerate(xs[k + 1])]
        lines.append((WIDTH[k], group))
    lines[0][1].extend((CHAIN[k], STEP * k, CHAIN[k + 1], STEP * (k + 1)) for k in range(LEVELS - 1))
    dots = [(x, STEP * k, RADIUS[k]) for k in range(LEVELS) for x in xs[k]]
    dots += [(x, STEP * k, RADIUS[0]) for k, x in enumerate(CHAIN)]
    return bars, lines[::-1], dots


def labels(added, left_title):
    """Side labels, top labels and titles, each as (x, y, text)."""
    side = [(bar(k)[1] + 0.15, STEP * k, str(LOOKUPS**k) if k else "1 bit") for k in range(LEVELS)]
    side += [(bar(k)[1] + SHIFT + 0.15, STEP * k, added(k + 1)) for k in range(LEVELS - 1)]
    top = [(3.3, 4.2, "first secret"), (3.3 + SHIFT, 4.2, "seed")]
    titles = [(3.3, -0.6, left_title), (3.3 + SHIFT, -0.6, "Rounds")]
    return side, top, titles


def tikz():
    bars, lines, dots = drawing()
    side, top, titles = labels(lambda j: rf"$+\,S_{j}$", "Composition")
    out = [r"\begin{tikzpicture}"]
    for a, b, y in bars:
        out.append(rf"\draw[fill=black!6] ({a:.2f},{y - 0.15:.2f}) rectangle ({b:.2f},{y + 0.15:.2f});")
    for width, group in lines:
        path = " ".join(f"({x:.2f},{y:.2f})--({u:.2f},{v:.2f})" for x, y, u, v in group)
        out.append(rf"\draw[blue!55!black,line width={width}pt] {path};")
    circles = " ".join(f"({x:.2f},{y:.2f}) circle ({r:.3f})" for x, y, r in dots)
    out.append(rf"\fill[blue!55!black] {circles};")
    for x, y, text in side:
        out.append(rf"\node[font=\small,anchor=west,inner sep=0pt] at ({x:.2f},{y:.2f}) {{{text}}};")
    for x, y, text in top:
        out.append(rf"\node[font=\small] at ({x:.2f},{y:.2f}) {{{text}}};")
    for x, y, text in titles:
        out.append(rf"\node[font=\small] at ({x:.2f},{y:.2f}) {{\textbf{{{text}}}}};")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out) + "\n"


def svg():
    bars, lines, dots = drawing()
    side, top, titles = labels(lambda j: "+ simple", "Feeding outputs back")
    scale, blue = 48, "#1f4e9c"

    def X(x):
        return f"{scale * x:.1f}"

    def Y(y, down=0):
        return f"{scale * (4.65 - y) + down:.1f}"

    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 272" width="760" height="272"'
        ' font-family="sans-serif" font-size="14">',
        '<rect width="760" height="272" fill="white"/>',
    ]
    for a, b, y in bars:
        out.append(
            f'<rect x="{X(a)}" y="{Y(y + 0.15)}" width="{X(b - a)}" height="{X(0.3)}"'
            ' fill="#f0f0f0" stroke="#333"/>'
        )
    for width, group in lines:
        path = " ".join(f"M{X(x)} {Y(y)}L{X(u)} {Y(v)}" for x, y, u, v in group)
        out.append(f'<path fill="none" stroke="{blue}" stroke-width="{1.7 * width:.2f}" d="{path}"/>')
    for x, y, r in dots:
        out.append(f'<circle cx="{X(x)}" cy="{Y(y)}" r="{X(r)}" fill="{blue}"/>')
    middle = ' text-anchor="middle"'
    for group, style in ((side, ""), (top, middle), (titles, middle + ' font-weight="bold"')):
        for x, y, text in group:
            out.append(f'<text x="{X(x)}" y="{Y(y, 5)}"{style}>{text}</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"


def grid():
    side, run = 12, 4
    rng = random.Random(11)
    first, second = ([[rng.random() < 0.55 for _ in range(side // run)] for _ in range(side)] for _ in "12")
    cells = [(x, y) for x in range(side) for y in range(side)]
    left = [(x, y) for x, y in cells if first[y][x // run]]
    right = [(x, y) for x, y in cells if second[x][y // run]]
    product = [cell for cell in left if cell in right]
    panels = [(left, r"a lookup of $\Lambda_1$"), (right, r"a lookup of $\Lambda_2$"), (product, "their product")]
    out = [r"\begin{tikzpicture}[x=0.29cm,y=0.29cm]"]
    for k, (filled, title) in enumerate(panels):
        ones = ",".join(f"{x}/{y}" for x, y in filled)
        out += [
            rf"\begin{{scope}}[shift={{({17 * k},0)}}]",
            rf"\foreach \x/\y in {{{ones}}}" r"{\fill[blue!55!black!55] (\x,\y) rectangle ++(1,1);}",
            r"\draw[black!25,very thin,step=0.29cm] (0,0) grid (12,12);",
            r"\foreach \k in {0,4,8,12}{\draw[semithick] (\k,0)--(\k,12) (0,\k)--(12,\k);}",
            rf"\node[font=\small] at (6,13.2) {{{title}}};",
            r"\node[font=\small] at (6,-1.1) {$\alpha_1$};",
            r"\end{scope}",
        ]
    out += [
        r"\node[font=\small] at (-1.3,6) {$\alpha_2$};",
        r"\node at (14.5,6) {$\times$};",
        r"\node at (31.5,6) {$=$};",
        r"\end{tikzpicture}",
    ]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    (NOTE / "figures" / "rounds.svg").write_text(svg())
    (NOTE / "tex" / "fig-rounds.tex").write_text(tikz())
    (NOTE / "tex" / "fig-grid.tex").write_text(grid())
