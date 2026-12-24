"""Draws figures/ratios.svg and checks the same points in tex/idea.tex.

The ratios are imagined. Their weighted average is computed, with the weights
for 20 quadrics in 14 variables.
"""
import re
from fractions import Fraction
from pathlib import Path

from examples import series

NOTE = Path(__file__).resolve().parent.parent
RATIOS = [Fraction(r) for r in "1 1 1.05 1.15 1.3 0.6".split()]

WIDTH, HEIGHT = 518.4, 252                       # the page, in points
LEFT, RIGHT, TOP, BOTTOM = 38, 506.5, 11.9, 208.5  # the axes on the page
X_RANGE, Y_RANGE = (-0.25, 6.8), (0.5, 1.42)     # the axes in degrees and ratios
BLUE, ORANGE = "#1f4e8c", "#c2500f"


def weights(n, m, e):
    """The terms of n K_{e-1} = 2k (K_0 + ... + K_{e-2}) + (e - 1) K_{e-1} + e K_e, with k = m - n."""
    K = series(n, m, 2, e)
    terms = [2 * (m - n) * k for k in K[:e - 1]] + [(e - 1) * K[e - 1], e * K[e]]
    assert sum(terms) == n * K[e - 1]
    return terms


def X(degree):
    return LEFT + (degree - X_RANGE[0]) / (X_RANGE[1] - X_RANGE[0]) * (RIGHT - LEFT)


def Y(ratio):
    return BOTTOM - (float(ratio) - Y_RANGE[0]) / (Y_RANGE[1] - Y_RANGE[0]) * (BOTTOM - TOP)


def path(points, style, close=False):
    steps = " L ".join(f"{x:.2f} {y:.2f}" for x, y in points)
    return f'<path d="M {steps}{" Z" if close else ""}" style="{style}"/>'


def line(points, colour, width, extra=""):
    return path(points, f"fill: none; stroke: {colour}; stroke-width: {width}{extra}")


def text(x, y, lines, anchor, colour="#000000", turn=False):
    """The first baseline is at y, and the lines are 12 points apart."""
    rotate = f' transform="rotate(-90 {x:.2f} {y:.2f})"' if turn else ""
    return "\n".join(
        f'<text x="{x:.2f}" y="{y + 12 * j:.2f}" text-anchor="{anchor}" fill="{colour}"{rotate}>{s}</text>'
        for j, s in enumerate(lines.split("\n")))


def draw(ratios, average):
    points = [(X(e), Y(r)) for e, r in enumerate(ratios)]
    x, peak, y = X(4), Y(ratios[4]), Y(average)
    tip = y - 8
    rounded = "; stroke-linecap: round"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}pt" height="{HEIGHT}pt" viewBox="0 0 {WIDTH} {HEIGHT}"'
        ' font-family="Inter, DejaVu Sans, Arial, Helvetica, sans-serif" font-size="11" stroke-linejoin="round">',
        f'<rect width="{WIDTH}" height="{HEIGHT}" fill="#ffffff"/>',

        # The axes.
        line([(LEFT, TOP), (LEFT, BOTTOM), (RIGHT, BOTTOM)], "#000000", 0.8,
             "; stroke-linejoin: miter; stroke-linecap: square"),
        *(line([(X(e), BOTTOM), (X(e), BOTTOM + 3.5)], "#000000", 0.8) for e in range(len(ratios))),
        *(text(X(e), BOTTOM + 15, str(e), "middle") for e in range(len(ratios))),
        text((LEFT + RIGHT) / 2, BOTTOM + 29.25, "degree", "middle"),
        line([(LEFT - 3.5, Y(1)), (LEFT, Y(1))], "#000000", 0.8),
        text(LEFT - 7, Y(1) + 4, "1", "end"),
        text(LEFT - 17.75, (TOP + BOTTOM) / 2, "ratio: left / predicted", "middle", turn=True),

        # The prediction.
        line([(LEFT, Y(1)), (RIGHT, Y(1))], "#888888", 1, "; stroke-dasharray: 3.7,1.6"),
        text(X(6.75), Y(1) + 11.5, "Fröberg's series", "end", "#666666"),

        # The ratios.
        line(points, BLUE, 2),
        *(f'<circle cx="{a:.2f}" cy="{b:.2f}" r="4" fill="{BLUE}"/>' for a, b in points),
        text(X(2.9), 42.3, "the best system,\nif its ratios dropped", "end", BLUE),

        # The average, with an arrow from the peak.
        path([(x, y + 5.66), (x + 5.66, y), (x, y - 5.66), (x - 5.66, y)],
             f"fill: {ORANGE}; stroke: {ORANGE}; stroke-linejoin: miter", close=True),
        line([(x, peak + 6.3), (x, tip)], ORANGE, 1.6, rounded),
        line([(x + 2.2, tip - 4.4), (x, tip), (x - 2.2, tip - 4.4)], ORANGE, 1.6, rounded),
        line([(x - 15.25, y + 47.75), (x - 0.65, y + 6.15)], ORANGE, 0.7, rounded),
        text(X(3.75), 126.7, "the average:\nits derivative would do\nat least this well", "end", ORANGE),
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


def main():
    w = weights(14, 20, 5)
    average = sum(a * r for a, r in zip(w, RATIOS)) / sum(w)
    print("weights", *w)
    print("ratios ", *(float(r) for r in RATIOS))
    print(f"average {average} = {float(average):.4f}")
    assert average < RATIOS[4]

    source = (NOTE / "tex" / "idea.tex").read_text(encoding="utf-8")
    dots = re.search(r"\\foreach \\e/\\r in \{([^}]*)\}", source).group(1)
    assert [tuple(map(Fraction, dot.split("/"))) for dot in dots.split(",")] == list(enumerate(RATIOS))
    assert f"(4,{float(average):.3f}) circle" in source

    (NOTE / "figures" / "ratios.svg").write_text(draw(RATIOS, average), encoding="utf-8")


if __name__ == "__main__":
    main()
