#!/usr/bin/env python3
"""Computes the two figures of the note.

It prints the coordinates drawn in Figure 1 of the paper (tex/idea.tex), the
graph of f and its convex hull, and it writes ../figures/approximation.svg.
The combinations f(x) = sum N phi(lam x) are those of verify.py.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from verify import REDUCTIONS

# Some of the twelve terms are larger than 10^14 and cancel to less than 10^4.
getcontext().prec = 50
LN2 = Decimal(2).ln()

ONE = [(1, Q(1))]
TWO, TWELVE = (r["terms"] for r in REDUCTIONS)


def phi(x):
    """phi(x) = 1 - h((1+x)/2), for a fraction x in [-1, 1]."""
    x = Decimal(x.numerator) / x.denominator
    return sum(t * t.ln() for t in (1 + x, 1 - x) if t > 0) / (2 * LN2)


def f(terms, x):
    return float(sum(n * phi(lam * x) for n, lam in terms))


def lower_hull(points):
    """The corners of the lower convex hull of points sorted by abscissa."""
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            (x0, y0), (x1, y1) = hull[-2:]
            if (x1 - x0) * (y - y0) > (y1 - y0) * (x - x0):
                break
            hull.pop()
        hull.append((x, y))
    return dict(hull)


def height(hull, x):
    """The height at x of the broken line through the corners."""
    a = max(t for t in hull if t <= x)
    b = min(t for t in hull if t >= x)
    return hull[a] if a == b else hull[a] + (hull[b] - hull[a]) * (x - a) / (b - a)


def path(points):
    return " -- ".join(f"({float(x):.3f},{y:.3f})" for x, y in points)


def print_hull(terms, beta=Q("0.4"), alpha=Q("0.6")):
    """The graph is drawn through 47 points, and the hull is that of these points."""
    drawn = [Q(i, 40) for i in range(36)] + [Q(i, 100) for i in range(90, 101)]
    graph = [(x, f(terms, x)) for x in drawn]
    lower = lower_hull(graph)
    upper = {x: -y for x, y in lower_hull([(x, -y) for x, y in graph]).items()}
    for colour, a, b in [("orange!45", 0, beta), ("black!8", beta, alpha), ("blue!28", alpha, 1)]:
        xs = [x for x in drawn if a <= x <= b]
        outline = ([(x, height(lower, x)) for x in xs]
                   + [(x, height(upper, x)) for x in reversed(xs)])
        print(rf"\fill[{colour}] {path(outline)} -- cycle;")
    print(rf"\draw[thick] {path(graph)};")
    erasure, coin = float(beta) * f(terms, Q(1)), f(terms, alpha)
    print(rf"\node[fill,inner sep=1.8pt] at ({float(beta)},{erasure:.3f}) {{}};")
    print(rf"\node[fill,circle,inner sep=1.5pt] at ({float(alpha)},{coin:.3f}) {{}};")


def write_approximation():
    plt.rcdefaults()
    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"],
        "font.size": 11,
        "text.hinting": "no_hinting",
        "figure.dpi": 200,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "svg.hashsalt": "approximation",
    })
    blue = "#2563a8"
    grid = [Q(i, 200) for i in range(-200, 201)]
    xs = [float(x) for x in grid]
    vee = [abs(x) for x in xs]
    panels = [("one mutual information", ONE), ("two, as in the table", TWO), ("twelve", TWELVE)]
    figure, axes = plt.subplots(1, 3, figsize=(8.4, 2.7), sharey=True)
    for ax, (title, terms) in zip(axes, panels):
        ys = [f(terms, x) / f(terms, Q(1)) for x in grid]
        ax.fill_between(xs, ys, vee, color=blue, alpha=0.13, linewidth=0)
        ax.plot(xs, ys, color=blue, linewidth=1.8)
        ax.plot(xs, vee, "k--", linewidth=0.9)
        ax.text(0.44, 0.6, "|θ|", ha="center")
        ax.set_title(title, fontsize=11, fontweight="semibold")
        ax.set_xticks([-1, 0, 1])
        ax.set_yticks([0, 1])
        ax.set_xlabel("θ", labelpad=0)
    axes[0].set_ylabel("scaled to height 1", fontsize=9.5)
    figure.tight_layout()
    figure.savefig(Path(__file__).parent / "../figures/approximation.svg", metadata={"Date": None})


if __name__ == "__main__":
    print("% left panel")
    print_hull(ONE)
    print("% right panel")
    print_hull(TWO)
    write_approximation()
