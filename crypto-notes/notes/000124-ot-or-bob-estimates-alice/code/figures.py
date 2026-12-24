#!/usr/bin/env python3
"""Draw the plane of the two ratios: figures/ratios.svg and tex/fig-ratios.tex."""

from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.font_manager import fontManager

NOTE = Path(__file__).resolve().parent.parent
ORANGE, BLUE, GREY = "#d55e00", "#0072b2", "#e6e6e6"

# Rabin's channel after Alice outputs her estimate: (alpha, a, b).
RABIN = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 4))
FLIP = Fraction(1, 8)  # the probability that Bob flips his bit


def add_noise(source, lam):
    """Bob multiplies his sign by a private sign of mean lam."""
    alpha, a, b = source
    return lam * alpha, lam**2 * a, b


def xor(source, j):
    """Each party multiplies its signs from j samples."""
    return tuple(x**j for x in source)


def ratios(source):
    alpha, a, b = source
    return a / alpha, b / alpha


def path(move, source, values):
    """The ratios after move(source, v) for each v, as an array of x and an array of y."""
    source = tuple(map(float, source))
    return np.array([ratios(move(source, v)) for v in values]).T


XMAX, YMAX = 1.9, 1.4
XTICKS, YTICKS = [0, 0.5, 1, 1.5], [0, 0.5, 1]
XLABEL = r"What Alice knows per unit of correlation, $a/\alpha$"
YLABEL = r"What Bob knows per unit of correlation, $b/\alpha$"
NOISY = add_noise(RABIN, 1 - 2 * FLIP)

# The threshold: the product of the ratios is 1.
THRESHOLD = np.linspace(1 / YMAX, XMAX, 300)

# First move: noise of mean from 1 down to 3/4. The arrow stops at the edge of the dot.
NOISE_LINE = path(add_noise, RABIN, np.linspace(1, 0.8, 40))
NOISE_ARROW = path(add_noise, RABIN, [0.81, 0.762])

# Second move: XOR of j samples. Dots mark whole j, and the line joins them.
XOR_LINE = path(xor, NOISY, np.linspace(1, 30, 400))
XOR_DOTS = path(xor, NOISY, range(1, 16))
XOR_ARROWS = [path(xor, NOISY, [j + 0.35, j + 0.6]) for j in (1, 2, 3)]

# Labels as (x, y, text, horizontal alignment, vertical alignment).
REGIONS = [
    (1.42, 1.25, "Plain communication\nstays on this side", "center", "center"),
    (1.7, 0.72, r"$\alpha=\sqrt{ab}$", "center", "center"),
    (1.42, 0.17, "Everything below\nthe curve gives OT", "center", "center"),
    (1.05, 1.01, "Two copies of a public coin", "left", "bottom"),
    (1.05, 0.47, "Rabin's channel", "left", "center"),
]
NOISE_LABEL = (0.9, 0.6, "1. Add noise", "left", "bottom")
XOR_LABEL = (0.47, 0.43, "2. XOR more\nand more pairs", "right", "bottom")


def write_svg(file):
    # The lettering is taken from TrueType files.
    fontManager.ttflist = [f for f in fontManager.ttflist if f.fname.endswith(".ttf")]
    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"],
        "font.size": 10.5,
        "mathtext.fontset": "cm",
        "svg.hashsalt": "ratios",
    })
    fig, ax = plt.subplots(figsize=(6.6, 4.6))

    def label(x, y, text, ha, va, color="black"):
        size = 12 if text.startswith("$") else None
        ax.text(x, y, text, color=color, ha=ha, va=va, fontsize=size)

    def arrow(points, color, width):
        start, end = points.T
        style = dict(arrowstyle="-|>", color=color, lw=width, shrinkA=0, shrinkB=0)
        ax.annotate("", end, start, arrowprops=style)

    ax.fill_between(THRESHOLD, 1 / THRESHOLD, YMAX, color=GREY, lw=0)
    ax.plot(THRESHOLD, 1 / THRESHOLD, color="black", lw=1.4)
    ax.plot(1, 1, "o", color="black")
    for item in REGIONS:
        label(*item)

    ax.plot(*NOISE_LINE, color=ORANGE, lw=1.8)
    arrow(NOISE_ARROW, ORANGE, 1.8)
    label(*NOISE_LABEL, ORANGE)

    ax.plot(*XOR_LINE, color=BLUE, lw=0.8)
    ax.plot(*XOR_DOTS, "o", color=BLUE, ms=4.5, clip_on=False)
    for points in XOR_ARROWS:
        arrow(points, BLUE, 0.8)
    label(*XOR_LABEL, BLUE)

    ax.plot(*map(float, ratios(RABIN)), "o", color="black", zorder=5)

    ax.set(xlim=(0, XMAX), ylim=(0, YMAX), xticks=XTICKS, yticks=YTICKS)
    ax.set_xlabel(XLABEL)
    ax.set_ylabel(YLABEL)
    ax.spines[["top", "right"]].set_visible(False)
    fig.tight_layout()
    fig.savefig(file, metadata={"Date": None})


def write_tikz(file):
    width, height = 11.3, 7.5  # of the axes, in centimetres

    def at(x, y):
        return f"({x / XMAX * width:.2f},{y / YMAX * height:.2f})"

    def curve(xs, ys):
        """The points at least a millimetre apart, with both ends, joined by segments."""
        points = np.array([xs / XMAX * width, ys / YMAX * height]).T
        kept = [0]
        for i in range(1, len(points) - 1):
            if np.linalg.norm(points[i] - points[kept[-1]]) >= 0.1:
                kept.append(i)
        kept.append(len(points) - 1)
        return " -- ".join(at(xs[i], ys[i]) for i in kept)

    def label(x, y, text, ha, va, color="black"):
        sides = ({"bottom": "south"}.get(va), {"left": "west", "right": "east"}.get(ha))
        anchor = " ".join(filter(None, sides)) or "center"
        text = text.replace("\n", r"\\ ")
        return rf"\node[anchor={anchor},align={ha},text={color}] at {at(x, y)} {{{text}}};"

    def dot(x, y, color, radius):
        return rf"\fill[{color}] {at(x, y)} circle ({radius}pt);"

    tip = "-{Triangle[length=%spt,width=%spt]}"
    lines = [
        r"\begin{tikzpicture}[font=\footnotesize,inner sep=0pt,line cap=round,line join=round]",
        *(
            rf"\definecolor{{{name}}}{{HTML}}{{{value[1:].upper()}}}"
            for name, value in (("noise", ORANGE), ("xor", BLUE), ("plain", GREY))
        ),
        rf"\fill[plain] {curve(THRESHOLD, 1 / THRESHOLD)} -- {at(XMAX, YMAX)} -- cycle;",
        rf"\draw[line width=1.1pt,line cap=butt] {curve(THRESHOLD, 1 / THRESHOLD)};",
        rf"\draw[line width=0.6pt,line cap=rect] {at(0, YMAX)} -- {at(0, 0)} -- {at(XMAX, 0)};",
        *(
            rf"\draw[line width=0.6pt] {at(x, 0)} -- +(0,-2.6pt) node[below=3pt] {{{x:.1f}}};"
            for x in XTICKS
        ),
        *(
            rf"\draw[line width=0.6pt] {at(0, y)} -- +(-2.6pt,0) node[left=3pt] {{{y:.1f}}};"
            for y in YTICKS
        ),
        rf"\node[below=16pt] at {at(XMAX / 2, 0)} {{{XLABEL}}};",
        rf"\node[rotate=90,anchor=south,yshift=22pt] at {at(0, YMAX / 2)} {{{YLABEL}}};",
        rf"\draw[noise,line width=1.4pt] {curve(*NOISE_LINE)};",
        rf"\draw[noise,line width=1.4pt,{tip % (5.5, 5)}] {curve(*NOISE_ARROW)};",
        rf"\draw[xor,line width=0.6pt] {curve(*XOR_LINE)};",
        *(rf"\draw[xor,line width=0.6pt,{tip % (4, 3.6)}] {curve(*p)};" for p in XOR_ARROWS),
        *(dot(x, y, "xor", 2.1) for x, y in XOR_DOTS.T),
        dot(1, 1, "black", 2.6),
        dot(*map(float, ratios(RABIN)), "black", 2.6),
        *(label(*item) for item in REGIONS),
        label(*NOISE_LABEL, "noise"),
        label(*XOR_LABEL, "xor"),
        r"\end{tikzpicture}",
    ]
    file.write_text("\n".join(lines) + "\n")


def main():
    assert ratios(RABIN) == (1, Fraction(1, 2))
    assert ratios(NOISY) == (Fraction(3, 4), Fraction(2, 3))
    write_svg(NOTE / "figures/ratios.svg")
    write_tikz(NOTE / "tex/fig-ratios.tex")


if __name__ == "__main__":
    main()
