"""Writes the two figures: as svg with a title for the README, and as TikZ text for the paper.

The labels of the svg files are set in the font Inter if it is installed.
"""
from pathlib import Path
from textwrap import fill

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import PercentFormatter

from five_parties import FIELD, P, prediction, xor_is_zero

NOTE = Path(__file__).resolve().parent.parent
BLUE, ORANGE = "#0072b2", "#d55e00"
TITLE = {"fontsize": 10.5, "fontweight": "semibold"}
STEPS = 720  # the circle is cut into this many equal steps
TERMS = (1, 2, 4, 8)
LOW, HIGH, TICKS = 0.37, 0.63, (0.4, 0.5, 0.6)  # the probability axis


def density_of_sum(terms):
    """The density of a sum of terms uniform on the right half circle; 1 is the uniform density."""
    distance = np.minimum(np.arange(STEPS), STEPS - np.arange(STEPS))  # from the point 0, in steps
    half = (distance < STEPS // 4) + 0.5 * (distance == STEPS // 4)
    return STEPS * np.fft.ifft(np.fft.fft(half / half.sum()) ** terms).real


def outer_radius(terms):
    """The outer edge of the ring around the unit circle, at each step."""
    return 1 + 0.3 * density_of_sum(terms)


def ring_label(terms):
    return "1 term" if terms == 1 else f"sum of {terms} terms"


def fading(title):
    fig, axes = plt.subplots(1, 4, figsize=(7.4, 2.5))
    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.82, wspace=0.05)
    circle = np.exp(2j * np.pi * np.arange(STEPS + 1) / STEPS)
    for ax, terms in zip(axes, TERMS):
        radius = outer_radius(terms)
        outer = circle * np.append(radius, radius[0])
        ring = np.concatenate([outer, circle[::-1]])
        ax.fill(ring.real, ring.imag, color=BLUE, linewidth=0)
        ax.plot(circle.real, circle.imag, color="black", linewidth=0.7)
        ax.plot([0.9, 1], [0, 0], [-1, -0.9], [0, 0], color="black", linewidth=0.7)
        ax.text(0.84, 0, "0", ha="right", va="center")
        ax.text(-0.84, 0, "$p/2$", ha="left", va="center")
        ax.text(0, -1.95, ring_label(terms), ha="center", va="center")
        ax.set(xlim=(-1.7, 1.7), ylim=(-2.15, 1.7), aspect="equal")
        ax.axis("off")
    fig.suptitle(title, **TITLE)
    return fig


def squares(exact, title):
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.4, 3.3), sharey=True)
    left.scatter(FIELD, exact, s=3, color=BLUE, linewidth=0)
    left.set_xlabel("secret $s$")
    left.set_ylabel("probability that the XOR\nof the five leaked bits is 0")
    half = FIELD[: P // 2 + 1]  # s and -s give the same point
    right.scatter(half**2 % P, exact[half], s=4, color=BLUE, linewidth=0, label="exact value")
    right.plot(FIELD, prediction(FIELD), color=ORANGE, linewidth=1.2, label="predicted from\nthe relation")
    right.set_xlabel(f"the same points, plotted against $s^2$ mod {P}")
    right.legend(loc="upper center", frameon=False, fontsize=9, markerscale=2.5, handlelength=1.2)
    left.set(ylim=(LOW, HIGH), yticks=TICKS)
    left.yaxis.set_major_formatter(PercentFormatter(1, decimals=0))
    for ax in (left, right):
        ax.set_xlim(0, P)
        ax.spines[["top", "right"]].set_visible(False)
    fig.suptitle(title, **TITLE)
    fig.tight_layout()
    return fig


def picture(lines):
    """A TikZ picture with lengths in millimetres."""
    colours = [rf"\definecolor{{{name}}}{{HTML}}{{{value[1:].upper()}}}"
               for name, value in (("figblue", BLUE), ("figorange", ORANGE))]
    begin = r"\begin{tikzpicture}[x=1mm,y=1mm,font=\footnotesize,line width=0.55pt]"
    return "\n".join([begin, *colours, *lines, r"\end{tikzpicture}"]) + "\n"


def wrap(line):
    return fill(line, 110, break_long_words=False, break_on_hyphens=False)


def fading_tikz():
    unit, spacing = 10, 36.3  # the radius of a circle and the distance between two centres
    edges = [k * STEPS // 4 + d for k in (1, 3) for d in (-1, 1)]  # both sides of the ends of the half circle
    steps = sorted({*range(0, STEPS, 6), *edges})
    lines = []
    for place, terms in enumerate(TERMS):
        radius = unit * outer_radius(terms)
        outer = " -- ".join(f"({360 * k / STEPS:g}:{radius[k]:.2f})" for k in steps)
        lines += [
            rf"\begin{{scope}}[xshift={place * spacing:.2f}mm]",
            wrap(rf"\fill[figblue,even odd rule] {outer} -- cycle (0,0) circle[radius={unit}];"),
            rf"\draw (0,0) circle[radius={unit}] ({0.9 * unit:g},0) -- ({unit},0) ({-unit},0) -- ({-0.9 * unit:g},0);",
            rf"\node[left,inner sep=0] at ({0.84 * unit:g},0) {{$0$}};",
            rf"\node[right,inner sep=0] at ({-0.84 * unit:g},0) {{$p/2$}};",
            rf"\node at (0,{-1.95 * unit:g}) {{{ring_label(terms)}}};",
            rf"\path ({-1.7 * unit:g},{-2.15 * unit:g}) rectangle ({1.7 * unit:g},{1.7 * unit:g});",
            r"\end{scope}",
        ]
    return picture(lines)


def squares_tikz(exact):
    width, height, spacing = 60, 46, 68  # the size of a panel and the distance between the two

    def x(value):
        return width * value / P

    def y(probability):
        return height * (probability - LOW) / (HIGH - LOW)

    def dots(values, probabilities, radius):
        points = ", ".join(f"{x(a):.2f}/{y(b):.2f}" for a, b in zip(values, probabilities))
        return wrap(rf"\foreach \a/\b in {{{points}}} \fill[figblue] (\a,\b) circle[radius={radius}pt];")

    def axes(label):
        lines = [rf"\draw (0,{height}) -- (0,0) -- ({width},0);"]
        lines += [rf"\draw ({x(v):.2f},0) -- +(0,-1) node[below,inner sep=2pt] {{${v}$}};" for v in range(0, P, 200)]
        lines += [rf"\draw (0,{y(v):.2f}) -- +(-1,0);" for v in TICKS]
        return lines + [rf"\node[anchor=base] at ({width / 2:g},-9.5) {{{label}}};"]

    half = FIELD[: P // 2 + 1]  # s and -s give the same point
    thinned = np.append(FIELD[::8], FIELD[-1])
    curve = " -- ".join(f"({x(a):.2f},{y(b):.2f})" for a, b in zip(thinned, prediction(thinned)))
    return picture([
        dots(FIELD, exact, 0.7),
        *axes("secret $s$"),
        *[rf"\node[left,inner sep=2pt] at (-1,{y(v):.2f}) {{{100 * v:.0f}\%}};" for v in TICKS],
        rf"\node[rotate=90,align=center] at (-14,{height / 2:g}) "
        r"{probability that the XOR\\ of the five leaked bits is $0$};",
        rf"\begin{{scope}}[xshift={spacing}mm]",
        dots(half**2 % P, exact[half], 0.8),
        wrap(rf"\draw[figorange,line width=0.95pt,line join=round] {curve};"),
        *axes(rf"the same points, plotted against $s^2 \bmod {P}$"),
        rf"\fill[figblue] (20,{height - 3}) circle[radius=2pt];",
        rf"\node[right] at (22,{height - 3}) {{exact value}};",
        rf"\draw[figorange,line width=0.95pt] (18,{height - 9.5}) -- +(4,0);",
        rf"\node[right,align=left] at (22,{height - 9.5}) {{predicted from\\ the relation}};",
        r"\end{scope}",
    ])


def save(name, for_readme, for_paper):
    for_readme.savefig(NOTE / "figures" / f"{name}.svg", metadata={"Date": None})
    (NOTE / "tex" / f"fig-{name}.tex").write_text(for_paper)


def main():
    plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "svg.hashsalt": "shamir"})
    title = "Where a sum can lie, given that each random term is in the right half of the circle\n(thicker is likelier)"
    save("fading", fading(title), fading_tikz())
    exact = xor_is_zero()
    assert np.allclose(exact, exact[-FIELD])
    title = f"An attack on the squares of five shares (threshold 3, modulo {P})"
    save("squares", squares(exact, title), squares_tikz(exact))


if __name__ == "__main__":
    main()
