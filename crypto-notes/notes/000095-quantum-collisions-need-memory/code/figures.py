#!/usr/bin/env python3
"""Draws the figures: figures/tradeoff.svg, figures/waves.svg and tex/fig-waves.tex."""
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NOTE = Path(__file__).resolve().parent.parent
ORANGE, BLUE = "#d55e00", "#0072b2"
WAVES = [(1e12, "a trillion", ORANGE), (1e6, "a million", BLUE)]  # size at theta = i, its name, colour
WAVE_RANGE, SIZE_RANGE = 1.15, 3e12  # the vertical axes reach +-WAVE_RANGE and SIZE_RANGE

plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"],
    "font.size": 10.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "semibold",
    "axes.spines.top": False,
    "axes.spines.right": False,
    "svg.hashsalt": "figures",
})


def save(fig, path):
    fig.savefig(NOTE / path, metadata={"Date": None})


def tradeoff():
    """Queries against memory. The coordinates are the exponents s and t in S = N^s, T = N^t."""

    def queries(s):
        return max((1 - s) / 2, 1 / 3)  # T^2 S = N, down to the cube root

    fig, ax = plt.subplots(figsize=(6.4, 3.4))
    bottom, corners = 0.26, [0, 1 / 3, 1 / 2]
    ax.fill_between([0, 1 / 2], bottom, 1 / 3, color="#e6e6e6", linewidth=0)
    ax.fill([0, 1 / 3, 0], [1 / 3, 1 / 3, queries(0)], color="#bfe0f5", linewidth=0)
    ax.plot(corners, [queries(s) for s in corners], color="black", linewidth=2.2)
    ax.scatter(corners[:2], [queries(s) for s in corners[:2]], s=36, color="black", zorder=5, clip_on=False)
    ax.text(0.012, 0.507, "Pollard's rho method (classical)", va="bottom")
    ax.text(0.185, 0.418, "a table and Grover's search: $T^2S=N$", va="bottom")
    ax.text(0.09, 0.385, "impossible,\nby this note", ha="center", va="center")
    ax.text(0.25, 0.296, "known to be impossible with any memory", ha="center", va="center")
    ax.set(xlim=(0, 1 / 2), ylim=(bottom, 0.54), xlabel="Memory $S$", ylabel="Queries $T$")
    ax.set_xticks([0, 1 / 3], ["tiny", "$N^{1/3}$"])
    ax.set_yticks([1 / 3, 1 / 2], ["$N^{1/3}$", r"$\sqrt{N}$"])
    fig.tight_layout()
    save(fig, "figures/tradeoff.svg")


def slope(size):
    """The slope m at 0 of the wave sin(m theta) that has this size at theta = i."""
    return np.arcsinh(size)


def waves():
    """sin(m theta) for real and for imaginary theta, where |sin(m i rho)| = sinh(m rho)."""
    fig = plt.figure(figsize=(7.2, 2.9), layout="constrained")
    grid = fig.add_gridspec(2, 2, wspace=0.08)
    right = fig.add_subplot(grid[:, 1])
    theta, rho = np.linspace(0, 1, 600), np.linspace(0.001, 1, 400)
    for row, (size, name, color) in enumerate(WAVES):
        m = slope(size)
        left = fig.add_subplot(grid[row, 0])
        left.plot(theta, np.sin(m * theta), color=color, linewidth=1.8)
        left.set(xlim=(0, 1), ylim=(-WAVE_RANGE, WAVE_RANGE), yticks=[-1, 1])
        left.set_ylabel(f"slope\n{m:.1f}", color=color, rotation=0, va="center", labelpad=20)
        if row == 0:
            left.set_title("Two sine waves")
            left.set_xticks([])
            left.spines["bottom"].set_visible(False)
        else:
            left.set_xticks([0, 1])
            left.set_xlabel(r"real $\theta$", labelpad=-8)
        right.plot(rho, np.sinh(m * rho), color=color, linewidth=1.8)
        right.scatter([1], [size], s=24, color=color, zorder=5, clip_on=False)
        right.text(1.04, size, name, color=color, va="center")
    right.set(xlim=(0, 1), yscale="log", ylim=(1, SIZE_RANGE), title="Their sizes off the real line")
    right.minorticks_off()
    right.set_xticks([0, 1], ["0", "$i$"])
    right.set_yticks([1, 1e6, 1e12], ["1", "$10^6$", "$10^{12}$"])
    right.set_xlabel(r"imaginary $\theta$", labelpad=-8)
    save(fig, "figures/waves.svg")


def waves_tikz():
    """The same figure as TikZ text for the paper. Lengths are in millimetres."""
    width, height, gap, right, tick = 50, 21.7, 3.3, 65, 1  # right: where the second panel starts
    total = 2 * height + gap

    def path(xs, ys):
        points = [f"({x:.2f},{y:.2f})" for x, y in zip(xs, ys)]
        return " --\n  ".join(" -- ".join(points[i:i + 6]) for i in range(0, len(points), 6))

    def size_y(size):
        return total * np.log(size) / np.log(SIZE_RANGE)

    def ytick(x, y, label):
        return rf"\draw[frame] ({x:.2f},{y:.2f}) -- +({-tick},0) node[left] {{{label}}};"

    def xaxis(x, title, label, last):
        middle = x + width / 2
        return [
            rf"\draw[frame] ({x:.2f},0) -- +({width},0);",
            rf"\draw[frame] ({x:.2f},0) -- +(0,{-tick}) node[below] {{$0$}};",
            rf"\draw[frame] ({x + width:.2f},0) -- +(0,{-tick}) node[below] {{{last}}};",
            rf"\node[below] at ({middle:.2f},{-tick}) {{{label}}};",
            rf"\node[above,font=\footnotesize\bfseries] at ({middle:.2f},{total:.2f}) {{{title}}};",
        ]

    out = [r"\begin{tikzpicture}[x=1mm,y=1mm,font=\footnotesize,inner sep=2pt,line join=round,",
           r"  frame/.style={line width=.6pt,line cap=rect},curve/.style={line width=1.4pt}]"]
    theta = np.linspace(0, 1, 301)
    for row, (size, name, color) in enumerate(WAVES):
        m, bottom = slope(size), (1 - row) * (height + gap)
        middle, scale = bottom + height / 2, height / (2 * WAVE_RANGE)
        rho = np.linspace(np.arcsinh(1) / m, 1, 101)  # from the point where the size passes 1
        out += [
            rf"\definecolor{{wave}}{{HTML}}{{{color[1:].upper()}}}",
            rf"\draw[curve,wave] {path(width * theta, middle + scale * np.sin(m * theta))};",
            rf"\node[wave,left,align=center] at (-7,{middle:.2f}) {{slope\\${m:.1f}$}};",
            rf"\draw[curve,wave] {path(right + width * rho, size_y(np.sinh(m * rho)))};",
            rf"\fill[wave] ({right + width},{size_y(size):.2f}) circle[radius=.8] node[right=1.2mm] {{{name}}};",
            rf"\draw[frame] (0,{bottom:.2f}) -- +(0,{height});",
            ytick(0, middle - scale, "$-1$"),
            ytick(0, middle + scale, "$1$"),
        ]
    out.append(rf"\draw[frame] ({right},0) -- +(0,{total:.2f});")
    out += [ytick(right, size_y(size), label) for size, label in [(1, "$1$"), (1e6, "$10^6$"), (1e12, "$10^{12}$")]]
    out += xaxis(0, "Two sine waves", r"real $\theta$", "$1$")
    out += xaxis(right, "Their sizes off the real line", r"imaginary $\theta$", "$i$")
    out.append(r"\end{tikzpicture}")
    (NOTE / "tex/fig-waves.tex").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    tradeoff()
    waves()
    waves_tikz()
