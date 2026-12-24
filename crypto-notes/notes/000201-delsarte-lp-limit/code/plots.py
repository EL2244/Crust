#!/usr/bin/env python3
"""Draws figures/curve.svg and figures/ripples.svg.

Usage: python3 plots.py
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from figures import curve, h, mrrw2, optimum

HERE = Path(__file__).resolve().parent
BLUE, ORANGE, GREEN, GREY = "#0072b2", "#d55e00", "#007a55", "#666666"
LIMIT = {"color": BLUE, "lw": 2}
MRRW = {"color": ORANGE, "lw": 1.4, "ls": "--"}
RECENT = {"color": GREEN, "ls": "", "marker": "D", "mfc": "none", "mew": 1.4, "zorder": 5}

plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "svg.hashsalt": "000200",
                     "axes.spines.top": False, "axes.spines.right": False})


def save(fig, name):
    fig.tight_layout()
    fig.savefig(HERE.parent / "figures" / name, metadata={"Date": None})


def draw_curve():
    deltas = [.001, .003] + [i / 200 for i in range(1, 100)]
    x = [0] + deltas + [.5]
    limit, greedy, classical = ([1] + [f(d) for d in deltas] + [0] for f in (curve, lambda d: 1 - h(d), mrrw2))
    recent = dict(np.loadtxt(HERE / "recent.out", skiprows=1, usecols=(0, 4)))

    fig, ax = plt.subplots(figsize=(7.2, 4.2))
    handles = [
        *ax.plot(x, classical, label="1977 bound", zorder=3, **MRRW),
        *ax.plot(recent.keys(), recent.values(), label="Gay–Jeronimo–Liu, 2026\n(we sampled three points)", **RECENT),
        *ax.plot(x, limit, label="Limit of the program", **LIMIT),
        ax.fill_between(x, greedy, limit, color=BLUE, alpha=.09, lw=0, label="Where the true rate may lie"),
        *ax.plot(x, greedy, color=GREY, lw=1.4, label="Greedy codes"),
    ]
    ax.plot(.5 - 1 / np.pi, .5, "ko", ms=4, zorder=4)
    ax.text(.188, .515, "(1/2 − 1/π, 1/2)")
    ax.set(xlim=(0, .5), ylim=(0, 1), xlabel="Minimum distance δ, as a fraction of the length", ylabel="Rate")
    ax.legend(handles=handles, loc="lower left", frameon=False, fontsize=9)

    inset = ax.inset_axes([.7, .56, .29, .41])
    near = np.linspace(.246, .254, 9)
    bounds = (mrrw2, MRRW), (curve, LIMIT)
    for f, style in bounds:
        inset.plot(near, [f(d) for d in near], **style)
    for f, style in bounds:
        inset.plot(.25, f(.25), "o", ms=4, color=style["color"])
        inset.plot([near[0], .25], [f(.25)] * 2, ":", color=GREY, lw=.6)
    inset.plot(.25, recent[.25], ms=8, **RECENT)
    inset.set(xlim=(near[0], near[-1]), ylim=(.342, .361), yticks=[round(f(.25), 4) for f, _ in bounds[::-1]])
    inset.set_xticks([.25], ["1/4"])
    inset.tick_params(labelsize=9)
    inset.spines[:].set_visible(True)
    inset.text(.2537, .3587, "Magnified", ha="right", fontsize=9)
    save(fig, "curve.svg")


def draw_ripples():
    weights, ratios = optimum()[2].T
    fig, ax = plt.subplots(figsize=(7.2, 3))
    ax.bar(weights, ratios, width=2, color=BLUE, label="The program's optimum")
    ax.axhline(1, label="A random code", **MRRW)
    ax.set(xlim=(180, 420), ylim=(0, 15), xlabel="Distance between two words",
           ylabel="Count, divided by the bell curve")
    ax.legend(loc="upper center", ncols=2, frameon=False)
    save(fig, "ripples.svg")


if __name__ == "__main__":
    draw_curve()
    draw_ripples()
