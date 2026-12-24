"""Draw figures/map.svg, the map of MinRank by number of matrices and rank.

A point (x, y) stands for K = n^x matrices and noise of rank r = n^y.
"""

from pathlib import Path

import matplotlib

matplotlib.use("svg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent.parent / "figures" / "map.svg"


def easy_line(x):
    """K = n/r, that is x + y = 1. MinRank is easy below this line."""
    return 1 - x


def dividing_line(x):
    """K = (n/r)^2, that is x + 2y = 2."""
    return 1 - x / 2


EASY = [(0, 0), (0, easy_line(0)), (1, easy_line(1))]
FEW = [(0, 1), (1, easy_line(1)), (1, dividing_line(1))]
MANY = [(0, 1), (2, 1), (2, dividing_line(2))]

# One case with few matrices, and two cases with many that follow from it.
START = (0.60, 0.58)
LOWER_RANK = (1.99, 0.15)
HIGHER_RANK = (0.36, 0.94)


def is_few(x, y):
    return x < 1 and easy_line(x) < y < dividing_line(x)


def is_many(x, y):
    return dividing_line(x) < y < 1


def draw():
    assert is_few(*START) and is_many(*LOWER_RANK) and is_many(*HIGHER_RANK)

    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"],
        "font.size": 11,
        "svg.hashsalt": "map",
    })
    fig, ax = plt.subplots(figsize=(7.4, 4))
    ax.set(xlim=(0, 2), ylim=(0, 1), aspect="equal")
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_xticks([0, 1, 2], ["$1$", "$n$", "$n^2$"])
    ax.set_yticks([0, 0.5, 1], ["$1$", r"$\sqrt{n}$", "$n$"])
    ax.set_xlabel("number $K$ of matrices (log scale)")
    ax.set_ylabel("rank $r$ of the noise (log scale)")

    for corners, color in [(EASY, "#e2e2e2"), (FEW, "#bfd4f2"), (MANY, "#fbdcb5")]:
        ax.fill(*zip(*corners), facecolor=color, linewidth=0)
    ax.plot([0, 2], [dividing_line(0), dividing_line(2)], color="#333333", linewidth=1.1)

    # The scheme has about n^2/2 matrices at every rank, so it lies at x = 2.
    ax.plot([2, 2], [0, 1], color="#a85a00", linewidth=3.5,
            solid_capstyle="butt", clip_on=False)
    ax.plot(*START, "o", color="#222222", markersize=5)

    center = {"ha": "center", "va": "center"}
    ax.text(0.27, 0.27, "easy", **center)
    ax.text(0.80, 0.41, "if one case with\nfew matrices\nis hard,",
            fontsize=9.5, **center)
    ax.text(1.30, 0.80, "then every case with\nmany matrices is hard", **center)
    ax.text(2.06, 0.50, "the scheme", color="#a85a00", rotation=90, **center)
    ax.text(1.25, 0.10, "not covered", color="#777777", fontsize=10, **center)

    for end, bend in [(LOWER_RANK, -0.22), (HIGHER_RANK, 0.15)]:
        ax.annotate("", xy=end, xytext=START, arrowprops={
            "arrowstyle": "-|>", "color": "#222222", "linewidth": 1.3,
            "connectionstyle": f"arc3,rad={bend}",
        })
    # The axes have equal scales, so the line falls at the angle atan(1/2).
    ax.text(1.36, 0.26, "$K=(n/r)^2$", rotation=-26.57, **center)

    fig.savefig(OUT, bbox_inches="tight", metadata={"Date": None, "Creator": None})


if __name__ == "__main__":
    draw()
