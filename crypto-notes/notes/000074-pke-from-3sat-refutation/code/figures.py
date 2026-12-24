"""Draws the map of hypotheses: figures/hypotheses.svg and tex/fig-hypotheses.tex.

A point (x, y) is the hypothesis that circuits of size 2^(n^y) cannot refute
random formulas with n^x clauses. The row y = 0 stands for polynomial size.
"""
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.font_manager import fontManager

NOTE = Path(__file__).resolve().parent.parent

DENSE = (1.499, 0.0)   # n^1.499 clauses, polynomial size
SPARSE = (1.0, 0.51)   # n^(1+o(1)) clauses, size 2^(n^0.51)
THRESHOLD = 0.5        # any exponent above 1/2 can replace 0.51
LINEAR = 0.94          # where Cn clauses are drawn, to the left of n^(1+o(1))
RIGHT = 1.56           # right edge of the map

BLUE, DARK_BLUE, GREY = "#0072b2", "#004f7c", "#444444"
FALSE_FILL, COVERED_FILL, DIAGONAL = "#e3e3e3", "#b5d8ee", "#777777"


def clauses(y):
    """Known algorithms refute n^(3/2 - eps) clauses in time 2^(n^(2 eps + o(1)))."""
    return 1.5 - y / 2


FALSE = [(clauses(1), 1), (clauses(0), 0), (RIGHT, 0), (RIGHT, 1)]
COVERED = [(SPARSE[0], THRESHOLD), (SPARSE[0], 1), (clauses(THRESHOLD), THRESHOLD)]
ARROW = [(1.435, 0.06), (1.493, 0.008)]

# x, y, text, colour, bold, horizontal and vertical alignment
LABELS = [
    (1.39, 0.72, "False:\nknown algorithms refute", GREY, False, "center", "center"),
    (1.012, 0.535, "Encryption exists,\nand LPN is hard", DARK_BLUE, True, "left", "bottom"),
    (1.14, 0.29, "Plausible, but not covered here", GREY, False, "center", "center"),
    (0.953, 0.03, "Feige's hypothesis", "#000000", False, "left", "bottom"),
    (1.432, 0.045, "Encryption exists", DARK_BLUE, True, "right", "bottom"),
]
X_TICKS = [(LINEAR, "$Cn$"), (1, "$n^{1+o(1)}$")] + [(1 + k / 10, f"$n^{{1.{k}}}$") for k in range(1, 6)]
Y_TICKS = [(0, "polynomial"), (0.25, "$2^{n^{1/4}}$"), (0.5, "$2^{n^{1/2}}$"), (0.75, "$2^{n^{3/4}}$"), (1, "$2^{n}$")]
X_LABEL = "Number of clauses on $n$ variables"
Y_LABEL = "Circuit size assumed too small to refute"


def svg():
    # The lettering is set from TrueType fonts only.
    fontManager.ttflist = [f for f in fontManager.ttflist if f.fname.endswith(".ttf")]
    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"],
        "font.size": 11,
        "svg.hashsalt": "hypotheses",
    })
    fig, ax = plt.subplots(figsize=(7.4, 4.3))

    ax.fill(*zip(*FALSE), color=FALSE_FILL, linewidth=0)
    ax.fill(*zip(*COVERED), color=COVERED_FILL, linewidth=0)
    ax.plot([clauses(1), clauses(0)], [1, 0], color=DIAGONAL, linewidth=1)

    ax.scatter(*zip(SPARSE, DENSE), s=70, color=BLUE, zorder=5, clip_on=False)
    ax.scatter([LINEAR], [0], s=70, facecolor="white", edgecolor="black", zorder=5, clip_on=False)

    for x, y, text, colour, bold, ha, va in LABELS:
        ax.text(x, y, text, color=colour, weight="bold" if bold else "normal", ha=ha, va=va)
    ax.annotate("", xy=ARROW[1], xytext=ARROW[0],
                arrowprops={"arrowstyle": "->", "color": BLUE, "linewidth": 1.2})

    ax.set_xlim(LINEAR, RIGHT)
    ax.set_ylim(0, 1)
    ax.set_xticks(*zip(*X_TICKS), fontsize=12)
    ax.set_yticks(*zip(*Y_TICKS), fontsize=12)
    ax.tick_params(pad=6)
    ax.set_xlabel(X_LABEL)
    ax.set_ylabel(Y_LABEL)
    ax.spines[["top", "right"]].set_visible(False)
    fig.tight_layout()

    fig.savefig(NOTE / "figures" / "hypotheses.svg", metadata={"Date": None})


def tikz():
    width, height = 10.7, 6.2   # the axes, in cm

    def at(x, y):
        return f"({(x - LINEAR) / (RIGHT - LINEAR) * width:.2f},{y * height:.2f})"

    def path(points):
        return " -- ".join(at(*p) for p in points)

    def rgb(colour):
        r, g, b = (int(colour[i:i + 2], 16) for i in (1, 3, 5))
        return f"{{rgb,255:red,{r};green,{g};blue,{b}}}"

    anchors = {("center", "center"): "center", ("left", "bottom"): "south west", ("right", "bottom"): "south east"}
    out = [r"\begin{tikzpicture}[font=\footnotesize,every node/.style={inner sep=0pt}]",
           rf"\fill[fill={rgb(FALSE_FILL)}] {path(FALSE)} -- cycle;",
           rf"\fill[fill={rgb(COVERED_FILL)}] {path(COVERED)} -- cycle;",
           rf"\draw[draw={rgb(DIAGONAL)},line width=0.7pt] {path([(clauses(1), 1), (clauses(0), 0)])};",
           rf"\draw[line width=0.55pt,line cap=rect] {path([(LINEAR, 1), (LINEAR, 0), (RIGHT, 0)])};"]
    for x, text in X_TICKS:
        out.append(rf"\draw[line width=0.55pt] {at(x, 0)} -- ++(0,-0.09) node[anchor=base,yshift=-0.4cm] {{{text}}};")
    for y, text in Y_TICKS:
        out.append(rf"\draw[line width=0.55pt] {at(LINEAR, y)} -- ++(-0.09,0) node[left=0.13cm] {{{text}}};")
    out.append(rf"\node[anchor=base] at ({width / 2:.2f},-1.05) {{{X_LABEL}}};")
    out.append(rf"\node[rotate=90,anchor=base] at (-1.98,{height / 2:.2f}) {{{Y_LABEL}}};")
    for x, y, text, colour, bold, ha, va in LABELS:
        font = r"\scriptsize\bfseries" if bold else r"\scriptsize"
        lines = text.replace("\n", r"\\")
        out.append(rf"\node[text={rgb(colour)},anchor={anchors[ha, va]},align={ha},font={font}] at {at(x, y)} {{{lines}}};")
    out.append(rf"\draw[color={rgb(BLUE)},line width=0.8pt,-{{Straight Barb[length=1.1mm]}},shorten <=1.4pt,shorten >=1.4pt] {path(ARROW)};")
    for point in (SPARSE, DENSE):
        out.append(rf"\fill[fill={rgb(BLUE)}] {at(*point)} circle[radius=0.115];")
    out.append(rf"\filldraw[fill=white,line width=0.7pt] {at(LINEAR, 0)} circle[radius=0.1];")
    out.append(r"\end{tikzpicture}")
    (NOTE / "tex" / "fig-hypotheses.tex").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    svg()
    tikz()
