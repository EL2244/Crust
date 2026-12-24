"""Draws Figure 1 from square.out, as ../figures/square.svg and ../tex/fig-square.tex."""

from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Rectangle

HERE = Path(__file__).resolve().parent
BLUE, PALE_BLUE, ORANGE = "#0072b2", "#bbddf2", "#d55e00"
GRID_GREY, LINE_GREY, TEXT_GREY = "#bbbbbb", "#777777", "#555555"

# The addition table of the field with Q elements, in which addition is XOR.
Q, SYMBOL, CHECK = 8, 5, ((0, 1), (0, 3), (2, 1), (2, 3))
STAR_LABEL, CHECK_LABEL = "The equations of one variable", "A parity check"

# The ranks that square.rs printed, against the fraction of flipped sums.
TICKS = [Fraction(i, 16) for i in range(6)]
RANK_STEP, X_MAX, Y_MAX = 256, 0.325, 860


def table_cells():
    """Every cell as (row, column, symbol), once CHECK is seen to be a parity check."""
    variables = [v for a, b in CHECK for v in (("row", a), ("column", b), ("symbol", a ^ b))]
    assert all(variables.count(v) == 2 for v in variables)
    return [(a, b, a ^ b) for a in range(Q) for b in range(Q)]


def read_ranks():
    """The number of equations, the rank for uniform bits, and (fraction flipped, rank) pairs."""
    sizes, _, *runs, uniform = (HERE / "square.out").read_text().splitlines()
    equations = int(sizes.split()[0])
    pairs = [map(int, run.split()) for run in runs]
    return equations, int(uniform.split()[1]), [(f / equations, r) for f, r in pairs]


def draw_table(ax):
    for a, b, symbol in table_cells():
        colour = PALE_BLUE if symbol == SYMBOL else "white"
        ax.add_patch(Rectangle((b, a), 1, 1, fc=colour, ec=GRID_GREY, lw=0.6))
        ax.text(b + 0.5, a + 0.54, str(symbol), ha="center", va="center")
    for a, b in CHECK:
        ax.add_patch(Rectangle((b + 0.05, a + 0.05), 0.9, 0.9, fill=False, ec=ORANGE, lw=2))
    ax.set(xlim=(-0.05, Q + 0.05), ylim=(Q + 0.05, -0.05), aspect="equal")
    ax.axis("off")
    ax.legend(
        handles=[
            Patch(fc=PALE_BLUE, label=STAR_LABEL),
            Patch(fill=False, ec=ORANGE, lw=2, label=CHECK_LABEL),
        ],
        loc="upper left",
        bbox_to_anchor=(-0.03, 0),
        frameon=False,
        handlelength=1,
        handleheight=1.1,
    )


def draw_ranks(ax):
    equations, uniform, points = read_ranks()
    ax.axhline(uniform, color=LINE_GREY, lw=1, ls="--")
    ax.text(0.004, uniform + 16, "Random bits", color=TEXT_GREY)
    ax.scatter(*zip(*points), s=18, color=BLUE, zorder=3, clip_on=False)
    ax.text(0.108, 360, "Noisy sums", color=BLUE)
    ax.set_xticks([float(t) for t in TICKS], [str(t) for t in TICKS])
    ax.set_yticks(range(0, uniform + 1, RANK_STEP))
    ax.set(xlim=(0, X_MAX), ylim=(0, Y_MAX))
    ax.set(xlabel=f"Fraction of the {equations} sums flipped", ylabel="Rank")
    ax.spines[["top", "right"]].set_visible(False)


def tikz_table():
    """One unit is one cell, and rows run downwards."""
    lines = [r"\begin{scope}[shift={(0.5cm,7cm)},x=0.68cm,y=-0.68cm]"]
    for a, b, symbol in table_cells():
        if symbol == SYMBOL:
            lines.append(rf"\fill[sqpale] ({b},{a}) rectangle ++(1,1);")
    lines.append(
        rf"\foreach \k in {{0,...,{Q}}}"
        rf"{{\draw[sqgrid,line cap=rect] (\k,0) -- (\k,{Q}) (0,\k) -- ({Q},\k);}}"
    )
    for a, b, symbol in table_cells():
        lines.append(rf"\node at ({b + 0.5},{a + 0.5}) {{${symbol}$}};")
    frame = "sqorange,line width=1.6pt"
    for a, b in CHECK:
        lines.append(rf"\draw[{frame}] ({b + 0.05:.2f},{a + 0.05:.2f}) rectangle ++(0.9,0.9);")
    for row, style, label in (
        (Q + 0.6, r"\fill[sqpale]", STAR_LABEL),
        (Q + 1.3, rf"\draw[{frame}]", CHECK_LABEL),
    ):
        lines.append(rf"{style} (0.05,{row - 0.2:.2f}) rectangle ++(0.4,0.4);")
        lines.append(rf"\node[anchor=mid west] at (0.65,{row:.2f}) {{{label}}};")
    return lines + [r"\end{scope}"]


def tikz_ranks():
    """One unit is the distance between two ticks, on both axes."""
    equations, uniform, points = read_ranks()

    def at(fraction, rank):
        return f"({float(fraction / TICKS[1]):.2f},{rank / RANK_STEP:.2f})"

    lines = [
        r"\begin{scope}[shift={(8.45cm,1.2cm)},x=1.44cm,y=1.745cm]",
        rf"\draw[line width=0.6pt] {at(0, Y_MAX)} -- (0,0) -- {at(X_MAX, 0)};",
        rf"\draw[sqline,line width=0.8pt,dashed] {at(0, uniform)} -- {at(X_MAX, uniform)};",
    ]
    for t in TICKS:
        lines.append(
            rf"\draw[line width=0.6pt] {at(t, 0)} -- ++(0,-3pt)"
            rf" node[anchor=base,yshift=-10pt] {{${t}$}};"
        )
    for r in range(0, uniform + 1, RANK_STEP):
        lines.append(rf"\draw[line width=0.6pt] {at(0, r)} -- ++(-3pt,0) node[left] {{${r}$}};")
    for point in points:
        lines.append(rf"\fill[sqblue] {at(*point)} circle[radius=2.1pt];")
    label = "anchor=base west,inner sep=0pt"
    lines += [
        rf"\node[{label},sqtext] at {at(0.004, uniform + 16)} {{Random bits}};",
        rf"\node[{label},sqblue] at {at(0.108, 360)} {{Noisy sums}};",
        rf"\node[anchor=base,yshift=-1cm] at {at(X_MAX / 2, 0)}"
        rf" {{Fraction of the ${equations}$ sums flipped}};",
        rf"\node[rotate=90,anchor=base,yshift=1cm] at {at(0, Y_MAX / 2)} {{Rank}};",
    ]
    return lines + [r"\end{scope}"]


def tikz_figure():
    colours = {
        "sqblue": BLUE,
        "sqpale": PALE_BLUE,
        "sqorange": ORANGE,
        "sqgrid": GRID_GREY,
        "sqline": LINE_GREY,
        "sqtext": TEXT_GREY,
    }
    lines = [r"\begin{tikzpicture}[font=\small]"]
    lines += [rf"\definecolor{{{k}}}{{HTML}}{{{v[1:].upper()}}}" for k, v in colours.items()]
    lines.append(r"\useasboundingbox (0,0) rectangle (\textwidth,7.5cm);")
    lines += tikz_table() + tikz_ranks() + [r"\end{tikzpicture}%"]
    return "\n".join(lines) + "\n"


def main():
    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["Inter", "DejaVu Sans"],
            "svg.hashsalt": "square",
        }
    )
    fig = plt.figure(figsize=(8, 3.7))
    draw_table(fig.add_axes((0.02, 0.2, 0.36, 0.735)))
    draw_ranks(fig.add_axes((0.52, 0.16, 0.46, 0.78)))
    fig.savefig(HERE / "../figures/square.svg", metadata={"Date": None})
    (HERE / "../tex/fig-square.tex").write_text(tikz_figure())


if __name__ == "__main__":
    main()
