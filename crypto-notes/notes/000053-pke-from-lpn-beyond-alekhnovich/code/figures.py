"""Write the figure of sparse noise and border noise, as svg and as TikZ.

Each row shows the first three of 60 random binary matrices and the sum of
all 60 modulo 2.
"""

from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import PathPatch, Rectangle
from matplotlib.path import Path as Outline

NOTE = Path(__file__).resolve().parent.parent

N = 20        # side of a matrix
TERMS = 60    # matrices in each sum
RATE = 0.03   # probability of a 1 in a sparse matrix
ARM = 3       # rows in the top arm and columns in the left arm of the border
SEED = 3

# One unit of length is one cell of a matrix, and y grows downwards.
COLUMNS = (0, 27, 54, 95)          # left edges of the four matrices of a row
SIGNS = (23.5, 50.5, 84.5)         # centres of the signs between them
LABEL = -3                         # right edge of the label of a row
LEFT, RIGHT, TOP, BOTTOM = -16, 117, -2, 47
CELL, BORDER, FRAME = "27364b", "f9dcb8", "555555"


def rank_mod_2(matrix):
    rows = [int("".join(str(bit) for bit in row), 2) for row in matrix]
    rank = 0
    while rows:
        pivot = rows.pop()
        if pivot:
            rank += 1
            low = pivot & -pivot
            rows = [row ^ pivot if row & low else row for row in rows]
    return rank


def sample():
    """Return the border, the sparse matrices and the border matrices."""
    rng = np.random.default_rng(SEED)
    border = np.zeros((N, N), dtype=int)
    border[:ARM, :] = 1
    border[:, :ARM] = 1
    sparse = [(rng.random((N, N)) < RATE).astype(int) for _ in range(TERMS)]
    bordered = [rng.integers(0, 2, (N, N)) * border for _ in range(TERMS)]
    return border, sparse, bordered


def shown(terms):
    """Return the left edge and the matrix for the four matrices of a row."""
    return zip(COLUMNS, terms[:3] + [sum(terms) % 2])


def cells(ax, matrix, x, y, colour):
    """Fill one unit square for each 1, with the top left corner at (x, y)."""
    squares = [
        Outline(Outline.unit_rectangle().vertices + (x + j, y + i), closed=True)
        for i, j in np.argwhere(matrix)
    ]
    ax.add_patch(PathPatch(Outline.make_compound_path(*squares), fc="#" + colour, ec="none"))


def write_svg(rows):
    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"],
        "svg.hashsalt": "noise",
    })
    # The margin is 0.1 inch on every side.
    width, height, margin = 5.434, 2.002, 0.1
    full_width, full_height = width + 2 * margin, height + 2 * margin
    fig = plt.figure(figsize=(full_width, full_height))
    ax = fig.add_axes((margin / full_width, margin / full_height,
                       width / full_width, height / full_height))
    ax.set_xlim(LEFT, RIGHT)
    ax.set_ylim(BOTTOM, TOP)
    ax.axis("off")

    for y, label, terms, border in rows:
        for x, matrix in shown(terms):
            if border is not None:
                cells(ax, border, x, y, BORDER)
            cells(ax, matrix, x, y, CELL)
            ax.add_patch(Rectangle((x, y), N, N, fc="none", ec="#" + FRAME, lw=0.6))
        middle = y + N / 2
        ax.text(LABEL, middle, "\n".join(label), ha="right", va="center", fontsize=10)
        for x, sign in zip(SIGNS, ("+", "+", "+ \u22ef  =")):
            ax.text(x, middle, sign, ha="center", va="center", fontsize=13)

    fig.savefig(NOTE / "figures" / "noise.svg",
                metadata={"Date": None, "Creator": None})


def tikz_cells(matrix, x, y, colour):
    """Fill one rectangle for each run of 1s in a row of the matrix."""
    lines = [rf"\fill[{colour}]"]
    for i, bits in enumerate(matrix):
        steps = np.diff(np.concatenate(([0], bits, [0])))
        runs = zip(np.flatnonzero(steps == 1), np.flatnonzero(steps == -1))
        line = " ".join(f"({x + start},{y + i}) rectangle ({x + end},{y + i + 1})"
                        for start, end in runs)
        if line:
            lines.append("  " + line)
    lines[-1] += ";"
    return lines


def write_tikz(rows):
    unit, margin = r"0.00595\textwidth", 2.45
    lines = [
        rf"\begin{{tikzpicture}}[x={unit},y=-{unit},font=\small]",
        rf"\definecolor{{noisecell}}{{HTML}}{{{CELL.upper()}}}",
        rf"\definecolor{{noiseborder}}{{HTML}}{{{BORDER.upper()}}}",
        rf"\definecolor{{noiseframe}}{{HTML}}{{{FRAME.upper()}}}",
        rf"\useasboundingbox ({LEFT - margin:g},{TOP - margin:g})"
        rf" rectangle ({RIGHT + margin:g},{BOTTOM + margin:g});",
    ]
    for y, label, terms, border in rows:
        for x, matrix in shown(terms):
            if border is not None:
                lines += tikz_cells(border, x, y, "noiseborder")
            lines += tikz_cells(matrix, x, y, "noisecell")
            lines.append(rf"\draw[noiseframe,line width=0.55pt] ({x},{y}) rectangle +({N},{N});")
        middle = y + N // 2
        text = r"\\".join(label)
        lines.append(rf"\node[anchor=east,align=right,inner sep=0pt] at ({LABEL},{middle}) {{{text}}};")
        for x, sign in zip(SIGNS, ("+", "+", r"{+}\;{\cdots}\;\;{=}")):
            lines.append(rf"\node[font=\large] at ({x},{middle}) {{${sign}$}};")
    lines.append(r"\end{tikzpicture}%")
    (NOTE / "tex" / "fig-noise.tex").write_text("\n".join(lines) + "\n")


def main():
    border, sparse, bordered = sample()
    rows = [
        (0, ("Sparse", "noise"), sparse, None),
        (25, ("Border", "noise"), bordered, border),
    ]
    for _, label, terms, _ in rows:
        total = sum(terms) % 2
        name = " ".join(label).lower()
        print(f"{name}: sum of {len(terms)} has {total.sum()} ones, rank {rank_mod_2(total)}")

    total = sum(bordered) % 2
    assert not (total & (1 - border)).any()
    assert rank_mod_2(total) <= 2 * ARM

    write_svg(rows)
    write_tikz(rows)


if __name__ == "__main__":
    main()
