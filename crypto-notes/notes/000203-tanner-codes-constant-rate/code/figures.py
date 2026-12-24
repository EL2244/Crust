"""Draws Figure 1 from twisted.out, untwisted.out and the bound of Theorem 1.1.

Writes ../figures/rates.svg with matplotlib and ../tex/fig-rates.tex as TikZ.
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
Q, H, LENGTH = 64, 8, 64**3 + 1
K_MAX = 34  # the plot stops just after local rate 1/2
X_MAX, Y_MAX = 0.54, 0.29
BLUE, ORANGE, GRAY = "#0072b2", "#d55e00", "#777777"
X_LABEL, Y_LABEL = r"Rate $\rho$ of the local code", "Rate of the Tanner code"
X_TICKS = ["0", "1/8", "1/4", "3/8", "1/2"]
TITLE = f"Degree {Q}"
LEGEND = [
    r"Complete bipartite graph, $\rho^2$",
    f"{LENGTH:,} edges, with the twist",
    "What we prove, with the twist",
    f"{LENGTH:,} edges, without the twist",
]


def rates(name, twist):
    """Returns the local rates k/q and the rates dimension/length in an output of dimension.rs."""
    header, _, *rows = (HERE / name).read_text().splitlines()
    assert header == f"q = {Q}, length {LENGTH}, twist {twist}"
    table = [tuple(map(int, row.split())) for row in rows][:K_MAX]
    assert [k for k, _ in table] == list(range(1, K_MAX + 1))
    return [k / Q for k, _ in table], [dimension / LENGTH for _, dimension in table]


def bound(rho):
    """The rate of Theorem 1.1, which is zero up to local rate 2/h."""
    return max(rho - 2 / H, 0) ** 2


twisted, untwisted = rates("twisted.out", H), rates("untwisted.out", 1)
assert all(bound(rho) <= rate <= rho**2 for rho, rate in zip(*twisted))
rho = [K_MAX / Q * i / 299 for i in range(300)]


def svg(path):
    """Draws the figure with matplotlib."""
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Inter", "DejaVu Sans"],
        "svg.hashsalt": "rates",
    })
    fig, ax = plt.subplots(figsize=(6.4, 3.7))
    ax.plot(rho, [r**2 for r in rho], "--", color=GRAY, lw=1, label=LEGEND[0])
    ax.scatter(*twisted, s=16, color=BLUE, zorder=3, clip_on=False, label=LEGEND[1])
    ax.plot(rho, [bound(r) for r in rho], color=BLUE, lw=1, label=LEGEND[2])
    ax.scatter(*untwisted, s=18, marker="x", color=ORANGE, lw=1, zorder=3, clip_on=False, label=LEGEND[3])
    ax.set_xlim(0, X_MAX)
    ax.set_ylim(0, Y_MAX)
    ax.set_xticks([i / 8 for i in range(5)], X_TICKS)
    ax.set_xlabel(X_LABEL)
    ax.set_ylabel(Y_LABEL)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(title=TITLE, alignment="left", loc="upper left", frameon=False)
    fig.tight_layout()
    fig.savefig(path, metadata={"Date": None})


def tikz(path):
    """Writes the figure as a TikZ picture, with lengths in centimetres."""
    width, height = 11.6, 6.3  # the size of the axes

    def at(x, y):
        return f"({x / X_MAX * width:.2f},{y / Y_MAX * height:.2f})"

    def curve(style, f):
        # Every 13th sample includes both ends of the range.
        return rf"\draw[{style}] " + " -- ".join(at(r, f(r)) for r in rho[::13]) + ";"

    def dot(point):
        return rf"\fill[twist] {point} circle (0.07);"

    def cross(point):
        return rf"\draw[notwist] {point} +(-0.06,-0.06) -- +(0.06,0.06) +(-0.06,0.06) -- +(0.06,-0.06);"

    out = [
        r"\begin{tikzpicture}[font=\footnotesize,line width=0.8pt,line join=round]",
        *(rf"\definecolor{{{name}}}{{HTML}}{{{color[1:].upper()}}}"
          for name, color in [("complete", GRAY), ("twist", BLUE), ("notwist", ORANGE)]),
        curve("complete,densely dashed", lambda r: r**2),
        curve("twist", bound),
        rf"\draw[line width=0.6pt] {at(0, Y_MAX)} -- (0,0) -- {at(X_MAX, 0)};",
    ]
    for i, label in enumerate(X_TICKS):
        out.append(rf"\draw[line width=0.6pt] {at(i / 8, 0)} -- +(0,-0.1) +(0,-0.45) node[anchor=base] {{${label}$}};")
    for i in range(6):
        out.append(rf"\draw[line width=0.6pt] {at(0, i / 20)} -- +(-0.1,0) node[left] {{${i / 20:.2f}$}};")
    out.append(rf"\node[below] at ({width / 2:.2f},-0.6) {{{X_LABEL}}};")
    out.append(rf"\node[rotate=90,above] at (-0.95,{height / 2:.2f}) {{{Y_LABEL}}};")
    out += [dot(at(x, y)) for x, y in zip(*twisted)]
    out += [cross(at(x, y)) for x, y in zip(*untwisted)]

    out.append(rf"\node[anchor=mid west,inner sep=0] at (0.3,{height - 0.3:.2f}) {{{TITLE}}};")
    y = [f"{height - 0.3 - 0.43 * (i + 1):.2f}" for i in range(4)]
    out.append(rf"\draw[complete,densely dashed] (0.3,{y[0]}) -- +(0.6,0);")
    out.append(dot(f"(0.6,{y[1]})"))
    out.append(rf"\draw[twist] (0.3,{y[2]}) -- +(0.6,0);")
    out.append(cross(f"(0.6,{y[3]})"))
    for row, label in zip(y, LEGEND):
        out.append(rf"\node[anchor=mid west,inner sep=0] at (1.1,{row}) {{{label}}};")
    out.append(r"\end{tikzpicture}")
    path.write_text("\n".join(out) + "\n")


svg(HERE.parent / "figures" / "rates.svg")
tikz(HERE.parent / "tex" / "fig-rates.tex")
