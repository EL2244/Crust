"""Draw a figure of the paper and the picture in the note's README, and check the walks of the other.

Writes tex/fig-two-scales.tex and figures/two-scales.svg, both from one LPN
matrix. Prints the coordinates of the walks and checks that they are the ones
in tex/walk.tex.
"""

import random
from itertools import groupby
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
BLUE, RED, GREY = (59, 110, 165), (192, 57, 43), (70, 70, 70)


def lpn_matrix(size=48, dim=12, rate=1 / 36):
    """One secret in each row, one equation in each column, and F + N."""
    rng = random.Random(3)
    secrets = [[rng.getrandbits(1) for _ in range(dim)] for _ in range(size)]
    equations = [[rng.getrandbits(1) for _ in range(size)] for _ in range(dim)]
    noise = [[int(rng.random() < rate) for _ in range(size)] for _ in range(size)]
    answers = [
        [
            (sum(secrets[r][k] * equations[k][c] for k in range(dim)) + noise[r][c]) % 2
            for c in range(size)
        ]
        for r in range(size)
    ]
    return secrets, equations, noise, answers


def write_tikz(path, secrets, equations, noise, answers, block=6):
    """The four matrices side by side, with a grid of blocks over the noise."""

    def matrix(bits, x, y, colour):
        """One rectangle for each run of ones in a row. The first row is at the top."""
        lines = ["\\fill[color={{rgb,255:red,{};green,{};blue,{}}}]".format(*colour)]
        for r, row in enumerate(bits):
            c, runs = x, []
            for bit, run in groupby(row):
                width = len(list(run))
                if bit:
                    runs.append(f"({c},{y + len(bits) - 1 - r}) rectangle +({width},1)")
                c += width
            if runs:
                lines.append("  " + " ".join(runs))
        lines[-1] += ";"
        return lines + [f"\\draw ({x},{y}) rectangle +({len(bits[0])},{len(bits)});"]

    def grid(bits, x, y):
        side = len(bits)
        lines = " ".join(
            f"({x + k},{y}) -- +(0,{side}) ({x},{y + k}) -- +({side},0)"
            for k in range(block, side, block)
        )
        return [f"\\draw[black!30] {lines};"]

    def sign(x, text):
        return [f"\\node at ({x},24) {{${text}$}};"]

    def label(x, name, remark):
        return [f"\\node[note,anchor=north] at ({x},-2) {{{name}\\\\ {remark}}};"]

    parts = (
        [
            "% Written by code/figures.py.",
            "\\begin{tikzpicture}[x=0.75mm,y=0.75mm]",
        ]
        + matrix(secrets, 0, 0, BLUE)
        + sign(16, "\\times")
        + matrix(equations, 20, 18, BLUE)
        + sign(74, "+")
        + matrix(noise, 80, 0, RED)
        + grid(noise, 80, 0)
        + sign(134, "=")
        + matrix(answers, 140, 0, GREY)
        + label(34, "$F$: secrets times vectors", "low rank as a whole")
        + label(104, "$N$: noise", "low rank in every block")
        + label(164, "$F+N$", "pseudorandom")
        + ["\\end{tikzpicture}%"]
    )
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def write_svg(path, secrets, equations, noise, answers, cell=4, block=6):
    """The same four matrices side by side, with a grid of blocks behind the noise."""

    def matrix(bits, x, y, colour):
        squares = "".join(
            f"M{x + cell * c} {y + cell * r}h{cell}v{cell}h-{cell}z"
            for r, row in enumerate(bits)
            for c, bit in enumerate(row)
            if bit
        )
        return [
            f'<path d="{squares}" fill="rgb{colour}" shape-rendering="crispEdges"/>',
            f'<rect x="{x}" y="{y}" width="{cell * len(bits[0])}" height="{cell * len(bits)}"'
            ' fill="none" stroke="#333"/>',
        ]

    def grid(bits, x, y):
        side = cell * len(bits)
        lines = "".join(
            f"M{x + k} {y}v{side}M{x} {y + k}h{side}"
            for k in range(cell * block, side, cell * block)
        )
        return [f'<path d="{lines}" stroke="#bbb" fill="none"/>']

    def sign(x, text):
        return [f'<text x="{x}" y="124" font-size="24" text-anchor="middle">{text}</text>']

    def label(x, name, remark):
        style = 'font-size="15" text-anchor="middle"'
        return [
            f'<text x="{x}" y="238" {style} font-weight="bold">{name}</text>',
            f'<text x="{x}" y="258" {style}>{remark}</text>',
        ]

    parts = (
        [
            '<svg xmlns="http://www.w3.org/2000/svg" width="792" height="276"'
            ' viewBox="0 0 792 276" font-family="Helvetica, Arial, sans-serif" fill="#222">',
            '<rect width="792" height="276" fill="#fff"/>',
        ]
        + matrix(secrets, 24, 20, BLUE)
        + sign(88, "×")
        + matrix(equations, 104, 92, BLUE)
        + sign(318, "+")
        + grid(noise, 340, 20)
        + matrix(noise, 340, 20, RED)
        + sign(554, "=")
        + matrix(answers, 576, 20, GREY)
        + label(160, "secrets × equations", "low rank as a whole")
        + label(436, "noise", "low rank in every block")
        + label(672, "answers", "look random")
        + ["</svg>"]
    )
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def walks(count=8, steps=40, mu=1 / 4):
    """Each step moves p by (1 - 2 mu) times its distance to the nearer end of [0, 1]."""
    rng = random.Random(1)
    for _ in range(count):
        p, walk = 0.5, [0.5]
        for _ in range(steps):
            p += rng.choice((-1, 1)) * (1 - 2 * mu) * min(p, 1 - p)
            walk.append(p)
        yield walk


def main():
    secrets, equations, noise, answers = lpn_matrix()
    write_tikz(NOTE / "tex/fig-two-scales.tex", secrets, equations, noise, answers)
    write_svg(NOTE / "figures/two-scales.svg", secrets, equations, noise, answers)

    paper = (NOTE / "tex/walk.tex").read_text(encoding="utf-8")
    for walk in walks():
        coordinates = " ".join(f"({t},{p:.3f})" for t, p in enumerate(walk))
        assert "{" + coordinates + "}" in paper
        print(coordinates)


if __name__ == "__main__":
    main()
