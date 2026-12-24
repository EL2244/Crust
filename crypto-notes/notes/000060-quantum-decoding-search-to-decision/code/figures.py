"""Write the figure of the note: ../figures/phases.svg and ../tex/fig-phases.tex.

Left: four tallies of 100 votes. A vote is +1 or -1 with mean G = +epsilon for
an even parity and G = -epsilon for an odd one.
Right: a phase that makes a quarter turn in 12 equal steps, one way for each parity.
"""
import math
import pathlib
import random

EPSILON = 1 / 100
VOTES = 100
PARITIES = ("even", "odd", "even", "odd")
STEPS = 12
# The least seed whose tallies stay in the frame and end at least 4 apart,
# which leaves room for their labels.
SEED = 10

SIGN = {"even": 1, "odd": -1}
SVG_COLOR = {"even": "#1f5fbf", "odd": "#d9730d"}
TEX_COLOR = {"even": "blue!70!black", "odd": "orange!85!black"}


def tallies():
    rng = random.Random(SEED)
    result = []
    for parity in PARITIES:
        mean = SIGN[parity] * EPSILON
        tally = [0]
        for _ in range(VOTES):
            tally.append(tally[-1] + (1 if rng.random() < (1 + mean) / 2 else -1))
        result.append((parity, tally))
    return result


def svg(walks):
    def text(x, y, words, anchor="middle", fill="#222", weight="normal"):
        return (f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{fill}" '
                f'font-weight="{weight}">{words}</text>')

    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 720 300" width="720" height="300" '
        'font-family="sans-serif" font-size="14">',
        '<rect width="720" height="300" fill="white"/>',
        text(190, 24, "Adding up answers", weight="bold"),
        text(540, 24, "Adding up phases", weight="bold"),
        '<path d="M40 50V250M40 150H345" stroke="#888" fill="none"/>',
    ]
    for parity, tally in walks:
        points = " ".join(f"{40 + 3 * i},{150 - 5.5 * t:g}" for i, t in enumerate(tally))
        lines.append(f'<polyline fill="none" stroke="{SVG_COLOR[parity]}" stroke-width="1.5" '
                     f'points="{points}"/>')
    lines += [
        text(190, 284, "Noise hides the drift for about 1/ε² runs."),
        '<circle cx="520" cy="150" r="88" stroke="#bbb" fill="none"/>'
        '<path d="M520 150h88" stroke="#888"/>',
    ]
    for parity in ("even", "odd"):
        color = SVG_COLOR[parity]
        for j in range(1, STEPS + 1):
            angle = SIGN[parity] * j * math.pi / (2 * STEPS)
            x, y = 520 + 88 * math.cos(angle), 150 - 88 * math.sin(angle)
            width, opacity, radius = (3, 1, 5) if j == STEPS else (0.7, 0.45, 2.5)
            lines.append(f'<path d="M520 150L{x:.1f} {y:.1f}" stroke="{color}" '
                         f'stroke-width="{width}" opacity="{opacity}"/>'
                         f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{radius}" fill="{color}"/>')
    lines += [
        text(616, 155, "start", anchor="start"),
        text(520, 50, "parity even", fill=SVG_COLOR["even"]),
        text(520, 260, "parity odd", fill=SVG_COLOR["odd"]),
        text(540, 284, "Small turns add up steadily."),
        "</svg>",
    ]
    return "\n".join(lines) + "\n"


def tex(walks):
    lines = [
        r"\begin{tikzpicture}[font=\footnotesize]",
        r"\draw[gray] (0,-1.6)--(0,1.6) (0,0)--(6.1,0);",
    ]
    for parity, tally in walks:
        points = " ".join(f"({0.06 * i:.2f},{0.09 * t:.2f})" for i, t in enumerate(tally))
        lines.append(rf"\draw[{TEX_COLOR[parity]}] plot coordinates {{{points}}};")
    for parity, tally in walks:
        lines.append(rf"\node[anchor=west,text={TEX_COLOR[parity]}] "
                     rf"at (6.05,{0.09 * tally[-1]:.2f}) {{{parity}}};")
    lines += [
        r"\node at (3,2.2) {adding up answers};\node at (10.3,2.2) {adding up phases};",
        r"\begin{scope}[shift={(10.3,0)}]",
        r"\draw[gray!60] (0,0) circle (1.4);\draw[gray] (0,0)--(1.4,0) node[right,black] {start};",
    ]
    for parity, side in (("even", "above"), ("odd", "below")):
        color, step = TEX_COLOR[parity], SIGN[parity] * 90 / STEPS
        lines += [
            rf"\foreach \j in {{1,...,{STEPS}}}{{"
            rf"\draw[{color},opacity=0.4] (0,0)--({step:g}*\j:1.4);"
            rf"\fill[{color}] ({step:g}*\j:1.4) circle (1.1pt);}}",
            rf"\draw[{color},very thick] (0,0)--(0,{SIGN[parity] * 1.4:g}) node[{side}] {{{parity}}};",
        ]
    lines += [r"\end{scope}", r"\end{tikzpicture}"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    note = pathlib.Path(__file__).resolve().parent.parent
    walks = tallies()
    (note / "figures" / "phases.svg").write_text(svg(walks), encoding="utf-8")
    (note / "tex" / "fig-phases.tex").write_text(tex(walks), encoding="utf-8")
