"""Draws the chance that one factor vanishes, and prints the table of escapes.

A factor samples each bit with probability p. On an input of weight w it
vanishes over the reals if exactly one 1 is sampled, which has probability
w p (1 - p)^(w - 1). Modulo 2, at p = 1/2, the probability is 1/2.
"""
from math import comb, log10
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
DECADES = 6
WEIGHTS = sorted({round(10 ** (k / 30)) for k in range(30 * DECADES + 1)})
BOLD = 10  # the rate 2^-10 is drawn in blue, over the others
RATES = [2.0 ** -j for j in range(1, 21) if j != BOLD] + [2.0 ** -BOLD]


def curve(p):
    """Points (log10 w, probability) where the bump at rate p is visible."""
    return [(log10(w), w * p * (1 - p) ** (w - 1))
            for w in WEIGHTS if 0.002 < w * p < 10]


def thin(points):
    """Every third point, all weights up to 6, and the last point."""
    return [(x, y) for i, (x, y) in enumerate(points)
            if i % 3 == 0 or x < 0.8 or i == len(points) - 1]


def tex():
    lines = [r"\begin{figure}[t]", r"\centering",
             r"\begin{tikzpicture}[x=2.1cm,y=5.6cm,font=\small]"]
    for p in RATES:
        style = "blue!60!black,very thick" if p == RATES[-1] else "black!25"
        points = " ".join(f"({x:.2f},{y:.3f})" for x, y in thin(curve(p)))
        lines.append(rf"\draw[{style}] plot[smooth] coordinates {{{points}}};")
    lines.append(r"""\draw[orange!80!black,very thick] (0,0.5)--(6,0.5) node[above left] {modulo $2$};
\draw (0,0.56)--(0,0)--(6,0) node[right] {weight};
\foreach \i in {0,...,6} \draw (\i,0)--(\i,-0.015) node[below] {$10^{\i}$};
\foreach \y/\t in {0/0,0.25/{1/4},0.5/{1/2}} \draw (0,\y)--(-0.04,\y) node[left] {$\t$};
\node[blue!60!black,above] at (3,0.37) {over the reals, at rate $1/1024$};
\node[black!55,above left] at (6,0.37) {other rates};
\end{tikzpicture}
\caption{The probability that one factor vanishes, as a function of the weight of the input.}\label{fig:scales}
\end{figure}
""")
    return "\n".join(lines)


def svg():
    def px(x):
        return 70 + 100 * x

    def py(y):
        return 225 - 340 * y

    def text(x, y, words, anchor="middle", fill="#222"):
        return f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{fill}">{words}</text>'

    def tick(x1, y1, x2, y2):
        return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="#222"/>'

    lines = ['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="285" viewBox="0 0 720 285"'
             ' font-family="Helvetica, Arial, sans-serif" font-size="14">',
             '<rect width="720" height="285" fill="white"/>']
    for p in RATES:
        colour, width = ("#1f3f8f", 3.5) if p == RATES[-1] else ("#c4c4c4", 1)
        points = " ".join(f"{px(x):.1f},{py(y):.1f}" for x, y in curve(p))
        lines.append(f'<polyline points="{points}" fill="none" stroke="{colour}" stroke-width="{width}"/>')
    half = py(0.5)
    lines.append(f'<line x1="70" y1="{half}" x2="670" y2="{half}" stroke="#c9700a" stroke-width="3"/>')
    lines.append('<polyline points="70,35 70,225 670,225" fill="none" stroke="#222"/>')
    for i in range(DECADES + 1):
        lines.append(tick(px(i), 225, px(i), 230) + text(px(i), 246, f"{10 ** i:,}"))
    for y, label in ((0, "0"), (0.25, "1/4"), (0.5, "1/2")):
        lines.append(tick(65, py(y), 70, py(y)) + text(60, py(y) + 5, label, "end"))
    lines.append('<text x="30" y="22" fill="#222">chance that one factor vanishes</text>'
                 + text(370, 273, "number of ones in the input"))
    lines.append(text(670, half - 9, "modulo 2", "end", "#a85c05")
                 + text(370, 89, f"over the reals, at rate 1/{2 ** BOLD}", fill="#1f3f8f")
                 + text(670, 89, "other rates", "end", "#777") + "</svg>\n")
    return "\n".join(lines)


def table(eta=0.01):
    """Chances for the sum of m bits minus m/2; flipping any free bit makes a zero nonzero."""
    print(f"{'':20} {'zero':>7} {'free':>7} {'escape':>7}")
    rows = [(f"m = {m}", m, comb(m, m // 2) / 2 ** m) for m in (2, 100, 10000)]
    for name, m, zero in rows + [("m = 10000, modulo 2", 10000, 0.5)]:
        free = 1 - (1 - eta) ** m
        print(f"{name:20} {zero:7.1%} {free:7.1%} {zero * free:7.1%}")


if __name__ == "__main__":
    (NOTE / "tex" / "fig-scales.tex").write_text(tex())
    (NOTE / "figures" / "scales.svg").write_text(svg())
    table()
