#!/usr/bin/env python3
"""Writes the picture of the stripes, for the README and for the paper."""
from math import comb
from pathlib import Path

from check import blue_inputs, is_blue

N, D = 100, 4
WEIGHTS = range(33, 69)
NOTE = Path(__file__).resolve().parent.parent


def height(w):
    """The height of the bar at weight w, relative to the tallest bar."""
    return comb(N, w) / comb(N, N // 2)


def svg():
    blue, share = "#2b5fad", blue_inputs(N, D) / 2**N
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 620 205" width="620"'
        ' font-family="Helvetica, Arial, sans-serif" font-size="14" fill="#222">',
        '<rect width="620" height="205" fill="white"/>',
    ]
    for w in WEIGHTS:
        x, h = 22 + 16 * (w - WEIGHTS[0]), 140 * height(w)
        fill = blue if is_blue(w, N, D) else "white"
        lines.append(f'<rect x="{x}" y="{155 - h:.1f}" width="16" height="{h:.1f}" fill="{fill}" stroke="#888"/>')
        if w % 10 == 0:
            lines.append(f'<text x="{x + 8}" y="174" text-anchor="middle">{w}</text>')
    lines += [
        f'<text x="302" y="196" text-anchor="middle">number of heads among {N} coins</text>',
        f'<text x="430" y="50" text-anchor="start" fill="{blue}">blue: {share:.2%}</text>',
        f'<text x="430" y="72" text-anchor="start">white: {1 - share:.2%}</text>',
        "</svg>",
    ]
    return lines


def tikz():
    lines = [r"\begin{tikzpicture}[x=3mm,y=28mm,font=\small]"]
    for w in WEIGHTS:
        fill = "lead" if is_blue(w, N, D) else "white"
        lines.append(rf"\draw[black!50,fill={fill}] ({w - 0.5},0) rectangle ({w + 0.5},{height(w):.4f});")
    lines += [
        r"\foreach \w in {40,50,60} \node[below] at (\w,0) {$\w$};\node[right] at (68.7,0) {$|x|$};",
        r"\end{tikzpicture}",
    ]
    return lines


if __name__ == "__main__":
    (NOTE / "figures/stripes.svg").write_text("\n".join(svg()) + "\n")
    (NOTE / "tex/fig-stripes.tex").write_text("\n".join(tikz()) + "\n")
