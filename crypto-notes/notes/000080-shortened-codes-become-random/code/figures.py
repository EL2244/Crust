"""Draw Figure 1, a minor of a toy cyclic code, as an SVG and as a TikZ picture."""

import random
from pathlib import Path

LENGTH, K0, K, N = 31, 15, 5, 10


def trace_sequence():
    """The bits Tr(a^i + a^(3i) + a^(5i)), where a^5 = a^2 + 1 generates GF(32)."""
    powers = [1]
    for _ in range(LENGTH - 1):
        v = powers[-1] << 1
        powers.append(v ^ 0b100101 if v & 0b100000 else v)

    def trace(e):
        total = 0
        for j in range(5):
            total ^= powers[e * 2**j % LENGTH]
        return total

    return [trace(i) ^ trace(3 * i) ^ trace(5 * i) for i in range(LENGTH)]


def kernel(rows, width):
    """A basis of the vectors orthogonal to all rows, by Gaussian elimination mod 2."""
    reduced = {}  # pivot column -> row of the reduced echelon form
    for row in rows:
        for p, r in reduced.items():
            if row[p]:
                row = [a ^ b for a, b in zip(row, r)]
        if any(row):
            p = row.index(1)
            for q, r in reduced.items():
                if r[p]:
                    reduced[q] = [a ^ b for a, b in zip(r, row)]
            reduced[p] = row
    free = [f for f in range(width) if f not in reduced]
    return [[reduced[c][f] if c in reduced else int(c == f) for c in range(width)] for f in free]


# The columns of the code are cyclic shifts of one word, and they span a cyclic code.
word = trace_sequence()
shifts = [[word[(i + j) % LENGTH] for j in range(LENGTH)] for i in range(LENGTH)]
code = [row[:K0] for row in shifts]
assert len(kernel(shifts, LENGTH)) == LENGTH - K0 == len(kernel(list(zip(*code)), LENGTH))

# The first N rows are fixed and independent. The shortened rows are distinct and avoid them.
assert len(kernel(code[:N], K0)) == K0 - N
chosen = random.Random(3).sample(range(N, LENGTH), K0 - K)
messages = kernel([code[i] for i in chosen], K0)
assert len(messages) == K
shortened = [[sum(a & b for a, b in zip(row, m)) % 2 for m in messages] for row in code]
minor = shortened[:N]

BLUE, ORANGE, GREY = ("DCE8F7", "1F5AA6"), ("FCE5CC", "D9730D"), ("F0F0F0", "8A8A8A")
INK, BLUE_INK, ORANGE_INK = "222222", "1F5AA6", "B85C00"

# Everything below is placed in units of one cell, with y pointing down.
cells = [
    (left + x, y, (BLUE if y < N else ORANGE if y in chosen else GREY)[bit])
    for left, matrix in ((0, code), (28, shortened), (46, minor))
    for y, row in enumerate(matrix)
    for x, bit in enumerate(row)
]
labels = [  # x, y, right-aligned, colour, text for SVG, text for TeX
    (-1, 4.2, True, BLUE_INK, "n positions,", "$n$ positions,"),
    (-1, 6, True, BLUE_INK, "fixed in advance", "fixed in advance"),
    (-1, 19.6, True, ORANGE_INK, "random positions", "random positions"),
    (-1, 21.4, True, ORANGE_INK, "at which we shorten", "at which we shorten"),
    (7.5, -1.4, False, INK, "k₀ columns", "$k_0$ columns"),
    (30.5, -1.4, False, INK, "k columns", "$k$ columns"),
    (21.5, 3.6, False, INK, "shorten", "shorten"),
    (39.5, 3.6, False, INK, "restrict", "restrict"),
    (48.5, 11.8, False, INK, "Is this random?", "Is this random?"),
]
arrows = [(16.5, 26.5, 5), (34.5, 44.5, 5)]  # from x, to x, y


def svg():
    def px(x):
        return round(160 + 9 * x)

    def py(y):
        return round(34 + 9 * y)

    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 680 328" width="680" height="328"'
        ' font-family="Helvetica,Arial,sans-serif" font-size="14">',
        '<rect width="680" height="328" fill="#FFFFFF"/>',
        '<g shape-rendering="crispEdges">',
    ]
    out += [f'<rect x="{px(x)}" y="{py(y)}" width="9" height="9" fill="#{c}"/>' for x, y, c in cells]
    out.append("</g>")
    for x, y, right, c, text, _ in labels:
        anchor = "end" if right else "middle"
        out.append(f'<text x="{px(x)}" y="{py(y) + 5}" text-anchor="{anchor}" fill="#{c}">{text}</text>')
    for a, b, y in arrows:
        out.append(
            f'<path d="M{px(a)} {py(y)}H{px(b)}m-7 -4l7 4l-7 4"'
            f' fill="none" stroke="#{INK}" stroke-width="1.5"/>'
        )
    return out + ["</svg>"]


def tikz():
    colours = sorted({c for _, _, c in cells} | {label[3] for label in labels})
    name = {c: "shade" + "abcdefgh"[i] for i, c in enumerate(colours)}
    out = [r"\begin{tikzpicture}[x=1.9mm,y=-1.9mm]"]
    out += [rf"\definecolor{{{name[c]}}}{{HTML}}{{{c}}}" for c in colours]
    for c in colours:
        xy = [f"{x}/{y}" for x, y, d in cells if d == c]
        if xy:
            body = ",\n  ".join(",".join(xy[i : i + 20]) for i in range(0, len(xy), 20))
            out.append(rf"\foreach \x/\y in {{{body}}} \fill[{name[c]}] (\x,\y) rectangle ++(1,1);")
    for x, y, right, c, _, text in labels:
        anchor = "east" if right else "center"
        out.append(rf"\node[font=\footnotesize,text={name[c]},anchor={anchor}] at ({x},{y}) {{{text}}};")
    for a, b, y in arrows:
        out.append(rf"\draw[-{{Stealth[length=2.2mm]}},thick] ({a},{y}) -- ({b},{y});")
    return out + [r"\end{tikzpicture}"]


note = Path(__file__).resolve().parent.parent
for path, lines in (("figures/shortening.svg", svg()), ("tex/fig-shortening.tex", tikz())):
    (note / path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("wrote", path)
