#!/usr/bin/env python3
"""Write the figure of counts, as figures/counts.svg and tex/fig-counts.tex, and print the counts."""
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
CELL, GAP, LINE, TOP = 8, 7, 20, 58


def squares(x, y):
    """The sign g(x, y) for the roots of x^31 - x: +1 if y - x is a square, -1 if not, 0 if x = y."""
    return {0: 0, 1: 1, 30: -1}[pow(y - x, 15, 31)]


def hadamard(x, y):
    """The parity of the dot product of the bits of x and y, as a sign."""
    return (-1) ** bin(x & y).count("1")


def agreements(g, roots, r, s, a):
    """Sort the roots into four classes by rows r and s, and compare row y with row a for y in class 2.

    Returns a line for each y, with a list for each class: True where the rows agree, False where
    they disagree, and None where row y is zero.
    """
    signs = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    classes = [[v for v in roots if (g(r, v), g(s, v)) == t] for t in signs]
    return [[[g(y, v) == g(a, v) if g(y, v) else None for v in c] for c in classes] for y in classes[1]]


PANELS = [
    ("Squares modulo 31", "The counts tell these roots apart.", 40,
     agreements(squares, [v for v in range(31) if v != 6], 0, 1, 6)),
    ("The Hadamard matrix", "These roots all get the same counts.", 425,
     agreements(hadamard, range(32), 3, 12, 16)),
]

svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 250" '
       'font-family="Helvetica, Arial, sans-serif" font-size="13" text-anchor="middle">',
       '<rect width="800" height="250" fill="#fff"/>']
tex = [r"\begin{tikzpicture}[font=\small,x=0.19mm,y=-0.19mm]"]

for title, caption, left, lines in PANELS:
    width = CELL * len(lines[0][0])
    starts = [left + i * (width + GAP) for i in range(4)]
    numbers = [left + 4 * (width + GAP) + 12 + 17 * i for i in range(4)]
    middle = (left + numbers[3] + 5) / 2
    above = (numbers[0] + numbers[3]) / 2
    svg.append(f'<text x="{middle}" y="22" font-weight="bold" font-size="15">{title}</text>')
    svg += [f'<text x="{x + width / 2}" y="48" fill="#555">class {i + 1}</text>' for i, x in enumerate(starts)]
    svg.append(f'<text x="{above}" y="48" fill="#555">counts</text>')
    tex.append(rf"\node at ({middle},12) {{{title}}};")
    tex.append(" ".join([rf"\node at ({x + width / 2},43) {{$C_{i + 1}$}};" for i, x in enumerate(starts)]
                        + [rf"\node at ({above},43) {{counts}};"]))
    print(title)
    for k, line in enumerate(lines):
        y = TOP + LINE * k
        counts = [cells.count(True) for cells in line]
        columns = {True: [], False: []}
        for start, number, cells, count in zip(starts, numbers, line, counts):
            for j, agree in enumerate(cells):
                if agree is not None:
                    x = start + CELL * j
                    columns[agree].append(str(x))
                    fill = "#24476b" if agree else "#e1e6ec"
                    svg.append(f'<rect x="{x}" y="{y}" width="7" height="14" fill="{fill}"/>')
            svg.append(f'<text x="{number}" y="{y + 12}" >{count}</text>')
        for agree, shade in ((True, 75), (False, 12)):
            tex.append(rf"\foreach \x in {{{','.join(columns[agree])}}} "
                       rf"\fill[black!{shade}] (\x,{y}) rectangle +(7,14);")
        tex.append(" ".join(rf"\node at ({x},{y + 7}) {{{c}}};" for x, c in zip(numbers, counts)))
        print(*counts)
    svg.append(f'<text x="{middle}" y="238" font-size="14">{caption}</text>')

svg += ['<text x="0" y="0" fill="#555" transform="translate(24 126) rotate(-90)">roots y of one class</text>',
        "</svg>"]
tex += [r"\node[rotate=90] at (18,126) {roots $y$ of $C_2$};", r"\end{tikzpicture}"]
(NOTE / "figures" / "counts.svg").write_text("\n".join(svg) + "\n")
(NOTE / "tex" / "fig-counts.tex").write_text("\n".join(tex) + "\n")
