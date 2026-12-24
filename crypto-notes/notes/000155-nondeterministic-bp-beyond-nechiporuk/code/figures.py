"""Draw the steps of nine paths: figures/steps.svg and tex/fig-steps.tex."""

from itertools import accumulate
from pathlib import Path

SINK = 24  # positions in the row: 0 is the source, 1..23 the edges, 24 the sink
SHORT = 3  # a step is short if its length is at most the square root of nine

# Each path is the list of its step lengths. The first is drawn as a line.
PATHS = [
    [2, 1, 3, 8, 1, 2, 5, 2],
    [1, 2, 2, 14, 1, 3, 1],
    [2, 2, 1, 2, 3, 1, 2, 1, 3, 1, 4, 1, 1],
    [5, 3, 1, 6, 1, 7, 1],
    [1, 1, 3, 1, 2, 3, 1, 2, 2, 1, 3, 1, 1, 2],
    [3, 3, 1, 3, 2, 4, 2, 3, 2, 1],
    [9, 1, 3, 11],
    [1, 3, 2, 7, 2, 3, 1, 2, 3],
    [1, 3, 3, 2, 3, 1, 3, 3, 2, 3],
]


def steps(path):
    """The steps (i, j) of a path, from the source to the sink."""
    ends = [0, *accumulate(path)]
    assert ends[-1] == SINK
    return list(zip(ends, ends[1:]))


POSSIBLE = [(i, j) for i in range(SINK) for j in range(i + 1, SINK + 1)]
USED = {step for path in PATHS for step in steps(path)}
LINE = steps(PATHS[0])


def svg():
    grey, black, blue = "#b5b5b5", "#222", "#1f5fbf"
    base = 282

    def x(position):
        return 70 + 23 * position

    def y(length):
        return base - 11 * length

    def circle(cx, cy, r, fill):
        return f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="{fill}"/>'

    def line(points):
        return f'<polyline points="{points}" fill="none" stroke="{blue}" stroke-width="2"/>'

    def text(tx, ty, anchor, words, fill=black):
        return f'<text x="{tx}" y="{ty}" text-anchor="{anchor}" fill="{fill}">{words}</text>'

    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 790 345" width="790"'
        ' font-family="Helvetica, Arial, sans-serif" font-size="14">',
        '<rect width="790" height="345" fill="white"/>',
        f'<rect x="62" y="{y(SHORT + 0.5)}" width="568" height="{11 * SHORT}" fill="#fdeec8"/>',
    ]
    for i, j in POSSIBLE:
        if (i, j) not in LINE:
            r, fill = (3.2, black) if (i, j) in USED else (1.6, grey)
            out.append(circle(x((i + j) / 2), y(j - i), r, fill))
    zigzag = "".join(f" {x((i + j) / 2)},{y(j - i)} {x(j)},{base}" for i, j in LINE)
    out.append(line(f"{x(0)},{base}{zigzag}"))
    for i, j in LINE:
        out.append(circle(x((i + j) / 2), y(j - i), 4.4, blue))
        out.append(text(x((i + j) / 2), 304, "middle", j - i, blue))
    visited = {end for step in LINE for end in step}
    for i in range(SINK + 1):
        fill = blue if i in visited else "white"
        out.append(f'<rect x="{x(i) - 3.5}" y="{base - 3.5}" width="7" height="7"'
                   f' fill="{fill}" stroke="{black}"/>')
    out += [
        text(60, 290, "end", "source"),
        text(632, 294, "start", "sink"),
        text(60, 306, "end", "lengths", blue),
        text(x(SINK / 2), 330, "middle",
             "the h edges that test our word, in the order in which paths meet them"),
        text(638, 254, "start", "short steps:"),
        text(638, 271, "start", "few are possible"),
        text(507, 117, "start", "long steps: many are possible,"),
        text(507, 135, "start", "but few are used"),
        circle(32, 35, 1.6, grey),
        text(50, 40, "start", "a possible step"),
        circle(32, 59, 3.2, black),
        text(50, 64, "start", "a step used by one of nine paths"),
        line("22,89 32,78 42,89"),
        circle(32, 78, 4.4, blue),
        text(50, 88, "start", "the steps of one of those paths"),
        "</svg>",
    ]
    return "\n".join(out) + "\n"


TIKZ = r"""\begin{tikzpicture}[font=\small,x=0.48cm,y=0.22cm]
\fill[orange!18] (-0.3,0.5) rectangle (24.3,3.5);
\foreach \d in {1,...,24} \foreach \j in {\d,...,24} \fill[black!30] (\j-\d/2,\d) circle[radius=0.8pt];
\foreach \a/\d in {%s} \fill (\a,\d) circle[radius=1.8pt];
\draw[blue!65!black,thick] (0,0)%s;
\foreach \a/\d in {%s} {\fill[blue!65!black] (\a,\d) circle[radius=2.5pt]; \node[blue!65!black] at (\a,-1.7) {$\d$};}
\foreach \a in {0,...,24} \node[draw,fill=white,inner sep=1.7pt] at (\a,0) {};
\node[anchor=east] at (-0.3,-0.3) {source};\node[anchor=west] at (24.3,-0.3) {sink};
\node[anchor=west] at (24.3,2.2) {short steps};
\end{tikzpicture}
"""


def tikz():
    def dots(chosen):
        return ",".join(f"{(i + j) / 2:g}/{j - i}" for i, j in chosen)

    zigzag = "".join(f"--({(i + j) / 2:g},{j - i})--({j},0)" for i, j in LINE)
    return TIKZ % (dots(sorted(USED - set(LINE))), zigzag, dots(LINE))


if __name__ == "__main__":
    note = Path(__file__).resolve().parent.parent
    (note / "figures" / "steps.svg").write_text(svg())
    (note / "tex" / "fig-steps.tex").write_text(tikz())
    for name, test in ("short", lambda d: d <= SHORT), ("long", lambda d: d > SHORT):
        used = sum(test(j - i) for i, j in USED)
        possible = sum(test(j - i) for i, j in POSSIBLE)
        print(f"{name} steps: {used} used of {possible} possible")
