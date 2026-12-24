"""Draw the crowd figure, and print the weights that the note and the paper quote.

Writes ../figures/crowd.svg and ../tex/crowd.tex from the same sample.
"""
import itertools
import pathlib
import random
from fractions import Fraction

N = 12          # variables; an assignment is an N-bit integer
R = 4           # tests per position
POSITIONS = 48
SEED = 983      # a sample whose weights are the integers nearest to their means
SOLUTION = 0b101100111010
CROWD = [0b011010001000 + i for i in range(8)]  # a subcube: the last three bits are free

NOTE = pathlib.Path(__file__).resolve().parent.parent


def passes(z, test):
    """A test (m, c) is the affine function z -> <m, z> + c mod 2."""
    m, c = test
    return (bin(z & m).count("1") + c) % 2 == 1


def word(members, tests):
    """The positions where an odd number of members pass all tests."""
    return [p for p, seq in enumerate(tests)
            if sum(all(passes(z, t) for t in seq) for z in members) % 2 == 1]


def gamma(r):
    g = Fraction(1)
    for j in range(1, r + 1):
        g *= 1 - Fraction(1, 2 ** j)
    return g


def percent(ones, total):
    return round(100 * ones / total)


def svg(solution, members, total, pc):
    def row(ones, y, dark):
        return "".join(
            f'<rect x="{128 + 10 * p}" y="{y}" width="9" height="13" '
            f'fill="{dark if p in ones else "#e9ecf0"}"/>' for p in range(POSITIONS))

    def text(x, y, s):
        anchor = "end" if x < 128 else "start"
        return f'<text x="{x}" y="{y}" text-anchor="{anchor}">{s}</text>'

    blue, orange = "#1f4e8c", "#b25a00"
    return [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 720 270" width="720" height="270" '
        'font-family="Helvetica, Arial, sans-serif" font-size="15" fill="#222">',
        '<rect width="720" height="270" fill="#fff"/>',
        row(solution, 22, blue),
        text(116, 34, "the solution"), text(618, 34, f"{pc[0]}% ones"),
        *[row(w, 74 + 17 * i, orange) for i, w in enumerate(members)],
        text(116, 136, "eight wrong"), text(116, 155, "assignments"),
        text(618, 136, f"about {pc[1]}%"), text(618, 155, "each"),
        '<line x1="128" y1="217" x2="607" y2="217" stroke="#222"/>',
        row(total, 228, orange),
        text(116, 240, "their XOR"), text(618, 240, f"{pc[2]}% ones"),
        "</svg>",
    ]


def tikz(solution, members, total, pc):
    def row(ones, y, dark):
        cells = r"\foreach \i in {%s} \fill[%s] (\i,%g) rectangle ++(0.88,0.78);"
        return [cells % (f"0,...,{POSITIONS - 1}", "black!9", y),
                cells % (",".join(map(str, ones)), dark, y)]

    def labels(y, left, right):
        return (r"\node[anchor=east,align=right] at (-0.5,%g) {%s}; "
                r"\node[anchor=west,align=left] at (48.3,%g) {%s};" % (y, left, y, right))

    blue, orange = "blue!55!black", "orange!75!black"
    return [
        r"\begin{tikzpicture}[x=0.22cm,y=0.34cm,font=\small]",
        *row(solution, 11.6, blue),
        labels(12, "the solution", rf"${pc[0]}\%$ ones"),
        *[line for i, w in enumerate(members) for line in row(w, 8.8 - i, orange)],
        labels(5.7, r"eight wrong\\assignments", rf"about ${pc[1]}\%$\\each"),
        r"\draw (0,1.3)--(47.88,1.3);",
        *row(total, 0, orange),
        labels(0.4, "their sum", rf"${pc[2]}\%$ ones"),
        r"\end{tikzpicture}",
    ]


def main():
    rng = random.Random(SEED)
    tests = [[(rng.getrandbits(N), rng.getrandbits(1)) for _ in range(R)]
             for _ in range(POSITIONS)]
    solution = word([SOLUTION], tests)
    members = [word([z], tests) for z in CROWD]
    total = word(CROWD, tests)
    ones = sum(map(len, members))
    assert len(solution) == round(POSITIONS / 2 ** R)
    assert len(total) == round(POSITIONS * gamma(R)) == 5 * len(solution)

    pc = (percent(len(solution), POSITIONS),
          percent(ones, POSITIONS * len(CROWD)),
          percent(len(total), POSITIONS))
    (NOTE / "figures" / "crowd.svg").write_text("\n".join(svg(solution, members, total, pc)) + "\n")
    (NOTE / "tex" / "crowd.tex").write_text("\n".join(tikz(solution, members, total, pc)) + "\n")

    print(f"ones in the sample: solution {len(solution)}/{POSITIONS}, "
          f"members {ones}/{POSITIONS * len(CROWD)}, their sum {len(total)}/{POSITIONS}")

    # The full word of a three-dimensional cube, over every sequence of R tests on it.
    every = list(itertools.product(itertools.product(range(8), range(2)), repeat=R))
    weight = Fraction(len(word(range(8), every)), len(every))
    assert weight == gamma(R)
    print(f"relative weight of the subcube's full word: {weight} = gamma_{R}")

    # The coordinates and labels of the figure of relative weights in the paper.
    print("r  2^-r     gamma_r   2^-r/gamma_r")
    for r in range(2, 6):
        ratio = Fraction(1, 2 ** r) / gamma(r)
        print(f"{r}  {2 ** -r:<7g}  {float(gamma(r)):.6f}  {float(ratio):.4f} = {ratio}")
    print(f"limit of gamma_r: {float(gamma(60)):.6f}")


if __name__ == "__main__":
    main()
