"""Draw figures/marks.svg: what one marked entry in a hundred does along a chain of gates.

The counts are computed from the two recurrences below. The colored cells of a
list are drawn at random from a fixed seed. The program also checks that the
paper's version of the figure, tex/marks.tex, has the same cells and labels.
"""

import random
import re
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
GATES = 4
START = 0.01
SEED = 4
GREY, RED, ORANGE = "#dde2e6", "#8b1a1a", "#f0a020"


def any_marked(p):
    """Probability that one of the six entries of an instruction is marked."""
    return 1 - (1 - p) ** 6


def either_majority_wrong(p):
    """Probability that one of two majorities of three is wrong."""
    majority = 3 * p**2 * (1 - p) + p**3
    return 1 - (1 - majority) ** 2


def fractions():
    """The bad fraction of each list, for the top row and the bottom row."""
    top = [START]
    for _ in range(GATES):
        top.append(any_marked(top[-1]))
    # With shares, a mark only makes the first gate flip bits. Votes then repair them.
    bottom = [START, any_marked(START)]
    for _ in range(GATES - 1):
        bottom.append(either_majority_wrong(bottom[-1]))
    return top, bottom


def label(count, marked):
    if count == 0:
        return "all correct"
    return f"{count} marked" if marked else f"{count} wrong bits"


def cell_orders():
    """For each list, the order in which its cells (column, row from the top) get colored."""
    rng = random.Random(SEED)
    orders = [rng.sample(range(100), 100) for _ in range(GATES + 1)]
    orders[0] = [44]  # the first mark sits near the middle
    return [[(c % 10, c // 10) for c in order] for order in orders]


def tikz_lists():
    """The colored cells and the label of each list in the paper."""
    lists = []
    for scope in (NOTE / "tex/marks.tex").read_text().split(r"\begin{scope}")[1:]:
        cells = {(int(i), 9 - int(j)) for i, j in re.findall(r"(\d)/(\d)", scope)}
        lists.append((cells, re.search(r"anchor=base\] at \(.*?\) \{(.*?)\}", scope).group(1)))
    return lists


def main():
    top, bottom = fractions()
    rows = [
        ("The circuit sees the query when it gives the nonce", 36, top, [True] * (GATES + 1)),
        ("The nonce is computed from shares", 218, bottom, [True] + [False] * GATES),
    ]
    orders = cell_orders()
    drawn = iter(tikz_lists())
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 368" width="740" height="368"'
        ' font-family="Helvetica, Arial, sans-serif" font-size="14" fill="#222">',
        '<rect width="740" height="368" fill="#fff"/>',
    ]
    for title, y, row, kinds in rows:
        print(title)
        svg.append(f'<text x="15" y="{y - 13}" font-weight="bold">{title}</text>')
        for gate, (fraction, marked) in enumerate(zip(row, kinds)):
            count = round(100 * fraction)
            text = label(count, marked)
            print(f"  after {gate} gates: {100 * fraction:.4f}%, {text}")
            cells = set(orders[gate][:count])
            assert next(drawn) == (cells, text)
            x = 15 + 150 * gate
            for j in range(10):
                for i in range(10):
                    fill = GREY if (i, j) not in cells else RED if marked else ORANGE
                    svg.append(
                        f'<rect x="{x + 11 * i}" y="{y + 11 * j}" width="10" height="10" fill="{fill}"/>'
                    )
            svg.append(f'<text x="{x + 55}" y="{y + 129}" text-anchor="middle">{text}</text>')
            if gate < GATES:
                svg.append(
                    f'<path d="M{x + 117} {y + 55}h24m-6 -4l6 4l-6 4" fill="none" stroke="#555" stroke-width="1.5"/>'
                    f'<text x="{x + 129}" y="{y + 45}" text-anchor="middle" font-size="12" fill="#555">gate</text>'
                )
    assert next(drawn, None) is None
    svg.append("</svg>")
    (NOTE / "figures/marks.svg").write_text("\n".join(svg) + "\n")


if __name__ == "__main__":
    main()
