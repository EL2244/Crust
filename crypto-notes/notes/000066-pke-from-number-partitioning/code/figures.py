"""The two noise curves of the figure in tex/idea.tex.

Prints the TikZ coordinates of each curve, and checks that they are the ones
in the paper's source.
"""

import re
from math import cos, pi, sqrt
from pathlib import Path

STEPS = 60      # points on each half of the circle
WIDTH = 5.0     # centimetres for the whole circle
HEIGHT = 0.1    # centimetres for one unit of density


def amplitude(k, x):
    """The function f of the scheme, for an integer x with |x| <= k."""
    return cos(pi * x / (2 * k + 2)) / sqrt(k + 1)


def density(k, t):
    """|sum_x f(x) e(xt)|^2. The sum is real because f is even."""
    return sum(amplitude(k, x) * cos(2 * pi * x * t) for x in range(-k, k + 1)) ** 2


def curve(k):
    points = (j / (2 * STEPS) for j in range(-STEPS, STEPS + 1))
    return " ".join(f"({WIDTH * t:.3f},{HEIGHT * density(k, t):.3f})" for t in points)


def main():
    source = (Path(__file__).parent.parent / "tex" / "idea.tex").read_text()
    drawn = re.findall(r"coordinates\{([^}]*)\}", source)
    computed = [curve(k) for k in (2, 8)]
    for k, line in zip((2, 8), computed):
        print(f"k = {k}")
        print(line)
    assert computed == drawn, "the coordinates differ from those in tex/idea.tex"


if __name__ == "__main__":
    main()
