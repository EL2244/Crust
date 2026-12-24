"""Writes ../tex/fig-blur.tex: a vote plus coins, and the same curves pushed apart.

B is a sum of T uniform signs. W_v is the distribution of B + 2v, and
K_v = (3/2) W_v - (1/2) W_{-v} is the curve to draw from at noise rate 1/4.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

T = 25                       # number of coins
PLOTTED = range(-19, 20, 2)  # T is odd, so only odd sums occur


def W(v, z):
    """Pr[B + 2v = z] for odd z."""
    heads = (T + z - 2 * v) // 2
    return Fraction(comb(T, heads), 2**T) if 0 <= heads <= T else Fraction(0)


def K(v, z):
    return Fraction(3, 2) * W(v, z) - Fraction(1, 2) * W(-v, z)


def check():
    """The statements that the paper makes about these curves."""
    support = range(-T - 2, T + 3, 2)
    for v in (1, -1):
        assert sum(W(v, z) for z in support) == sum(K(v, z) for z in support) == 1
        for z in support:
            assert Fraction(3, 4) * K(v, z) + Fraction(1, 4) * K(-v, z) == W(v, z)
            assert (K(v, z) < 0) == (W(-v, z) > 3 * W(v, z))


def panel(name, f, shift):
    def curve(v):
        return " ".join(f"({z},{float(f(v, z)):.4f})" for z in PLOTTED)

    return rf"""\begin{{scope}}[xshift={shift}cm]
\draw[gray] (-20,0)--(20,0);
\foreach \z in {{-10,0,10}}{{\draw[gray] (\z,0)--(\z,0.004);\node at (\z,-0.028) {{$\z$}};}}
\draw[thick,blue!60!black] plot[smooth] coordinates {{{curve(1)}}};
\node at (10.5,0.135) {{${name}_{{+1}}$}};
\draw[thick,orange!80!black,dashed] plot[smooth] coordinates {{{curve(-1)}}};
\node at (-10.5,0.135) {{${name}_{{-1}}$}};
\end{{scope}}
"""


if __name__ == "__main__":
    check()
    tex = (
        "\\begin{tikzpicture}[x=0.165cm,y=15cm,font=\\small]\n"
        + panel("W", W, 0)
        + panel("K", K, 7.6)
        + "\\end{tikzpicture}\n"
    )
    (Path(__file__).resolve().parent.parent / "tex" / "fig-blur.tex").write_text(tex)
