"""Write tex/fig-noise.tex: the noise chi and its Fourier transform, for B = 8."""

from cmath import exp
from math import cos, pi, sin, sqrt
from pathlib import Path

B = 8
HEIGHT = 2  # both plots are scaled to this height at zero


def psi(b):
    return sqrt(2 / (B + 1)) * sin(pi * b / (B + 1)) if 1 <= b <= B else 0


def p_chi(t):
    """p * chi(y), which depends only on t = y/p."""
    return abs(sum(psi(b) * exp(2j * pi * b * t) for b in range(1, B + 1))) ** 2


def chi_hat(a):
    return sum(psi(b) * psi(b + a) for b in range(1, B + 1))


# chi_hat is the Fourier transform of chi, and has the values the lemma on the noise gives.
p = 101
for a in range(-(p // 2), p // 2 + 1):
    direct = sum(p_chi(y / p) / p * exp(2j * pi * a * y / p) for y in range(p))
    assert abs(direct - chi_hat(a)) < 1e-12
    assert chi_hat(a) >= 1 - 5 * a * a / B**2 - 1e-12
    assert abs(a) < B or chi_hat(a) == 0
assert abs(chi_hat(0) - 1) < 1e-12
assert abs(chi_hat(1) - cos(pi / (B + 1))) < 1e-12

# On the left y/p is drawn at x = 6y/p, and on the right a is drawn at x = a/4.
noise = " ".join(
    f"({k / 20:.2f},{HEIGHT * p_chi(k / 120) / p_chi(0):.3f})" for k in range(-60, 61)
)
transform = ",".join(f"{a / 4:.2f}/{HEIGHT * chi_hat(a):.3f}" for a in range(-12, 13))

figure = r"""\begin{tikzpicture}[font=\small]
\filldraw[draw=alice,thick,fill=alice!15] (-3,0) -- plot coordinates {NOISE} -- (3,0);
\draw (-3,0)--(3,0); \node at (0,2.4) {The noise $\chi(y)$};
\foreach \x/\t in {-3/{-p/2},0/0,.75/{p/B},3/{p/2}} {\draw (\x,0)--(\x,-.1); \node[anchor=base] at (\x,-.45) {$\t$};}
\begin{scope}[xshift=8cm]
\draw (-3.2,0)--(3.2,0); \node at (0,2.4) {Its Fourier transform $\hat\chi(a)$};
\foreach \x/\y in {TRANSFORM} {\draw[alice,thick] (\x,0)--(\x,\y); \fill[alice] (\x,\y) circle (1.5pt);}
\foreach \x/\t in {-2/{-B},0/0,2/B} {\draw (\x,0)--(\x,-.1); \node[anchor=base] at (\x,-.45) {$\t$};}
\end{scope}
\end{tikzpicture}
"""

out = Path(__file__).resolve().parent.parent / "tex" / "fig-noise.tex"
out.write_text(figure.replace("NOISE", noise).replace("TRANSFORM", transform))
