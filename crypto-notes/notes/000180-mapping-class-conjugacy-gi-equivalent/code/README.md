# Figures

`figures.py` writes the four figures of the paper as TikZ pictures, `tex/fig-*.tex`. It needs only Python 3.9 or later.

    python3 figures.py

`fig-hexagon.tex` is the grid near a singular point. The curves are the leaves Im w = c and Re w = c in the coordinate w = z^(3/2), which straightens both directions around a point with three prongs. The other three figures are drawings, which the program converts from the svg files of the same name in `figures/`.
