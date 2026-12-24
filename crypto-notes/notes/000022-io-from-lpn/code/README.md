# Figures

`python3 figures.py` draws the figures of [the paper](../io-from-lpn.pdf) from fixed seeds. It needs only Python 3.

- It samples one toy LPN matrix and draws its four parts side by side, as TikZ in `../tex/fig-two-scales.tex` for the paper and in `../figures/two-scales.svg` for the note's README.
- It prints the coordinates of the eight random walks, as stored in `walks.txt`, and checks that they are the ones plotted in `../tex/walk.tex`.
