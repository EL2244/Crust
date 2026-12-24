# The paper's plots

[`figures.py`](figures.py) computes the coordinates of the two plots in [the paper](../sat-time-space-lower-bound.pdf) from the conditions they show: the curves where each method is stopped (`tex/idea.tex`) and the two conditions that fix the exponent 1.9087 (`tex/full-bound.tex`). It prints them and fails if the TeX source has different ones. It needs only Python 3.

    python3 figures.py

The output is stored in [`figures.out`](figures.out). The other figures are drawings.
