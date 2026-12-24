# The figure of the scales

`figures.py` computes the chance that one factor vanishes, at each of the rates 1/2, 1/4, …, 2<sup>−20</sup>, and writes the plot to [scales.svg](../figures/scales.svg) and [fig-scales.tex](../tex/fig-scales.tex). It also prints the table of escapes in the [note's README](../README.md), as stored in `figures.out`.

    python3 figures.py

It needs only Python 3.8 or later, and finishes at once.
