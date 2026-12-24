# The noise curves of Figure 2

    python3 figures.py

This takes under a second, and needs Python 3.8 or later and no libraries.

The script evaluates the density of the noise, |Σ<sub>x</sub> f(x) e(xt)|², for the amplitude f of [the paper](../pke-from-number-partitioning.pdf) at k = 2 and k = 8. It prints the coordinates of the two curves and checks that they are the ones drawn in `tex/idea.tex`. The output is stored in [figures.txt](figures.txt).
