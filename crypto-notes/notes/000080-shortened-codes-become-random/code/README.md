# The toy minor

`figures.py` computes the example of Figure 1 and draws it, as `../figures/shortening.svg` and `../tex/fig-shortening.tex`. The toy code is the dual of the triple-error-correcting BCH code of length 31, which has dimension 15. The program shortens it at ten positions chosen with a fixed seed, and restricts the result to the first ten.

    python3 figures.py

It runs instantly, and needs Python 3.8 or later and no libraries.
