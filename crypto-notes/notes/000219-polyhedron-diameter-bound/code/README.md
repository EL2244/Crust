# The figure of the coin tosses

`figures.py` draws the facets that lose coin tosses, with one level and with ten. It writes [`figures/levels.svg`](../figures/levels.svg) and the same picture for the paper, [`tex/fig-levels.tex`](../tex/fig-levels.tex). The 32 sample paths come from a fixed seed, and the program checks that all of them reach the bottom. It needs only Python 3. Run this in the present folder.

    python3 figures.py
