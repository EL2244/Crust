# The points of the horn, the figures and the number of variables

The programs need only Python 3, and no proof depends on them.

`horn.py` lists the triples (*x*, *y*, *z*) for which the three linked words of Section 2.3 of [the paper](../word-equations-length-undecidable.pdf) exist.

    python3 horn.py 2 100    # m = 2, x up to 100: triples of Tribonacci numbers
    python3 horn.py 5 600    # m = 5, x up to 600: the points of Figure 3, in about a minute

A star marks a triple for which (*x*, *y*, *z* + 1) and (*x*, *y*, *z* + 2) are also listed. The figure on the front page shows the same points as Figure 3, as border lengths (*x* − *m*, *y* − *m*, *z* − *m*).

`figures.py` draws Figures 2 and 3 and the horn on the front page. It writes `../tex/figure-gasket.tex`, `../tex/figure-horn.tex` and `../figures/horn.svg`.

    python3 figures.py       # about a minute

`variables.py` joins the systems of Section 6 for one squaring and counts their variables, 762 in all. Its output is in [variables.txt](variables.txt).

    python3 variables.py
