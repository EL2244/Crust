# The constants

`python3 count.py` evaluates, in floating point, the constant c(φ) of the size bound for failure probability 2<sup>−φλ</sup>, and the paper's example at 128 bits of security. It needs only the standard library, and its output is in `count.out`.

`python3 figures.py` prints the coordinates of the size curve in `tex/count.tex` (stored in `figures.out`) and writes `figures/count.svg`, whose table of wrong bits comes from 35 secrets drawn at random on each side with a fixed seed.
