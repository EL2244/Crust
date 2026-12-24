# The coil of arrows

    python3 figures.py

This takes under a second, and needs Python 3.8 or later and no libraries.

The program lays the arrows for 101 bits end to end, with a turn of ϑ = 1/2 for each variable. It writes [figures/coil.svg](../figures/coil.svg), prints the coordinates of the same curve in [the paper](../polynomial-fourier-growth.pdf) and checks that they are the ones in `tex/fig-coil.tex`. The output is stored in [figures.txt](figures.txt).
