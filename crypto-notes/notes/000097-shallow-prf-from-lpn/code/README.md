# The figure of the blurred vote

`figures.py` computes the distributions of a vote of ±2 plus 25 coins, and the same curves pushed apart, from the formulas in [the paper](../shallow-prf-from-lpn.pdf). It checks that mixing the second pair three to one gives back the first, and that a curve dips below zero exactly where one bell curve is more than three times as high as the other. It writes the plot to [fig-blur.tex](../tex/fig-blur.tex).

With Python 3.8 or later, and no other packages:

    python3 figures.py
