# The figure of the steps

`figures.py` lists nine paths along a row of 23 edges, marks the steps that they use among all possible steps, and writes the picture to [steps.svg](../figures/steps.svg) and [fig-steps.tex](../tex/fig-steps.tex). It also prints how many short and long steps the paths use, as stored in [figures.txt](figures.txt).

With Python 3.8 or later, and no other packages:

    python3 figures.py
