# The bounds at real sizes, and the figures

[bounds.py](bounds.py) evaluates Theorems 10.1 and 10.3 of [the paper](../quantum-collisions-need-memory.pdf) for every row of its Table 3. For each row it checks the hypotheses of the theorems, and that the probability of finding a collision is at most 0.49. It also evaluates the bounds that involve the quantity *W* of Theorem 3.3, at the sizes given in Section 4. Its output is in [bounds.out](bounds.out).

    python3 bounds.py

It needs only Python 3.8 or later, and takes about a second.

[figures.py](figures.py) draws the two figures in [figures](../figures), and writes the sine waves as TikZ for the paper, in [tex/fig-waves.tex](../tex/fig-waves.tex).

    python3 figures.py

It needs the packages in [requirements.txt](requirements.txt) (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`) and takes a few seconds. The svg figures are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
