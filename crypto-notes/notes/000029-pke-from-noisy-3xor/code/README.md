# The figure of the coins

`figures.py` tilts the coins of twelve equations through sixty secrets, with true values drawn from a fixed seed, and writes the plot to [coins.svg](../figures/coins.svg) and, as TikZ for the paper, to [fig-coins.tex](../tex/fig-coins.tex). It also checks the table that follows one coin in the [note's README](../README.md).

With Python 3 and matplotlib:

    python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
    python3 figures.py

The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
