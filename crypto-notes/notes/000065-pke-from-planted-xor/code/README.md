# The figures

`figures.py` draws the degrees of the monomials in 100 variables, as [degrees.svg](../figures/degrees.svg) and [fig-degrees.tex](../tex/fig-degrees.tex), and the array with its secret rows and columns, as [array.svg](../figures/array.svg) and [fig-array.tex](../tex/fig-array.tex). The `.tex` files are TikZ text that the paper inputs. It also prints the percentages of the example with 100 variables, which are stored in `figures.out`.

With Python 3 and matplotlib:

    python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
    python3 figures.py

The stored svg files are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
