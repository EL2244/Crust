# The program behind the noise figure

`figures.py` draws random sparse matrices and random border matrices from a fixed seed, adds 60 of each modulo 2, and writes the figure to `../figures/noise.svg` and, as TikZ for the paper, to `../tex/fig-noise.tex`. It also prints the weight and the rank of the two sums, which are saved in `figures.out`. No proof depends on it.

```
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
python3 figures.py
```

It needs Python 3 with NumPy and Matplotlib, and takes a few seconds. The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
