# Programs for the limit of Delsarte's linear program

These programs produce the paper's tables and figures. No proof depends on them. The first three have their output saved beside them, in a file ending in `.out`, and none takes more than about a minute.

- `table.c` evaluates the curve and the classical bounds in interval arithmetic (Table 1). It certifies that the curve is strictly below the 1977 bound at δ = 0.02, 0.03, ..., 0.48.
- `recent.py` evaluates the bounds of 2026 by a local search in floating point (Table 2).
- `optimum.py` solves Delsarte's program at a finite length, and verifies the optimum in rational arithmetic (Figure 3).
- `figures.py` computes the curve, the ring and the sheet in floating point, and writes the data for the figures, which is saved as `tex/figdata.tex`. A comment in that file gives the modulus k ≈ 0.8735 of the ring at δ = 1/4. Its function `curve` is the easiest way to evaluate the limit at a given distance.
- `plots.py` draws `figures/curve.svg` and `figures/ripples.svg` from the functions of `figures.py` and the saved `recent.out` and `optimum.out`.

```
cc -O1 -ffp-contract=off table.c -lm && ./a.out
python3 recent.py
python3 optimum.py 600 200 80
python3 figures.py > ../tex/figdata.tex
python3 plots.py
```

`table.c` needs a C compiler, and the others need Python 3; `recent.py` and `figures.py` also need NumPy and SciPy, and `plots.py` needs Matplotlib as well; `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs all three. The stored figures are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
