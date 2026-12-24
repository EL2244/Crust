# Small cases

`python3 check.py` needs Python 3 and NumPy (install it with `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`), and runs in a few seconds. Its output is in [check.out](check.out). No proof depends on it.

- It computes the ranks of the inclusion matrices modulo 2, and checks that they add up to the number of inputs in the blue stripes (Theorem 2.3).
- It tries every quadratic polynomial on six bits and every cubic on five, and compares the best correlation with the upper bound of Theorem 3.1, for counting modulo 3 and modulo 5.
- It evaluates the symmetric polynomials from the proof of that theorem on up to 1,000 bits, and checks that the best of them reaches 2/π of the bound.
- It evaluates the bounds of Theorem 1.1 on a million bits, and finds the degree at which interpolation on the middle weights violates the bound of Theorem 6.2.

`python3 figures.py` writes the picture of the stripes, as [stripes.svg](../figures/stripes.svg) and as [fig-stripes.tex](../tex/fig-stripes.tex).
