# The two explicit reductions

    python3 verify.py

This proves, in exact arithmetic, that the combinations of mutual informations in Section 2 of the paper separate the thresholds 0.6 and 0.4, and the thresholds 0.51 and 0.49. The coefficients are listed at the top of the file. It needs only Python 3.9 or later.

The paper's theorems do not depend on these two examples.

# The figures

    python3 figures.py

This prints the coordinates drawn in Figure 1 of the paper, which are stored in `figures.txt`, and writes `../figures/approximation.svg`. It takes the combinations from `verify.py`. It needs Matplotlib, at the version in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored figures are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
