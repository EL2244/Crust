# The rank test on a Latin square

`square.rs` builds the system of Section 2.2 of the paper for the field with 64 elements: 4096 equations, 192 variables and 768 multipliers. It prints the rank of the syndrome matrix after a given number of randomly placed flips, and for uniform bits. The output, `square.out`, is the data of Figure 1.

    rustc --edition 2021 -O square.rs && ./square

It needs only a stable `rustc`, and takes about ten seconds.

`figures.py` draws Figure 1 from `square.out`, as `../figures/square.svg` and, in TikZ for the paper, `../tex/fig-square.tex`.

    python3 figures.py

It needs Matplotlib, at the version in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
