# Code for eKEX

- [implementation](implementation/) runs the key exchange. It has a byte-level specification, a Rust crate and a second program that checks the first.
- [checks](checks/) verifies the numerical conditions in the security proof, and holds the 160 code sizes of the assumption.
- [attack](attack/) runs our algebraic attack on small codes, and computes the paper's estimates for attacks on the codes.
- [figures.py](figures.py) draws the figure of Section 6 from `attack/estimates.out`. Running `python3 figures.py` writes `../figures/attacks.svg` and `../tex/fig-attacks.tex`.

The programs need Python 3, stable Rust (rustc and cargo) and a C compiler. The figure also needs the package in [requirements.txt](requirements.txt) (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored `attacks.svg` is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
