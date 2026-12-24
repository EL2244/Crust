# Code for eKEM

| Folder or file | What it has |
|-|-|
| [implementation](implementation) | The scheme at full size, in Rust |
| [attack](attack) | The scheme and the attacks at toy size, and the estimates of their cost, in Python |
| [checks](checks) | The numerical steps of the proof, and the Lean definitions run on test vectors |
| [figures.py](figures.py) | The plot of the cost of the overlap attack; `python3 figures.py` writes `figures/cost.svg` and `tex/fig-cost.tex` |

To see how the scheme works, start with [attack/toy.py](attack/toy.py).

The programs need a stable Rust toolchain, a C compiler, and Python 3 with the packages in `requirements.txt`, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs.

The stored svg figures are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
