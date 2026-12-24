# The five-party example

`python3 five_parties.py` enumerates every sharing of every secret for five parties with threshold 3 modulo 1019. It prints the numbers quoted for this example in Sections 3.1 and 4 of the paper, among them the fraction of sharings that satisfy the relation between integers, both modulo 1019 and in the limit of large primes. Its output is in `five_parties.out`.

`python3 figures.py` writes Figures 1 and 2 of the paper as TikZ text to `../tex/fig-fading.tex` and `../tex/fig-squares.tex`, and their titled versions as svg to `../figures`. The stored svg files are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.

The programs need Python 3, numpy and matplotlib, which are pinned in `requirements.txt` and installed with `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`. Each takes under a minute. No proof depends on them.
