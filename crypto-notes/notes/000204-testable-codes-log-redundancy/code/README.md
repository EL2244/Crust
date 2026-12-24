# Figures

`figures.py` writes the figures `labels` and `strips`, each as an svg in `figures` and as TikZ in `tex` (`fig-labels.tex` and `fig-strips.tex`). For `labels` it encodes the 16 positions in the extended Hamming code of length 8, and asserts that the check shown reads four bits of even parity. For `strips` it projects a plain loop and a loop with a half twist.

```
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
python3 figures.py
```

It needs Python 3 and matplotlib, and takes a few seconds.
