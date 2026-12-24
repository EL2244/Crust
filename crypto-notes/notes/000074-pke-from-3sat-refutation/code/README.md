# Code for the map of hypotheses

[figures.py](figures.py) draws the map of hypotheses from the exponents in the paper. It writes `figures/hypotheses.svg` for the web page and `tex/fig-hypotheses.tex` for the paper.

```
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
python3 figures.py
```

It needs Python 3 and Matplotlib. The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
