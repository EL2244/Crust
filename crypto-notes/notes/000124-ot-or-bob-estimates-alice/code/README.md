# Code for the figure

[figures.py](figures.py) draws the plane of the two ratios. It starts from the correlation and knowledge of Rabin's channel, applies the paper's rules for noise and XOR, and checks the two points named in the caption. It writes `figures/ratios.svg` for the README and `tex/fig-ratios.tex`, the same figure as TikZ text, for the paper.

```
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt
python3 figures.py
```

It needs Python 3. The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
