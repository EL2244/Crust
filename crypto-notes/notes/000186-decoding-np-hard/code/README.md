# Code for the figures

[figures.py](figures.py) samples four random tests for each of 48 positions and computes the words of the solution, of eight wrong assignments and of their XOR. It draws them in `figures/crowd.svg` and, for the paper, in `tex/crowd.tex`. It also prints the weights in the paper's second figure, as in [figures.txt](figures.txt).

```
python3 figures.py
```

It needs only Python 3.
