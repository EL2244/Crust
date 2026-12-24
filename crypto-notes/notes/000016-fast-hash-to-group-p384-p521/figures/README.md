# Figures

`src/NAME.py` draws `NAME.svg` using Python's standard library and the [drawing kit of note 000002](../../000002-fast-p521-p384/figures/src/kit.py). The small curve is computed with [the reference code](../code/reference/), which also tests the statements of the two diagrams on small curves. The steps and costs are taken from [the C](../code/c/) and [its timings](../bench/).

```
figures/draw.sh            # draws all figures
figures/draw.sh --check    # fails if a stored figure differs from what its script draws
```
