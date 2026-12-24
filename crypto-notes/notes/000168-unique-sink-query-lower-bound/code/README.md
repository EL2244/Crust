# The cubes in Python

[`cube.py`](cube.py) is the construction of Section 3 of [the paper](../unique-sink-query-lower-bound.pdf). It draws an instance's secrets as they are needed, so it can answer queries in a few thousand dimensions. This counts the queries made by jumping from target to target in a cube of level 2:

```python
from cube import Instance, jumps
cube = Instance(level=2, dimension=1024, h=1)
print(len(list(jumps(cube, (0,) * 1024))))   # 139
```

[`check.py`](check.py) tests 21 cubes of dimension 6 or 8, with shortened blocks. It checks that every face has one sink, that there are no cycles, and that the first decoy hides its phase when Lemma 5.4 says it should. It finds that 12 of the cubes have a three-dimensional face that violates the Holt–Klee condition. It also computes the dimension at which the paper's bound passes *n*². It does not test the probability bounds, and no proof depends on it.

Run `python3 check.py`, which takes a few seconds and needs no packages.
