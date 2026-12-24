# The paper's two examples, on formal variables

`python3 normal_forms.py` takes under a second and needs only Python 3, with no packages. It implements the paper's completions and its reduction steps for the ideal world, under one key, and prints:

- the real and the ideal database after each round of the lap;
- the example in which twelve rounds give two normal forms, and thirteen give one.

It works with databases as sets of entries. It does not run the simulator's reversible circuits, and no proof depends on it.
