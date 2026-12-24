# The numbers in the paper

Run each program with `python3 NAME.py`. Its output is in the `.out` file beside it. They use mpmath, NumPy and SciPy.

| Program | What it evaluates |
|:-|:-|
| levels.py | The detection levels of both tests, their chances of a false warning, and the limit for all black-box tests |
| baseline.py | The bound for decoders that merge lists in up to three levels, against the baseline |
| attacks.py | The cost formulas of published decoders by number of errors, and how far within the baseline they are |
| figures.py | The coordinates of the two plots in the paper |
| failure.py | The bound on the probability that an attempt of the key exchange fails |

levels.py and failure.py work with 60 digits. None of the programs uses interval arithmetic.
