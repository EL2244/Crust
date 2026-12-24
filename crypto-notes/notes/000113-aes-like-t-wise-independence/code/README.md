# Constants and small cases

[constants.py](constants.py) evaluates the formulas of [the paper](../aes-like-t-wise-independence.pdf) in floating point. It checks that the entries of the tables in Sections 11 and 12 are rounded in the safe direction, and it prints the round counts for AES. It needs only Python 3.

[small_cases.py](small_cases.py) builds some of the operators and computes their norms directly. It needs NumPy, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs, and takes about ten seconds. No proof depends on it.

- In the three-word toy over a field of *q* elements, it finds the cosine 1/√*q* for each small *q* and *t* that it tries.
- For inversion on one byte and three inputs, it finds the norm 0.0733, just below the paper's bound of 19/256 ≈ 0.0742.
- For inversion on five bits and four inputs, it finds the slow eigenvalue 1 − 4/32.
- For inversion on three bits and seven inputs, which covers every representation of the symmetric group on the eight values, it finds the norm 0.7071 on what the scalings average to zero, below the bound θ₀ ≈ 0.8787 of Lemma 10.1(c).

Run each with `python3 NAME.py`. Their outputs are in [constants.out](constants.out) and [small_cases.out](small_cases.out).
