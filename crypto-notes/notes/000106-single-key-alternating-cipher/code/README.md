# Code

No proof depends on these programs. They need Python 3, and `chains.py` also needs NumPy, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs.

- `python3 bounds.py` computes Table 1 of the paper.
- `python3 chains.py` (needs NumPy) tries the count of Section 2 on random 16-bit permutations. It prints the number of chains and the number of keys that have one, as the queries are spread over larger subspaces. These are the two quantities of Figure 2.
