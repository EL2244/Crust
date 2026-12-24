# Code

Run each program with `python3 NAME.py`.

- [toy.py](toy.py) is the reduction of the paper's Section 3, on a graph with three classes of 48 vertices and exactly one triangle. Its Eve computes every value and returns the index, so the program shows the masking and the sharing of products, and is no faster than a direct search.
- [products.py](products.py) checks the ten bounds on rectangular matrix products in the paper's Table 1, in interval arithmetic. This is a step in the proofs of the thresholds 2.2323 for triangles and 3 for 4-cliques. It needs mpmath, which is pinned in `requirements.txt`; install it with `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`.
