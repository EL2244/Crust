# Two small computations

Both need Python 3, and the first needs NumPy, which is pinned in `requirements.txt` and installed with `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`. Run each with `python3 NAME.py`. Each has its output beside it. No proof depends on them.

**[simulate.py](simulate.py)** computes the state of the walk and of the measured run step by step, in floating point and without sampling. It prints their losses against Grover's search, which are the table in Section 3 of the paper. It then checks the two proved bounds on 100 random attackers. It takes about two minutes.

**[slowdown.py](slowdown.py)** evaluates the paper's bound for running the walk without quantum random-access memory, at 2<sup>64</sup> blocks of 2<sup>20</sup> gates. It counts only the terms for moving data, and gives the factor quoted in Section 5.
