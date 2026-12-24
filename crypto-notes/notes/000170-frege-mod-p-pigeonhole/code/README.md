# The small examples

`python3 check_examples.py` needs only Python 3 and runs in a few seconds. It works modulo 2, and its output is in [check_examples.out](check_examples.out). No proof depends on it.

- It computes the dimensions and ranks of Figure 1 by Gaussian elimination, and checks them against the bounds that good matchings give.
- It runs every test on the padded fakes: the six seatings of the front page, and the fakes of Figures 2 and 3.
- It builds the designs of degrees 1 and 3 by the step of Figure 4, and tests them.
- It finds the first *n* at which the bound of Theorem 11.1, for depth 3, exceeds the size of the pigeonhole formula. This is beyond 2<sup>600</sup> even with the constant *C* replaced by 1.
