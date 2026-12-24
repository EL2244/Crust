# Two examples, multiplied out

`check_examples.py` checks two examples of [the paper](../matrix-mortality-undecidable.pdf) in exact arithmetic. No proof depends on it.

- It builds the matrices for the one-rule machine of Example 5.3, multiplies the 33 that its walk uses into a product *W*, and confirms that *RWR* = 0.
- It confirms that the wrong computation of Section 6 and Remark 7.3 passes the test in SL₃(ℤ) when the signs are all +, and fails when they alternate. A correct computation passes with alternating signs.
- It solves equation (7.2) for that wrong computation and confirms the carries −4794, +4794 and 0 in the table of Section 6.

Run `python3 check_examples.py` with Python 3.8 or later. It stops with an error if a check fails. Its output is stored in `check_examples.out`.
