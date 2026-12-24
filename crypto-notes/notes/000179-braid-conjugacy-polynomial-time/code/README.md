# The examples

`examples.py` applies braids to curves by the flip formula, and recomputes the examples in Part I of the paper:

- the curves of Figure 1;
- Example 3.1, the slowly converging braid on eight strands;
- the matching towers of Figure 3.

It does not implement the conjugacy algorithm, and no theorem depends on it.

Run `python3 examples.py`. It needs only the standard library, takes about a second, and stops with an error if a check fails.
