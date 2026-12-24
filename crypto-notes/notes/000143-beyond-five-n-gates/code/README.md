# The weights and the final sum

    python3 check.py

This checks, in rational arithmetic, that the weights of the AND gates satisfy the inequalities of Section 9.3, and that the sum in Section 9.5 leaves each party with hidden bits at 5.23*n* gates. It takes under a second and prints `expected-output.txt`. It needs only Python 3.

It takes as given the cut probability and bias of the local rule, and the frequencies of its stars and pairs. The programs for those are with the [note on cubic graphs](../../000216-cubic-bisection-tree-bound/README.md).
