# The short refutation, line by line

`python3 short_refutation.py` builds the paper's formula for four toy games and refutes it as Section 5 describes, using only the axioms and the three rules of cutting planes. The refutations take about seven lines per clause, whether the weights have 3 bits or 34.

`python3 sizes.py` checks the paper's choice of parameters for 19 ≤ *w* < 400, and finds where the lower bound for small coefficients overtakes the number of clauses. That happens at *w* = 133, with about 2<sup>130</sup> clauses.

Both need only Python 3, take a few seconds at most, and stop with an error if a check fails. The paper's proofs do not depend on them.
