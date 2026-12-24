# The numerical steps

    python3 constants.py

This checks the numerical inequalities in the proof of Theorem 3.3 of [the paper](../lwe-kem-from-one-instance.pdf), for all three parameter sets. It computes the probability that some padding fits, the solver's success probability and its number of trials. It also evaluates the loss in Corollary 4.2 and the sizes of keys and ciphertexts. The cost of a Gaussian elimination in gates is counted by hand in the paper, and is an input here.

The program needs only Python's standard library and takes about a second. To try another set, add a column to its table.
