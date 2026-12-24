# Checks of the proof

`check.py` verifies the sizes in Sections 7 and 8 of the paper and the main numerical inequalities of Sections 10 to 14. These are the bound on a decapsulation failure, the step from the general bound to 128 bits of security, the six cases of the sequential test, the running time of the reduction, and the error terms of Steps 1 and 5 in Section 13.

    python3 check.py

It needs mpmath, and its output is `check.out`. It computes with exact fractions, and with intervals where a logarithm or an exponential occurs.

The numbers of steps for basic operations, such as 120 for an update of a matrix entry, are counted by hand in the paper. The program takes them as given.

`definitions.py` is a hand-written copy of the definitions of eKEM in [Lean](../../lean/EKEM/Definitions), with the sizes as parameters and SHAKE256 as the hash function. It reproduces the aborts, lengths, identifiers, ciphertexts, shared keys and candidates of the 155 [test vectors](../implementation/src/tests/vectors.txt) with at most 64 positions, and it detects a wrong sign planted in any of five places.

    python3 definitions.py

It needs numpy and takes half a minute, and its output is `definitions.out`.
