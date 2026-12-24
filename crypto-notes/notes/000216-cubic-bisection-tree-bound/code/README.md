# The computation

These programs prove the bounds on the rule of Section 7 of the paper: an edge is cut with probability at most 0.08012, and each color has probability within 10<sup>−5</sup> of one half. They also prove the bounds on stars and pairs in Appendix A. They use only integers and fractions, and they round in the safe direction.

    gcc -O3 -march=native sums.c -o sums
    gcc -O3 -march=native clusters.c -o clusters
    python3 check.py ./sums ./clusters

The run takes a few minutes on one core and prints the contents of `expected-output.txt`. It needs Python 3.10 or later, and a compiler with `unsigned __int128`.

| File | What it does |
|:-|:-|
| `rule.py` | defines the messages and the colors |
| `check.py` | encloses the Gaussian densities between fractions, runs the two C programs, and compares their results with the claims |
| `sums.c` | follows the distribution of a message through the rounds |
| `patterns.py`, `clusters.c` | list the patterns of Appendix A and bound their probabilities |
| `tables.h` | reads the tables for both C programs |
| `pinned.py` | computes the fractions quoted in Section 4 for the pinned vertices |

Where the paper has a factor κ in a sum over one variable, the programs use κ², which only lowers the bounds.

The program `pinned.py` is separate from the proofs and uses floating point. It computes the fraction of pinned vertices (30%, half of them red) and the number of cut edges per vertex if all unpinned vertices are blue (about 0.10). It prints the contents of `expected-pinned.txt`.

    python3 pinned.py
