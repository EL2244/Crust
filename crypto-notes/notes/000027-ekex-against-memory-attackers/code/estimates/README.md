# Attack estimates at the new sizes

Section 6 of the eKEX paper derives the cost of several attacks on code equivalence, and the program `code/attack/estimates.py` of that note evaluates them. `sizes.py` imports its formulas and evaluates them over F_53 at the sizes of eKEX-402, for Section 6 of this paper.

    python3 sizes.py ../checks/sets/eKEX-402.txt

It expects the eKEX note in the neighbouring folder `000026-ekex-from-code-equivalence`, needs only Python's standard library, and takes about a minute. Its output is `sizes.out`, in which all costs are binary logarithms, rounded down. The table has a row for each of the 88 triples.

| Column | Meaning |
|-|-|
| `N`, `k`, `P` | The length, the dimension and the cost that the theorem assumes |
| `codewords` | The attack that matches codewords of low weight |
| `discounted` | The discounted estimate for the algebraic attack |
| `one computation`, `many copies` | Two imagined attacks, for which no algorithm is known |
| `algebraic`, `classical` | The algebraic attack in the cheaper of its two forms, with quantum and with classical collision search, at rates below 0.35 |
| `D`, `m`, `unknowns` | Its degree, the number of coordinates that it guesses, and the logarithm of the number of unknowns |

Below the table come the least values over all triples, and then the estimates for recovering one mask of the protocol. The last lines give the standard estimate for the primal lattice attack, which is a heuristic upper bound on the cost of finding the short vectors. The openings of the last commitments are much cheaper than the rest, but they hold only numbers that Eve may know, and the reduction draws them itself.
