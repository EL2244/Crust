# Attacks on the assumption

Section 6 of the paper describes an algebraic attack on code equivalence and estimates what it and several other attacks would cost against eKEX. `attack.rs` runs the algebraic attack on small codes, and `estimates.py` computes the estimates.

## The attack on small codes

The attack guesses which coordinates of one code correspond to a few coordinates of the other. It then solves one linear system for each code, whose unknowns are the monomials of some degree. The solution gives every coordinate a label, and if the guess was right, corresponding coordinates get the same label.

    rustc -O -C target-cpu=native --edition 2021 attack.rs
    ./attack given 84 21

The two numbers are the length and the dimension of a random self-orthogonal code over F_37. There are three experiments. `attack.out` records them at several sizes, which take under two minutes of processor time in all.

| Command | What it does | Result in `attack.out` |
|-|-|-|
| `given` | Solves ten instances from the right guess, and tries each with a wrong guess as a control | At five sizes, of degree 3 and 4, all 50 instances are solved and no wrong guess gives a match. |
| `search` | Solves ten instances with nothing given, by trying every guess | Nine are solved at length 21. The labels are short at this size, and in the tenth instance two coordinates share one. |
| `ranks` | Compares the dimensions of the polynomials modulo the squares of the coordinates with the series that predicts them | They agree at four sizes, in every degree up to the first where they vanish, which is at most 5. |

The program uses dense Gaussian elimination and tries the guesses one by one, so it is limited to a few thousand unknowns. The estimates assume a sparse solver and a collision search among the guesses. They also use the all-ones vector and the further savings that the paper describes under "Less guessing". This program runs only the basic form of the attack.

## Instances of any size

    ./attack instance 5196 1045 > instance.txt

This draws a uniform self-orthogonal code and a uniform permutation from the system's random source. It prints the echelon basis of the code and then that of the permuted copy, one vector to a line, and does not keep the permutation. The size shown is the one of lowest rate in the assumption of eKEX, and takes about half a minute.

## The estimates

    python3 estimates.py ../checks/sets/eKEX-321.txt

This needs only Python's standard library, and its output is `estimates.out`. All costs are binary logarithms, rounded down. The first table has a row for each of the 160 triples.

| Column | Meaning |
|-|-|
| `N`, `k`, `P` | The length, the dimension and the cost that the theorem assumes |
| `codewords` | Matching codewords of low weight, with quantum search |
| `discounted` | The discounted estimate for the algebraic attack |
| `one computation`, `many copies` | Two imagined attacks from Appendix A, for which no algorithm is known |
| `algebraic`, `classical` | The algebraic attack in the cheaper of its two forms, with quantum and with classical collision search, at rates below 1/3 |
| `D`, `m`, `unknowns` | Its degree, the number of coordinates that it guesses, and the logarithm of the number of unknowns |

Below the table come the least values over all triples, the cost of the basic form at the start of a run, the cost of recovering one mask of the protocol, and the standard estimate for the primal lattice attack on the protocol's short vectors. That estimate is a heuristic upper bound on the cost of finding them.
