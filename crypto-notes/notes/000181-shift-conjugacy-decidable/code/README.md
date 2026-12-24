# Computing the obstruction

These programs compute the class of Theorem 3.1 of [the paper](../shift-conjugacy-decidable.pdf) on small examples, and test it against what is already known. No proof depends on them. They need Python 3 and the packages pinned in `requirements.txt`, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs.

    python3 check_obstruction.py    # the tests below; a minute or two
    python3 check_identities.py     # examples and matrix identities of the paper

| Test | Result |
|:-|:-|
| 40 random triangles of steps, with entries of either sign | The triangle identity (11.1) holds mod 2, 3 and 4, and the number mod 2 agrees with formula (11.2). |
| 200 random steps *RS* → *SR* with non-negative *R* and *S*, between mixing shifts with a missing period | Every class is 0. |
| The shift equivalence between the two 7 × 7 matrices of Kim and Roush | The class is 1 in Z/2. |
| Rotations and exchanges of length up to 4, acting on random polynomial matrices | The residues mod 2, 3 and 4 are those of Lemma 12.4, whatever the matrix. |

## The method

`sgc(R, S, m)` in [obstruction.py](obstruction.py) takes integer matrices of any sign and returns the sign-gyration number mod *m* of the step *RS* → *SR*. The numbers depend on how the vertices are ordered. When *RS* and *SR* define infinite mixing shifts their class does not, and `vanishes` says whether it is zero.

The program counts orbits as in Lemma 11.2. What an orbit contributes depends on its parallel edges only through their relative order. We therefore list one orbit, or pair of orbits, for each order, and multiply by the number of ways to choose the edges. That number is a product of binomial coefficients, and it also makes sense for negative entries.

`sgc_of_word` finds the number of a word that acts on the rows of a polynomial matrix with constant term *I*. It drops all terms of degree greater than *m*, as Proposition 12.2 allows. It then breaks each letter into the steps in the proof of that proposition, and adds up their numbers.

The search in Proposition 11.6 for steps that induce a given isomorphism is not implemented. Nor are the rest of the algorithm and the construction of a conjugacy.
