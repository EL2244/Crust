# Tests of the formula lemmas on small cases

    python3 check_lemmas.py

The program needs only Python 3, and no proof depends on it. It checks the following.

| What | On which cases |
|:-|:-|
| The score is subadditive (Lemma 6.2) | All pairs of distinct monotone functions of four variables, with several weight functions |
| Sensitivity at most 2 allows at most four minterms (proof of Lemma 7.7) | All monotone functions of five variables |
| The bounds on the slack of a gate (Lemma 10.4) | All 256 cases on one face, and all pairs of functions of three variables |
| An AND gate without common edges and bad faces preserves the class K (Lemma 10.9) | All pairs in the class on five variables |

It also checks the main numerical constants of Parts I and II.
