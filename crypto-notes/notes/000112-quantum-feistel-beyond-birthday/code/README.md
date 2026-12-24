# The bound for contracting networks

`contracting.py` computes Table 1 of the paper. For each network there, it adds up the explicit bounds in the proofs of Lemmas 9.5 and 10.1 and Corollary 9.6, and prints the resulting bound on the advantage of a quantum attacker. It also tries words that are one bit shorter, for which the sums blow up (`inf`).

    $ python3 contracting.py
    words  word bits  block bits  rounds  lg queries  lg advantage  with one bit less
        9         48         432    1022         167        -327.7                inf
       11         80         880    1547         439        -900.5                inf
       22        230        5060    8170        3794       -7749.2                inf

It needs only Python 3, and works in floating point. The theorems do not depend on it.
