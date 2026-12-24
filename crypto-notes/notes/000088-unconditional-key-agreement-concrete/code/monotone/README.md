# The constants of the random cut

These programs verify c and Λ for the five rows of Table 4 of the paper.

    ./run.sh        # all rows, in about half an hour on one core
    ./run.sh 1      # Λ for all rows, and c for the row used at size 2^43

The output of the full run is `expected-kernels.txt` followed by `expected-rules.txt`.

| File | Contents |
|:-|:-|
| `constants.json` | The depth R and the constants c and Λ of each row. |
| `kernels.json`, `check_kernels.py` | The numbers of Lemma 17.3, and the check of its four conditions, which give Λ. |
| `rules.json`, `rules.py` | The parameters of the rules of Section 18, and the functions Ψ<sub>t</sub> that they define. |
| `recursion.c`, `check_rules.py` | The distribution of the messages in each round, and from it the bound c. |
| `enclosures.py` | Rational bounds for π, exp and the Gaussian distribution. |
| `convolution.h` | Exact convolution of arrays of integers. |
