# The reduction on toy instances

    python3 check.py

This takes under a minute, and needs Python 3.8 or later and no libraries. Its output is in `check.out`. The reduction itself is the function `new_row`, which has two lines.

The script follows the worked example of [the paper](../lwr-from-lwe.pdf), and counts how often rounding the label goes wrong there. It then tries every secret, sample and coin at two toy sizes, and checks that the reduction turns an LWE sample into exactly an LWR sample for the new secret, and that the new unknown is uniform whenever an old one is a unit. Last, it computes two numbers whose bounds the Lean also proves: the loss in the example of Section 6.1, and the probability in Section 7.3 that Alice fails to recover the key.
