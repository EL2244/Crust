# Testing the determinant lemma

`check_lemma.py` tries to break Lemma 5.1 of [the paper](../aaronson-ambainis-proof.pdf) by brute force. It goes through every subset of the four-dimensional cube, gives each point its most favourable set *Q*, and compares the two sides of the inequality, once with equal costs and once with unequal ones. It also checks the example of Section 3.3. No proof depends on it.

    python3 check_lemma.py

This needs Python 3.8 or later and takes about ten seconds.
