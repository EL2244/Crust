# Collisions in the base code

In the code used at sizes below 2<sup>45</sup>, two blocks might share a codeword. These programs bound the entropy that can be lost (Lemma 10.4 of the paper).

    gcc -O3 -march=native count.c -o count
    python3 check.py ./count

This prints `expected-output.txt`, in about six minutes on one core with AVX-512.

`check.py` reads the code from `../protocol/data/blocks.json` and does the linear algebra. `count.c` averages over the functionals, rounding up. Its vector `e` is the y of the lemma's proof.
