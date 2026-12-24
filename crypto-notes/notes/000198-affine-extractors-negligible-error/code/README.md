# An imaginary slice on twelve bits

`slice.py` works the example in Section 2.2 of [the paper](../affine-extractors-negligible-error.pdf), the trace of *x*⁷ on the field of size 2<sup>12</sup>. It computes the rank ρ in three ways: on the slice where three conjugates are zero, from the whole polynomial in the conjugates, and from the function's truth table. The first should be the smallest, the other two should agree, and each value of the function should have probability at least ρ.

    $ python3 slice.py
    rho on the slice                 0.2891
    rho in the conjugates            0.3799
    rho in the input bits            0.3799
    probability of the rarer value   0.4941

It needs only Python 3. No proof depends on it.
