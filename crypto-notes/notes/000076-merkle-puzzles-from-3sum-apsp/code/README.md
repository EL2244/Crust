# The reduction at toy size

`toy.py` follows Section 3 of the paper. Its input is a table with arrays of 64 twelve-bit strings, which it cuts into pieces of length 4. It counts and lists on an input that has no solution, and again after planting one. It needs only Python 3 and takes about twenty seconds.

    $ python3 toy.py
    23 candidates - 23 false positives = 0; exhaustive search finds 0.
    9 candidates - 8 false positives = 1; exhaustive search finds 1.

Eve is played by exhaustive search, so nothing here is faster than brute force. She inverts the function Φ of Part II, which is undefined wherever its Gaussian elimination fails. That is her only weakness, so in place of the redrawing of Section 3.4 the program just asks again in a random basis.

`parameters.py` evaluates the parameters of Part II for lists of 2<sup>100</sup> vectors and τ = 1.9, and prints the size of a piece and the number of calls to the inverter that Section 5 quotes. Its output is in `parameters.out`.

    $ python3 parameters.py
