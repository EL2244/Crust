# Estimates of attacks

These programs compute the costs of attacks that the paper quotes in "How hard is the problem?" and derives in Part V. They evaluate cost formulas, and do not run the attacks.

    python3 estimates.py

This takes about twenty seconds and needs Python 3.11 and NumPy. Its output is in [estimates.out](estimates.out). The formulas for decoding are in [classical.py](classical.py) and [quantum.py](quantum.py), as functions of the length, the number of parity checks and the number of errors. Their ranges of parameters suit codes like ours, of rate near 1/2 with about √n errors.

The estimate for algebraic attacks rests on a heuristic for how many unknowns linearization can determine in each degree. [counters.cpp](counters.cpp) tests it in degrees 2 and 3, by solving small random instances.

    c++ -std=c++20 -O3 -march=native -o counters counters.cpp && ./counters

This takes about seven minutes. Its output is in [counters.out](counters.out).

[stretches.cpp](stretches.cpp) measures, on longer instances, how much degree 2 gains when the attacker fits the order of the positions to the instance. It takes about half a minute, and its output is in [stretches.out](stretches.out).

    c++ -std=c++20 -O3 -march=native -o stretches stretches.cpp && ./stretches
