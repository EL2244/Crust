# The simulation, on tiny machines

[simulate.py](simulate.py) is the algorithm of [the paper](../ram-time-in-less-space.pdf): the four procedures of Figure 3, and the polynomials of Section 4. It is meant to be read beside the proof, which does not depend on it.

[check.py](check.py) fills the two registers with random data and runs the algorithm on random machines. It checks that each replay returns the right state and restores the registers, including the replays that interrupt another one, and that the stack holds no more calls than the paper allows.

    python3 check.py

This needs only Python 3 and takes about half a minute. Because the algorithm takes exponential time, the complete runs are smaller than the paper's parameters allow: they have at most four steps, and those of more than two have words of one bit. Two further runs have the paper's shape, with eight steps and all three kinds of read in Figure 2. In each of those, only two of the many inner replays are executed, and the rest are answered from an ordinary run of the machine. The program tests correctness and does not measure space.
