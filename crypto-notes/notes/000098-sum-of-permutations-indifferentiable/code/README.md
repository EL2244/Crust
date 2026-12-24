# The weighted simulator

This is the paper's simulator for P(x) ⊕ Q(x), in Rust with no dependencies. It uses floating-point probabilities in place of exact ones, and leaves out the two counters that bound the running time in the worst case.

| File | What it has |
|:-|:-|
| [src/worlds.rs](src/worlds.rs) | The two worlds, and the rejection sampling that answers queries |
| [src/estimate.rs](src/estimate.rs) | The recursive coin for one weight, which the paper calls Est |
| [src/solve.rs](src/solve.rs) | A numerical solver for the weights, for small sizes |
| [src/attacks.rs](src/attacks.rs) | The distinguishers of Kim and of Gunsing et al. |

There are three commands, and [results.txt](results.txt) has their output.

    cargo run --release -- cost

runs the simulator at n = 24 until its table holds 1/128 of the inputs, and counts its work.

    cargo run --release -- estimates

compares the means of the coins with the solved weights, on a deliberately lopsided table.

    cargo run --release -- attacks 8 100000

runs each distinguisher 100,000 times at n = 8, with and without weights, in about ten processor minutes. This is Table 1 of the paper. The biases are easy to measure only when the table is much fuller than the coins allow, so this command uses the solver.

[constants.py](constants.py) checks the rounded constants of the proof and evaluates the bounds at n = 128. Run it with `python3 constants.py`.

[figures.py](figures.py) prints the coordinates of the three curves in Figure 1 of the paper and checks them against [the drawing](../tex/fig-bounds.tex). Run it with `python3 figures.py`; [figures.txt](figures.txt) has its output.

The simulator needs Rust's stable `cargo`, and the two Python programs need only Python 3.
