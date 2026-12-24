# Programs

Neither program needs a library, and no proof depends on them. `walk.rs` needs only a Rust compiler (rustc), and `costs.py` only Python 3. The output of each is beside it.

## The walk at a toy size

`walk.rs` runs the protocol of Section 7 of the paper, computing every code that the parties send.

    rustc -O walk.rs
    ./walk 7 6 1 30 1      # q, n, lambda, sessions, seed

Even at length 6, a session has four million codes. Code equivalence is easy at this size, so the program shows the mechanism and keeps nothing secret. It reports three things.

- **The keys agree.** Bob's guess equals Alice's bit in about 53% of the runs, and the majority vote does the rest.
- **A relay leaves no trace.** Using both parties' masks, the program checks that each relayed code is the masked stair that the proof predicts. A sixth argument of 1 makes Bob ignore his mask when he picks from Alice's list, and this check then fails.
- **The levels cancel.** The table counts guesses of 1 minus guesses of 0, for each level and each value of Alice's bit. Up to sampling error it is zero everywhere but at the top.

## Costs

`python3 costs.py` computes the paper's figures for the attacks (Section 5.2) and for the size of a session (Section 6.2).
