# The costs of attacks

`python3 estimates.py` computes the estimates in Section 4 of the paper. It needs only Python 3 and takes about half a minute. `estimates.out` is its output, with the best parameters of each attack.

`small.rs` runs the attack with lists on small instances, with 10 hidden rows among 157, and compares its rate of success with the formula that the estimates use. `small.out` is its output. This tests the probability of success, and not the number of bit operations for each entry of a list.

    rustc --edition 2021 -O small.rs && ./small
