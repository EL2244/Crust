# Code

Both programs take a few seconds and need only Python's standard library. The proofs can be followed without them.

`python3 check.py` does three things.

- It replays the switching that is drawn on the front page and in Section 2 of the paper.
- It runs the switching of Section 6.2 on every position of three small clusters, in the groups F₂⁴, Z/17 and S₄. Whenever the switching succeeds, the program checks that the new equation holds, that the same queries collide, and that no other position with the same δ gives the same result.
- It recomputes the decimal constants of Sections 6 and 7 in exact arithmetic, and the examples for a 128-bit block.

`python3 yoyo.py` shows the excess of repeats that the attack on five rounds looks for (Section 4). It sets one value of f₂ so that a walk turns back at its middle step, and finds about three times as many repeated differences around that step as around nearby ones.
