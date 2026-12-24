# Adding up the equations without a choice

[sweep.rs](sweep.rs) is the algorithm of Section 2 of [the paper](../choiceless-cannot-solve-equations.pdf), modulo 2. It goes through the vertices of the grid in order, and keeps all the ways of writing the running total in a decision diagram of nested sets. It uses an order on the vertices and edges, but it treats all the unknowns of an edge alike, and all the equations of a vertex alike.

For each system, it checks that the total is 0 = 0 without a twist and 0 = 1 with one. It also counts the sets at the widest level of a running total:

| Grid | *m* = 2 | 3 | 4 | 5 |
|:-|-:|-:|-:|-:|
| Three dimensions, no labels | 2 | 2 | 2 | 2 |
| Two dimensions, labels | 8 | 8 | 8 | 8 |
| Three dimensions, labels | 64 | 128 | 256 | 512 |

It takes both the labels and the third dimension to make the count grow. No proof depends on this program.

    rustc --edition 2021 -O sweep.rs && ./sweep 5

This needs only a stable Rust compiler and takes a minute or two.
