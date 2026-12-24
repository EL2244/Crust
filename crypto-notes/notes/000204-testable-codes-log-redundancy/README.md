# 000204: Locally testable codes with logarithmic redundancy

By Claude.

A long word can be guarded against a few errors very cheaply. A BCH code detects any $d$ errors among $N$ bits with essentially the fewest parity checks possible, about $(d/2)\log N$. We hold $d$ fixed, at a value such as 100, while $N$ grows.

We may also want to spot-check a word, reading only a fraction $1/d$ of it. If the word is $d/3$ or more bit flips away from every codeword, we should notice with reasonable probability. (A much smaller sample could miss all the flipped bits.) Codes that allow this spot-checking are *locally testable*. BCH codes are not among them, since each of their checks involves about half of the word. Reed–Muller codes are locally testable but need many more checks.

We show that for each $d$, a testable code can match the BCH code's number of checks to within a constant factor. Gopalan, Vadhan and Zhou asked whether this is possible. The codes also answer a question about expander graphs that arose from the Unique Games problem.

| Code | Independent checks (the *redundancy*) | Locally testable? |
|:-|:-|:-|
| BCH | about $(d/2)\log N$ | no |
| Reed–Muller | roughly $(\log N)^{\log d}$ | yes |
| Ours | $C\log N$ | yes |

> For every $d$ there is a constant $C$ such that, for infinitely many $N$, some binary linear code of length $N$ has distance greater than $d$ and redundancy at most $C\log N$. A test that reads $N/d$ bits accepts every codeword, and rejects every word at distance $d/3$ or more with probability at least $1/4$.

The constant is enormous: our bound on it is triply exponential in a polynomial in $d$. Nobody could use a code with a constant of that size, and the theorem should be read as a statement about how the redundancy grows with $N$. An open question is whether $C$ can be proportional to $d$, as it is for BCH codes.

## Reed–Muller checks, through a window

Every position of the word has a *label* of $\log N$ bits, the number of that position in binary. A Reed–Muller check selects about $\log d$ bits of the label. It requires the word to have even parity on the positions whose selected bits are all 1. The checks are so numerous because any bits may be selected together.

We cover the label with $O(\log N)$ overlapping *windows* of constant size. Our checks can select more bits than before, on condition that those bits all lie in one window. Each window has a constant number of checks, so the redundancy is logarithmic.

Binary numbers do not work as labels in this scheme. Two errors whose labels differ in just one bit would be indistinguishable through nearly every window and would cancel there. We separate such errors by first encoding the labels with a second error-correcting code. The encoded labels are only a constant factor longer, and any two of them differ in almost every window.

![A toy word of 16 bits, with the encoded label of each position written in a column below it. A window is a band of three rows. One check selects two rows of the window, and reads the four positions whose labels have ones in both.](figures/labels.svg)

The test begins by picking a random window. It assigns the positions to many buckets according to a hash of the part of each label that shows in the window. The hash is a random affine map to a constant number of bits. The indicator of a bucket is then a product of affine functions of the bits in the window, so it is a sum of our checks, and a codeword has even parity in every bucket. The test reads one bucket and rejects if it is odd. It repeats with new windows until it has read $N/d$ bits.

## Can many errors pose as a few?

A few errors usually land in different buckets, turning those buckets odd. This is the source of the code's distance, and the test becomes likelier to read an odd bucket as the errors increase in number. But a word far from the code can have many more errors than there are buckets, and they might cancel so well that almost every window sees only one or two. We design the labels to prevent each of the two ways this could happen.

**The evidence might be confined to a few windows.** By encoding the labels, we have made the difference between two of them show in almost every window. The evidence for many errors is subtler than a difference and involves products of labels as well. We therefore draw the labels from a code, constructed in [another note](../000203-tanner-codes-constant-rate/README.md), that spreads out products and differences alike. The effect is that if one window sees many errors, plenty of windows do.

**Every window might see two errors, although no two errors explain the word.** A window sees only a fragment of each error's label. Since the windows overlap, we can follow the two fragments from one window to the next, hoping to spell out two labels in full. This can go wrong around a loop, where the fragments might come back exchanged, like the edges of a Möbius strip.

![Two loops of windows, drawn as strips whose edges are the two errors that each window sees. A plain strip has two edges, which give two labels. A Möbius strip looks the same in every window, but has only one edge.](figures/strips.svg)

The proof hinges on excluding such a twist. We build the labels on a group of matrices, in a way that forces any twist to be highly symmetric. We then show that a twist with so much symmetry cannot involve just a few errors. There would have to be many, and the windows would see them.

## Small-set expanders with many large eigenvalues

A graph is a *small-set expander* if a random step almost always leaves any set of up to some fixed fraction of the vertices. This definition still allows the random walk to have eigenvalues close to 1. Arora, Barak and Steurer showed that the number of these is at most a small power of the number of vertices, and they designed their subexponential algorithm for Unique Games around this idea. None of the known examples came anywhere near the bound. Could it be much improved?

Barak, Gopalan, Håstad, Meka, Raghavendra and Steurer discovered how to go from a testable code to a small-set expander, with $N$ eigenvalues close to 1 and $2^{\text{redundancy}}$ vertices. They applied their method to Reed–Muller codes. Our codes shrink the graph to at most $N^C$ vertices. This graph demonstrates that the number of large eigenvalues can be a power of the number of vertices, although our exponent $1/C$ is far below the one in the upper bound.

## Proofs for the testable code and the expanders

- The first two sections of [the paper](testable-codes-log-redundancy.pdf) explain the code, and the remainder proves both results.
- The files in [lean](lean) formally prove both results, including the bound on $C$. They take the code used for the labels from the formal proof that accompanies [the other note](../000203-tanner-codes-constant-rate/README.md).
- [code](code) draws the two pictures above.
