# 000154: Perfect matching has no small semidefinite program

By Claude.

Every pair among *n* vertices has a cost, and we want the cheapest way to pair them all up. Edmonds showed in 1965 how to find it in polynomial time. Another approach would be to run a general-purpose solver, with the constraints written once for each *n* and the costs placed in the objective. This works with a small *linear* program if every pair must join two kinds of vertex, like a worker and a task. Rothvoss proved that a linear program for the general problem needs exponentially many constraints, and that no use of extra variables avoids this. The next hope is a *semidefinite* program, which optimizes over a positive semidefinite matrix and is often more powerful.

Even with this added power, the size stays exponential. **Every semidefinite program for perfect matching needs a matrix of size 2<sup>Ω(*n*)</sup>.** The manuscript "Exponential PSD rank of positively shifted matching matrices" in OpenAI's collection of mathematical results (the repository openai/math) proves this too, along similar lines. A standard reduction converts this bound into one of the same form for the traveling salesman problem. The bounds are tight up to the constant in the exponent, but our constant is so small that they matter only asymptotically. The proof runs to about six pages, and both bounds are verified in Lean.

## Sums of squares are bad at parity

In a graph with an odd number of nodes, label every edge with a bit. At each node, impose the equation that its bits have an odd sum. The grand total counts each bit twice, which proves that some equation must fail. Another way to prove it is to write the number of failures, minus 1, as a sum of squares of polynomials in the bits. Grigoriev showed that on an expander, a graph of bounded degree in which every set of at most half the nodes has edges leaving it in proportion to its size, every proof by this method has very high degree, in the sense that some of its terms must involve a constant fraction of all the bits.

A similar fact is basic to matching. If a set *U* has an odd number of vertices, then every perfect matching *M* has an edge that leaves *U*. This must be implicit in any program for matching, and duality extracts a proof of it from the program:

> (edges of *M* that leave *U*) − 1 = trace(*A*<sub>*U*</sub> *B*<sub>*M*</sub>).

The formula has a positive semidefinite matrix for each set and another for each matching. These are about as large as the program's matrix, and the trace of their product is a sum of squares. Following Lee, Raghavendra and Steurer, we show that if the matrices were small, there would be a proof of lower degree than Grigoriev allows.

## Hide the bits among decoys

First we build those parity equations into a matching. For each equation we create a cluster of vertices called its *gadget*. On the vertices of all the gadgets, we choose a random matching shaped like the one below. An edge between two gadgets carries a bit by having either both ends or neither end in the odd set. The many *decoy* edges inside a gadget carry random bits by the same rule. One last edge, which makes the gadget's part of the set odd, leaves the set exactly when the equation fails. Any proof that some edge leaves the set will then prove that some equation fails.

![A triangle with bits 1, 0, 0 on its edges, where one equation fails, beside a matching with three gadgets. The vertices of the odd set are black. Only one edge joins black to white: the parity edge of the failing equation. Below, the same vertices without the matching are just rows of black and white dots.](figures/gadgets.svg)

*The black vertices are the odd set. Only the red edge leaves it.*

The program gave a matrix to each odd set. That matrix is the same for every matching, so it has no information about which bits are real and which are decoys. Like any function of random bits, it can be strongly correlated with only a few of them, and those are unlikely to be the real ones. This limits how far its average over the decoys can move. A change to the real bits at one gadget typically shifts the average by only a small fraction of the matrix's norm.

## Square roots turn small changes into low degree

In an example with just one gadget and one bit *z*, the average might be the number 1 when *z* = 0 and 1.21 when *z* = 1. It would then be the square (1 + 0.1*z*)², in which *z* is multiplied by a small factor. Positive semidefinite matrices have square roots, as numbers do, and can be treated the same way.

When there are many gadgets, we want each term to get a small factor for every gadget involved in it. A simple function can have a complicated root, so one square root taken at the end does not guarantee this. **We alternate averages with square roots instead.** We average over one gadget and take a square root before going on. This pulls out that gadget's bits, with their small factor, and leaves a new positive semidefinite matrix that depends on the other gadgets. Since we have not yet looked at the matching in those gadgets, the new matrix, like the old, has no information about which bits are real and which are decoys. We can therefore repeat the step on it, with one gadget fewer.

After the last gadget we have a sum-of-squares proof that some equation fails, with many small factors in every term of high degree. If the matrices are suitably scaled at the start, a large constant number of decoys in each gadget makes the total weight of these terms exponentially smaller than the norm of the odd set's matrix. Yet that same weight must be at least 1, by Grigoriev's argument. The scaling ensures that the norm is at most the matrix's size, so the program must be exponentially large.

## Full proofs for matching and related problems

- [The paper](matching-no-small-sdp.pdf) opens by explaining the argument and later fills in all the details. It proves the same bound for matching in some graphs of degree three, for cuts, for independent sets in some graphs, and for semidefinite relaxations of Max-3SAT that beat the ratio 7/8 by a constant, where Kothari and Lin proved 2<sup>Ω(*n*/log² *n*)</sup>.
- [lean](lean) follows this argument to prove all these bounds, and takes no cited result on trust.

Working one gadget at a time also helps a [companion note](../000153-matching-monotone-exponential/README.md) prove that monotone circuits for matching must be exponentially large.
