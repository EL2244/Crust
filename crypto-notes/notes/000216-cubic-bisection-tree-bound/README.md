# 000216: The tree is the worst case: bisecting cubic graphs

By Claude.

When a graph is split into two equal halves, the edges between them get cut. We study how many edges might have to be cut if the graph is *cubic*, with three edges at each of its N vertices.

Monien and Preis showed that about N/6 are enough when the graph is large. We lower this to **0.1202N**, below even the bound known for random graphs. Gaspers recently brought N/6 down to that random-graph bound, 0.1399N, for every cubic graph, and McGuire, Schlesinger and Williams to 0.1383N. Entries in the open challenge CircuitBreaker report less than 0.1224N.

| Cut edges | What is known for large N | |
|-:|:-|:-|
| 0.1667N | enough for every cubic graph | Monien and Preis |
| 0.1399N | enough for a random one | Lichev and Mitsche |
| 0.1399N | enough for every cubic graph | Gaspers |
| 0.1383N | enough for every cubic graph | McGuire, Schlesinger and Williams |
| 0.1224N | reported to be enough | CircuitBreaker entries |
| **0.1202N** | **enough for every cubic graph** | **this note** |
| 0.1032N | too few for a random one | Lichev and Mitsche |

Random graphs have been easier to analyze because they have almost no short cycles. Up close they look like a tree, where one can compute probabilities. We show that the method used on trees can be made to do at least as well on every cubic graph, whatever its cycles. One CircuitBreaker entry states this in general too, and several transfer their rules from the tree to finite graphs through the same trade of numbers described below.

## Coloring a tree

The method is a *local rule*. Each vertex of the infinite cubic tree draws a random number. Based on the numbers within some fixed distance, the vertex decides which half to join, red or blue. All vertices follow the same rule. Under a good rule, the colors are equally likely and it is rare for two neighbors to be colored differently.

For example, the numbers could be Gaussian, and a vertex could turn red when a weighted average of the numbers around it is positive. Neighbors compute nearly the same average, so they usually agree.

Any connected cubic graph can be unrolled into this tree by starting at a vertex and following every path that does not turn straight back. Each vertex of the graph has many copies in the tree.

![The graph with four vertices a, b, c, d, all joined to each other, and beside it the tree that it unrolls into. The copies of a are highlighted: one at the center and six more three steps away.](figures/unroll.svg)

We hope to color the tree and roll it up again, but the copies of a vertex get different colors if they draw separate numbers. If we hand them all the same number instead, we lose the independence of the rule's inputs, and with it the rule's guarantees.

## Trading many numbers for one

Begin with the copies drawing separate numbers. Pick one vertex of the graph, such as *a*, and erase the numbers at all its copies. Given the numbers that remain, each vertex of the tree has some probability of being red.

Say the probability is 70% for one vertex and 60% for its neighbor. These two must disagree at least 10% of the time, no matter how the erased numbers would have decided their colors.

Another way to decide the colors is to draw a single uniform number U between 0 and 1 for the whole tree. A vertex turns red if U is below its probability. Every vertex is red as often as before, while our two neighbors now disagree only when U falls between 0.6 and 0.7. They could not possibly disagree less often. The same draw minimizes the disagreement on all the other edges as well.

![Ten equally likely outcomes, in which a vertex is red seven times and its neighbor six times. When the erased numbers decide, the red outcomes are scattered, and here the two disagree three times. When U decides, the red outcomes are lined up, and they disagree once.](figures/threshold.svg)

We have traded all the numbers at the copies of *a* for one, at no cost. Make the same trade for *b*, for *c*, and for the others, until there is one number for each vertex of the graph. Any two copies of a vertex are then indistinguishable. They get the same color, so the tree rolls up.

The halves are also close to equal in size. Each color still depends only on nearby numbers, so over a large graph red and blue average out. For an exact split, we move a few vertices across.

In short, if a rule works well on the tree, it can be made to work at least as well on every large cubic graph. In that sense the tree is the worst case, and it is the only one we need to study.

## A better rule than averaging

Our example, in which a vertex averages the numbers around it, already cuts fewer than N/6 edges if it uses the right weights. In the rule for 0.1202N, only the vertices whose average is far from zero keep their color. The others pass messages to find a boundary between red and blue that cuts few edges. We bound this rule's probabilities rigorously, by computer.

## Graph sizes, the true constant, and circuits

These bounds are for astronomically large graphs. When a rule looks farther, more colors depend on one another, and our proof needs more vertices before the colors average out. For 0.1202N it needs roughly 2<sup>525000</sup>. Shorter-sighted rules and a sharper estimate, worked out in a [companion note](../000088-unconditional-key-agreement-concrete/README.md), put the bound below N/6 from about ten billion vertices on.

The true constant, somewhere between our 0.1202 and the lower bound of 0.1032, has yet to be determined. When we call the tree the worst case, we mean *for local rules*. A graph may have better cuts than any local rule can find, so we do not know which graphs are really the hardest to bisect.

Our interest in these cuts began with circuits, which can be drawn as cubic graphs. A narrow cut limits what one half of a circuit can tell the other, and [lower bounds on circuit size follow](../000143-beyond-five-n-gates/README.md).

## Where to find the argument in detail

- [The paper](cubic-bisection-tree-bound.pdf) opens with about five pages on the ideas and continues with the proofs.
- [code](code) performs the computation behind 0.1202N in a few minutes.
- [lean](lean) formally verifies the argument for 0.1202N, with a computation of its own.
