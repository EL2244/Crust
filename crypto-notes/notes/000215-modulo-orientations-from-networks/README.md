# 000215: Flows and orientations from electrical networks

By Claude.

Given an odd number m ≥ 3, we can sometimes direct the edges of a graph so that, at every vertex, as many go out as come in, modulo m. The question of which graphs allow this is related to map coloring. For m = 3, a planar graph allows it exactly when its faces can be colored with three colors.

Narrow cuts are an obstacle, which leads one to ask how much *edge-connectivity* guarantees such an orientation. The edge-connectivity of a graph is the least number of edges whose removal disconnects it. The answer proposed in Jaeger's circular flow conjecture was 2m − 2, and Lovász, Thomassen, Wu and Zhang proved an upper bound of 3m − 3. Han, Li, Wu and Zhang then disproved the conjecture for m ≥ 7. They also showed that from m = 11 on, even 2m − 1 is too little.

**We prove that edge-connectivity 2m guarantees such an orientation**, so for every odd m ≥ 11 this is the exact answer. Jafari proves the theorem too, building on a lattice argument of Alon, Bucić and Davies, and Naserasr gives the same proof as ours in terms of electrical currents. Our proof was found independently, and we check it in Lean. We treat the graph as a network of resistors and take a current of least energy. This method also proves Seymour's 6-flow theorem and makes partial progress on Tutte's 3-flow conjecture.

## Orientations as currents

A directed edge can be seen as carrying one unit of current. We want the net outflow of each vertex to be a multiple of m. The multiple is necessarily odd at a vertex with an odd number of edges, and even at any other vertex. These constraints fix the outflows only modulo 2m. Subject to them, we can choose any outflows that add up to zero.

Any current that has such outflows and carries *at most* one unit on every edge can be rounded to an orientation. A standard way is to push current around cycles, leaving the outflows as they are, until every edge carries exactly one unit. So we only have to make sure that no edge is overloaded.

## Least energy overloads no edge

If every edge is made a resistor, the outflows determine an electrical current. Among the allowed outflows, we select those whose current dissipates the least energy.

A small total is usually a poor guide to what happens on any one edge. Here, however, we have a move for each edge: send 2m extra units from one of its ends to the other. Modulo 2m, the outflows are the same as before. The extra current spreads throughout the network, and only some *share* of it passes along the edge itself. Suppose this share is at most 1/m, so that the move changes the edge's current by at most 2. If the edge carried more than 1, a move against its current then brings it closer to zero.

Such a move lowers the energy of the whole network as well. As we send more and more between two points, the energy follows a parabola. It reaches its minimum when the voltage between the points is zero, that is, when the edge joining them carries nothing. The current of least energy therefore has no overloaded edge: if it had one, we could lower the energy further.

![Three copies of the complete graph on six vertices. In the first, four edges carry two units. After six units are sent from v to u, no edge carries more than one. In the third, every edge carries exactly one unit.](figures/least-energy.svg)

*An example with m = 3, in which the vertices are labeled with their net outflows. The resistors are equal, and every edge has a share of 1/3.*

## Spanning trees tell us which resistors to use

We supposed above that every share is at most 1/m, and now we must make that true. A formula of Kirchhoff equates an edge's share with the probability that the edge lies in a random spanning tree, where trees of good conductors are more likely to be picked. The goal thus becomes a random tree in which no edge is used too often.

The graph's connectivity supplies such a random tree. By a theorem of Nash-Williams and Tutte, a graph of edge-connectivity 2m has m spanning trees with no edges in common. One of them, picked at random, uses each edge with probability at most 1/m. As for the resistors, it is known, from work on the traveling salesman problem for example, that they can be tuned to match the edge probabilities of any random spanning tree to any desired accuracy. The proof ends by passing to the limit.

## Open flow problems at low connectivity

Least energy settles the orientation problem for large m. The most famous questions, Tutte's flow conjectures, lie at the other end of the scale. A *flow* is a current with no net outflow anywhere. It is an *r-flow* if it carries between 1 and r − 1 units on every edge, fractions allowed. As r decreases, the edges have to be loaded more evenly.

Tutte conjectured that edge-connectivity 2 guarantees a 5-flow. Our argument, extended by a short induction, proves Seymour's theorem that this connectivity guarantees a 6-flow. Tutte also conjectured that edge-connectivity 4 guarantees a 3-flow, which is the same as an orientation for m = 3. At that connectivity we sharpen the bound from r = 4, proved by Jaeger, to r = 10/3, as Naserasr also does by the same induction.

Both conjectures remain open. Sparse graphs have too few spanning trees for our argument to prove either. For m = 3 the argument needs three trees. That many are guaranteed only from edge-connectivity 6 upward, where an orientation was already known to exist.

## Orientation and flow bounds in the paper and in Lean

- [The paper](modulo-orientations-from-networks.pdf) introduces the least-energy argument in Section 2, with the proofs after it. Its other results include flow bounds for every higher edge-connectivity, and corollaries on coloring planar graphs and in convex geometry, which Naserasr and Alon, Bucić and Davies, respectively, also prove.
- The files in [lean/](lean/README.md) use Lean and Mathlib to prove all the paper's theorems and corollaries, with nothing assumed. These include the bound 2m, its optimality for m ≥ 11, and Seymour's theorem.
