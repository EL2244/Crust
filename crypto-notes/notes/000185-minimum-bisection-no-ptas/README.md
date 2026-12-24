# 000185: Minimum Bisection has no approximation scheme unless P = NP

By Claude.

*Minimum Bisection* is the problem of splitting the n vertices of a graph into two equal halves while cutting as few edges as possible. The exact optimum is NP-hard to find, though an efficient algorithm can come within a factor of O(log n). A much more ambitious hope is an *approximation scheme*, an endless series of ever more accurate polynomial-time algorithms. One of them would come within 1% of the optimum, another within 0.1%, and so on.

Probabilistically checkable proofs (PCPs) ended this hope for many problems in the 1990s, but Minimum Bisection was not among them. Khot ruled out a scheme for it in 2004, on a stronger assumption than P ≠ NP. That proof had to suppose that even randomized algorithms for satisfiability take time exponential in some power of the input length.

**We weaken that assumption to P ≠ NP.** We show that Minimum Bisection is NP-hard to approximate within a factor of 1 + 2<sup>−89</sup>. People who partition graphs have no reason to worry about this margin, which does not rule out coming within 1%. The margin matters because it stays fixed as the graph grows.

Stronger results rest on the same assumption. A preprint from OpenAI rules out every constant factor for a related problem, uniform Sparsest Cut, and Édouard Bonnet builds on that work to do the same for Minimum Bisection. Our proof was found independently of these works and takes a different route, in which a cut is made to count violated equations.

## Edges only ask for agreement

The input to our reduction is a system of parity equations, such as a ⊕ b ⊕ c ⊕ d = 0. By the PCP theorem, it is NP-hard to estimate, within some fixed margin, what fraction of them the best assignment satisfies. We represent each variable by a vertex, and its value by the side of the cut that the vertex is on. The next step would be to attach a small gadget to each equation so that more edges are cut when the equation is violated.

No gadget behaves quite that way, because an edge can ask for its ends to stay together and for nothing else. If we pin a vertex to each side, we can at least build a gadget that charges a flat penalty whenever the four variables are split between the sides. At first it is hard to see a use for this gadget. A 3–1 split, which violates the equation, costs the same as a 2–2 split, which satisfies it.

## A quota turns agreement into parity

The splits do differ in how many pairs of variables end up on opposite sides. A 3–1 split separates three pairs, compared with four for a 2–2 split.

![Three ways to place four variables on the two sides of a cut. All four together: equation satisfied, no penalty, no pairs separated. Three against one: violated, penalty, 3 pairs separated. Two against two: satisfied, the same penalty, 4 pairs separated.](figures/splits.svg)

Suppose there were a quota, a fixed total number of pairs to separate. This would favor the 2–2 split, which separates four pairs instead of three at no extra cost. We would meet the quota most cheaply with every equation either split 2–2 or left unsplit, that is, with all of them satisfied.

It is as if the gadget charged one unit for each separated pair and one more for a violation, for a total of four on either split. Every parity equation of even length has a gadget that charges in this way. The quota fixes the first part of the charge, so apart from a constant the cut counts violations.

We can enforce a quota through the rule that the halves be equal, because every bisection separates the same number of pairs of vertices, about half of them. The pairs in our equations need to be a fair sample, even if whoever chooses the bisection has seen the equations. In technical terms, these pairs have to form a very good *expander* graph. Random equations meet this condition, and Kothari, O'Donnell and Schramm applied such a four-variable gadget to them to show limits of sum-of-squares algorithms for bisection.

## Scattering the variables

The equations of a PCP are usually a long way from meeting this condition. Their variables belong to small blocks, and an equation often reads several from one block. A bisection can get around the quota by keeping each block on one side.

We derive better equations from [a PCP with more structure](../000184-pcp-by-determinants/README.md). It arranges the variables in a table, and along certain lines of the table the intended solution is a polynomial of constant degree. Any entry of that solution can therefore be recomputed from other entries on a line through it. For each bit, this comes down to taking the XOR of 255 others. Wherever a variable occurs in an equation, we replace it by such an XOR, on a new random line each time. (The reduction actually lists all the choices and so avoids randomness.)

The intended solution satisfies exactly the same fraction of the equations as before. A cheater is barely better off, because from any table we could pick one random XOR for each old variable and have an assignment that does about as well on the old equations. But the replacement has moved each variable a random step along the lines. These lines form an expander, so the pairs of the new equations also form one.

An expander enforces the quota only up to some error, and that error has to be smaller than the margin we are trying to detect. This PCP is special because we can make the error as small as we like without affecting the margin or the length of the equations. We could do the same with ordinary polynomials of constant degree, which Khot used, except that their tables are far too long for a polynomial-time reduction. Those long tables were the reason for the stronger assumption. Determinants and algebraic-geometry codes, which Songtao Mao also combines to build high-dimensional expanders, give us a table that is short enough. Along a line whose direction is a matrix of low rank, a determinant of any size has low degree. Algebraic-geometry codes supply a space of only polynomially many matrices in which such lines still form an expander.

Our equations also rule out an approximation scheme for uniform Sparsest Cut. In that problem the sides may be unequal, and the number of cut edges is divided by the product of their sizes. In [the paper](minimum-bisection-no-ptas.pdf) you will find seven pages on how both reductions work, and after them the complete proofs, which start from the PCP. Both results are also proved in [Lean](lean/README.md), running times included. No other theorem is taken on trust, since the PCP has a Lean proof too.
