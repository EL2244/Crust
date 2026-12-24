# 000219: Polyhedra have diameter *n*<sup>O(√log *d*)</sup>

By Claude.

The edges of a polyhedron form routes along which we can walk from one vertex to another. If the polyhedron has *d* dimensions and *n* walls, or *facets*, how many edges can there be on the shortest route? The simplex method for linear programming walks along edges, so it can be fast only if short routes exist. The *polynomial Hirsch conjecture* claimed that the number of edges needed is always at most a polynomial in *n*. OpenAI disproved it in 2026, with examples in which the number grows faster than every power of *n*. How much faster can it grow? The classical upper bound, proved in 1992 by Kalai and Kleitman with a short and lovely argument, is *n*<sup>O(log *d*)</sup>.

**Our bound lowers the exponent to O(√log *d*).** With the constants we have, log *d* must be in the thousands for this asymptotic gain to show. We learn from the proof that short routes exist, though not how the simplex method could find one.

## The old argument: halving the facets costs a factor of *d*

We give their argument in a somewhat different form. Without loss of generality, one can assume that each vertex lies on exactly *d* facets. Distance from a starting vertex separates the vertices into *layers*. To show that there are few layers, we zoom in on shorter and shorter runs of them, which touch fewer and fewer facets. The *cost* of a zoom is the factor by which it shortens the run. A run with no facets left has only one layer, so the number of layers at the start is at most the product of the costs.

A zoom starts with a short *window* of layers at each end of the run. If no facet touches both, then one window has at most half of the facets and is the one we keep. In the other case, some facet touches both. That facet is a polyhedron one dimension lower, and a walk across it meets every layer in between. So we move into the facet and stop counting it. We drop the two windows and make another attempt on the shortened run, with windows of the same length at its ends.

![A run of layers, with a shaded window at each end and facets drawn as bars across the layers that they touch. A red bar reaches both windows. Below is the shorter run inside that facet, where no bar reaches both new windows.](figures/windows.svg)

The run must be long enough to lose two windows per move, and at the end we keep just one window. **Hence the cost is about the number of moves we might need.** In the old argument there can be one move for each of the *d* dimensions. The facets are all gone after log *n* halvings, for a total cost of *d*<sup>log *n*</sup>, which is *n*<sup>log *d*</sup>.

## Let the facets fade out gradually

A coin toss would be an equally good way to choose between the two windows. It has an even chance or better of removing a given facet, but a facet that survives is no closer to removal than before. Within a total cost of *d*<sup>5</sup> we can toss five times, and one facet in 32 may win all five tosses.

Our key change is to make each toss decide less. A facet goes down through *r* levels and becomes scarcer at each, until at the bottom we can consider it gone. When it loses a toss, it now falls by just one level. The benefit is a much cheaper toss. If for now we count only powers of *d*, its cost is *d*<sup>1/*r*</sup>.

On average a facet still takes just as many factors of *d* to remove, but over many tosses luck evens out. The same *d*<sup>5</sup> now allows 5*r* tosses, of which a facet must win more than four fifths to survive. Fewer than one in 2<sup>*r*</sup> are that lucky. **That amounts to *r* halvings, up from five.**

![Two plots against the same cost, from 1 to the fifth power of d. With one level, half of the remaining facets drop out at each of five tosses, and 1/32 survive. With ten levels, 32 sample paths descend in small random steps, and all reach the bottom well before the fiftieth toss.](figures/levels.svg)

## Fewer moves mean a cheaper toss

The old argument had to make a move if even one facet touched both windows. In the new argument we split the facets into groups and toss as soon as each group is scarce enough in one window or the other. **If a group is plentiful in both, we aim to enter many of its facets in the same move.**

For example, a group might have up to 1000 facets meeting at a vertex, with fewer than 100 allowed at the next level. If neither window is down to that, then each has a vertex where 100 meet. Pretend that these are the same 100. We can then move into their intersection and stop counting them, so that at most 900 remain at any vertex. The group needs at most ten moves of this size, since ten is the ratio from one level to the next. That ratio is *d*<sup>1/*r*</sup> when *r* levels span a factor of *d*.

In reality the two windows may have different sets of 100. The bulk of the proof is there to overcome this. It measures scarcity by counting the sets of facets that meet at vertices, rather than by the largest such set, and finds the groups as it goes. A container lemma, modeled on one of Campos and Samotij, shows that a window with many such sets has a large group of facets that barely constrain one another.

## The overhead behind the square root

The cost is higher when we stop pretending. For *r* halvings the proof uses, in effect, 2<sup>O(*r*)</sup> groups, each with its own moves. Every toss has its cost multiplied by the number of groups. Compounded over all the tosses, this is an overhead of 2<sup>O(*r*²)</sup>.

The overhead is our reason for stopping at *r* = √log *d* levels, where it is still polynomial in *d*. By letting the facets fade out through that many levels, we make √log *d* halvings for a fixed power of *d*, and the old exponent is divided by that number. The overhead cannot be lowered all the way to 2<sup>O(*r*)</sup>, since that would give the polynomial bound that is now known to fail. We do not know how far it can be lowered.

## An elementary proof, verified in Lean

- [The paper](polyhedron-diameter-bound.pdf) first explains the argument and then gives a proof of about seven elementary pages. The proof uses so little geometry that the bound also holds for a standard combinatorial model of polyhedra, the *connected layer families* of Eisenbrand, Hähnle, Razborov and Rothvoß.
- The whole proof is verified in [Lean](lean), starting from the definition of a polyhedron. So is the bound for connected layer families.
- A short [program](code) draws the figure of the coin tosses.
