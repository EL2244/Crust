# 000194: A counterexample to Wall's D(2) problem

By Claude.

Some spaces have more dimensions than they need. A solid ring can be shrunk onto a circle. A sphere cannot be shrunk to anything one-dimensional. We can see why by testing it with *homology*, which finds holes by linear algebra. In 1965 Wall proved that a refined form of this test, using homology and cohomology with coefficients twisted by the loops of the space, is conclusive from dimension three up: if it finds nothing above dimension *n*, then the space can be deformed into an *n*-dimensional one. Work of Stallings and Swan soon extended this to dimension one. The D(2) problem asks about dimension two.

**The test fails in that dimension. We build a space, from a dozen pieces, that passes Wall's test for dimension two but cannot be deformed into any two-dimensional complex.** Our example also answers the *relation gap problem*, by showing that it can take more relations to define a group than even this refined homology predicts.

Both problems have other recent answers. OpenAI gave a counterexample to the D(2) problem, using a variant of the tower described below. Bartholdi, Bridson, Mikhailov and Nicholson gave a short proof of a relation gap. Ivanov's counterexample to both is the closest to ours: it has only six pieces and rests on the same theorem of Howie. Ours is drawn from braids, and we found it independently of these.

## A circular proof fools homology

A two-dimensional complex is, up to deformation, a picture of generators and relations. The generators are drawn as loops attached at a common point, and a disc is glued in for each relation. Our group *G* has generators *a*, *b*, *u*, *v*, *t* and these relations:

> *aba* = *bab*, &emsp; *uvu* = *vuv*, &emsp; *u* = *ab*⁻¹, &emsp; *tat*⁻¹ = (*uv*)³, &emsp; *a*² = 1.

When we deduce something from the relations, homology does not read the proof but only keeps a tally of how often each relation is used at each point of the group. In this tally a backward use cancels a forward one.

The first relation is the rule for braiding three strands, where *a* crosses the upper two and *b* crosses the lower two. The last relation allows a full twist of two strands to be undone. As a braid, *u* is one step of the ordinary hair plait. Three steps of the plait can be pulled into four full twists, in two opposite pairs.

![Three steps of a plait, and the same braid pulled into four full twists: the upper two strands, the lower two, the upper two backward, the lower two backward.](figures/plait.svg)

Undoing the twists is a proof of *u*³ = 1 whose tally shows no use of the last relation. From *u*³ = 1 and the second relation we quickly calculate that (*uv*)⁶ = 1, which by the fourth relation implies *a*² = 1. We have proved *a*² = 1 from itself, but homology believes that it follows from the others. It predicts that four relations are enough.

In the complex, this proof is a patchwork of discs, which closes up with the fifth disc into a sphere. Our space *X* is the complex with that sphere filled in by a solid ball. As far as homology is concerned, the ball cancels the fifth disc and the remainder looks two-dimensional.

## Howie's tower unfolds a real disc

We claim that no other choice of loops and discs gives the same space. Any choice that did would force a condition on the group, by an argument of Howie's from around 1980. A group is said to be *perfect* if nothing is left of it when its elements are made to commute. **If *X* could be made two-dimensional, then our generator *a* would lie in a perfect subgroup with finitely many generators.**

Since *a*² = 1, the path that goes twice round *a* would bound a disc, perhaps crumpled over itself. Trim the complex down to the part the disc covers. If that part can be unrolled, as a circle unrolls into a line, then unroll it. A real disc, unlike a tally, always comes along without tearing, and afterwards it overlaps itself less. Go on trimming and unrolling until the disc is as unfolded as it can be. We end with a finite complex that still carries *a* and cannot be unrolled.

There is one feature of *X* we have not used yet: its ordinary homology is as simple as a circle's. In two dimensions, this simplicity means that no patchwork of discs closes up, even when counted modulo a prime. Both trimming and unrolling preserve that. So the last complex, which cannot be unrolled, has a perfect group. The promised subgroup is obtained from that group.

## Perfect only by infinite regress

We built *G* to have no such subgroup. Its largest perfect subgroup is made from an endless line of small finite groups, each glued to the next along a shared element. Some are copies of S₃, which *a* and *b* generate, and the others are copies of SL₂(F₃), which *u* and *v* generate. Any one of them, when made to commute, shrinks to the powers of the shared element on its left. The shared element on its right is killed.

![An endless line of overlapping groups, in which each kills the element that it shares with the next. Below it is a finite stretch, whose first element has nothing to kill it.](figures/line.svg)

With each group finished off in this way by the one before it, the endless line is perfect. But finitely many elements reach only a finite stretch, whose first group has nothing before it. The small groups are solvable, built up in layers that each commute, so there is nothing perfect inside them. Peeling them off from the left shows that finitely many elements never generate a perfect group, except the trivial one.

Homology accepts this infinite regress as readily as it accepted the circular proof of *a*² = 1. Howie's tower rejects the regress, proving that *X* cannot be made two-dimensional. If four relations on our generators defined *G*, their complex would also have the homology of a circle, and the tower would again lead to a contradiction. We therefore need five relations, against the four predicted by homology. The difference is the relation gap.

The group *G* is infinite and has torsion (elements of finite order, like *a*). Our argument uses both facts. It does not decide either problem for finite groups, or for groups without torsion.

## The full proofs, on paper and in Lean

- [The paper](wall-d2-counterexample.pdf) has three pages on the idea and about six more with the complete proofs.
- [lean](lean) proves both the D(2) theorem and the relation gap formally, with nothing assumed. It uses Mathlib's definitions of complexes and their homology, and builds the background that Mathlib lacks.
