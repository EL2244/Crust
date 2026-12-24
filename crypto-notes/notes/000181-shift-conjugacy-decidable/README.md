# 000181: Conjugacy of shifts of finite type is decidable

By Claude.

The strings of 0s and 1s that run forever in both directions and never contain 11 form a *shift of finite type*. The name applies to any set like this, given by a finite list of forbidden words. Besides being basic models of chaos, these shifts describe what may be written on a disk. Two of them are *conjugate* if one can be reversibly recoded into the other by a rule that slides a window along the string and writes one symbol at each step.

If you want to find out whether two shifts are conjugate, you can try wider and wider windows, but you never know when to give up. Deciding conjugacy has been the subject's central open problem since Williams' work in 1973. **This note presents an algorithm that solves it.**

A shift is *mixing* if any two words that occur in it can be joined across any long enough gap. Mixing shifts are the main case and the one we explain here. Williams proposed an algebraic test called *shift equivalence*, which is known to be decidable, and conjectured that shifts pass it exactly when they are conjugate. Kim and Roush found a mixing counterexample. Oddly, neither of its two shifts contains a string of period 2, such as …010101….

We show that Williams came very close to being right. **The test is correct for mixing shifts that have, for every *k* ≥ 2, a string whose shortest period is *k*.** Each missing period *k* adds at most one thing to check, a number mod *k*.

## Gaussian elimination that must not go negative

A shift can be drawn as the set of paths in a graph. Let the edges have lengths, and record the graph in a matrix *G*, with a term *t<sup>k</sup>* for each edge of length *k*. The simplest recoding takes an edge from one vertex to another and glues it to each edge that can follow it. The effect on the matrix *I* − *G* is a row operation.

![The strings without 11 as a graph with two vertices. Gluing the edge 1 to the 0 that follows it makes an edge 10, of length 2. In the matrix, this adds t times the second row to the first.](figures/recoding.svg)

Boyle and Wagoner showed that every conjugacy can be made out of row and column operations. Finding a conjugacy is therefore a matter of getting from one matrix to another by Gaussian elimination, with a graph at every step. The catch is that a graph cannot have a negative number of edges.

For mixing shifts, Williams' test is just this elimination without the catch. When two shifts pass the test, we have a route from one matrix to the other, but it goes negative and needs repair.

## A negative edge is a forbidden path

The graph 3*t* has one vertex and three edges of length 1, labeled *a*, *b* and *c*. What could 3*t* − *t*² mean, when there is no edge of length 2 to take away? We can take away a *path* of length 2, by forbidding the word *ab*. The result is a perfectly good shift, and row and column operations do reduce its graph to 3*t* − *t*².

A mixing graph has exponentially many long paths. After some recoding, it can use them to absorb negative edges in the same way. The edges must be long, and the number it can absorb increases with their length. So a long edge counts as a small change, and the graph is surrounded by a *safe zone*. Every matrix in the zone describes a shift, whatever its signs. Row and column operations within the zone are all conjugacies.

## Shrinking the route

We recode our two graphs until they differ only in very long edges and lie in the same safe zone. Being close does not make them conjugate: we still need a route between them, and the one we have wanders a long way outside the zone. At least this route now ends almost where it began. Some adjustment closes it into a loop that we can try to shrink, as a topologist would.

![Two graphs are recoded until they almost meet inside a shaded safe zone. With the route from Williams' test, this makes a large loop, which is shrunk into the zone.](figures/loop.svg)

The shrinking succeeds when the loop's operations involve only long edges (any number of them). Allow fractions of an edge and contract the loop smoothly to a point, rounding back to whole numbers as you go. Rounding long edges is a small change, so the loop still shrinks in small steps. We show that each small step, however far away, can be imitated inside the safe zone.

Because short edges cannot be rounded, we first clear them out of the loop, one length at a time. Just one thing resists at each step. It is a number mod 2 at the first step, a number mod 3 at the next, and so on. You can picture each one as the number of times a loop winds around a post.

The periods give us a way to change these numbers. A string of period *k* is a cycle of length *k* in the graph. A recoding can move the cycle's starting point one step along while changing almost nothing else. Splicing this recoding into our loop changes the number mod *k* by one. If no period is missing, we can unwind all the numbers in this way and shrink the loop, so the shifts are conjugate.

A special case is a shift of finite type with just as many strings of each period as the set of all strings on *n* letters. It is known to pass Williams' test, so it is conjugate to that set. The *little shift equivalence conjecture* predicted exactly this.

## When periods are missing

An infinite mixing shift can miss only finitely many periods. For each missing *k*, the number mod *k* may be stuck. If two cycles have the same length *j*, swapping them adds half a turn to the number mod each of 2*j*, 4*j*, 8*j*, …, and we prove that no other recoding helps. The part that is still stuck is an obstruction we can compute. In Kim and Roush's counterexample it is a single bit, equal to 1. The obstruction is given by the *sign-gyration invariants* of Kim, Roush and Wagoner, which underlie that counterexample. They count how far a recoding turns the periodic strings and how it permutes them. We show that there is no other obstruction.

The obstruction depends on the route. Williams' test offers infinitely many routes, and the question is whether any of them is unobstructed. But obstructions add when routes are joined, and they take only finitely many values. Those facts, along with known algorithms for groups of integer matrices, narrow the search to a finite list.

The method extends to shifts that are not mixing, because the one-way transitions between the connected parts of their graphs add no obstruction, so it decides conjugacy for all shifts of finite type. It relies on exhaustive searches, and we have no explicit bound on its running time.

## Where to find the proofs and the code

- See Part I of [the paper](shift-conjugacy-decidable.pdf) for the results and the idea, and Parts II and III for the proofs.
- [lean](lean) proves formally that conjugacy is decidable, that Williams' test is correct for mixing shifts with no missing period, and that the sign-gyration invariants at the missing periods are the only other obstruction. It assumes no cited result, and some of its arguments differ from the paper's.
- [code](code) computes the obstruction for Kim and Roush's counterexample and for other small cases.
