# 000218: The smallest essential cover of the cube

By Claude.

The *n*-dimensional cube has the strings of *n* bits as its vertices, and a hyperplane is a linear equation in those bits, with real coefficients. Just two hyperplanes are needed to pass through every vertex: the first bit is 0, or the first bit is 1.

That solution ignores all the other dimensions, which led Linial and Radhakrishnan to ask for an *essential* cover: every variable must appear in some equation, and no hyperplane may be redundant. In 2005 they built one with about *n*/2 hyperplanes and proved that at least √*n* are necessary. Twenty years and several papers later, Sauermann and Xu had raised the lower bound to nearly *n*<sup>2/3</sup>.

We show that the original construction is optimal. **For every *n* ≥ 1, the smallest essential cover has exactly ⌈*n*/2⌉ + 1 hyperplanes.** Saxton showed that this would follow from a conjecture about the permanents of matrices, and an accompanying note proves that conjecture. An automated public project has announced a proof of the same conjecture, and hence of this bound, and the paper cites the announcement; the proof here was found independently.

## One hyperplane for each pair of bits

Their construction groups the bits into pairs. Either the two bits of some pair are equal, or every pair contains exactly one 1, making the sum of the bits equal to the number of pairs. Each of these possibilities is a linear equation, so the cube is covered by one hyperplane for each pair and a final one for the sum. If a bit is left over, its partner is a constant 0.

![Three copies of the three-dimensional cube, showing the planes x = y, z = 0 and x + y + z = 2. Between them the planes pass through all eight vertices.](figures/three-planes.svg)

*The construction for three bits has no redundant plane, because the circled vertices of each plane lie on neither of the others.*

The problem is easier to think about in reverse, as the question of how many variables *m* hyperplanes can involve if they cover the cube with no redundancy. With no bit left over, the construction has 2*m* − 2 variables, two for each hyperplane but the last. We have to show that this is the maximum.

## Every cover is crowded somewhere

Say we want a vertex that lies on none of the hyperplanes. Each variable they involve adds to our freedom in choosing it. Call a set of *k* hyperplanes *crowded* if, between them, they involve at most 2*k* − 2 variables. Unless some set is crowded, the vertex we want is sure to exist.

> **Lemma.** Every cover of a cube contains a crowded set of hyperplanes.

This lemma, the hard part of the proof, follows from a theorem in [a companion note](../000214-list-1-2-3-conjecture/README.md). But the lemma promises only *some* crowded set, perhaps a mere two hyperplanes out of a million, and we need the whole cover to be crowded.

## A crowded set grows until it is the whole cover

The lemma provides a crowded set to start with, such as *x* + *y* = 0 and *x* + *y* = 1. If the set is not the whole cover, it must miss some vertex, or else the other hyperplanes would be redundant. Freeze its variables at their values in that vertex, which in the example are *x* = *y* = 1. The variables that are still free form a smaller cube, and no vertex of it is covered by our set.

So the other hyperplanes cover this smaller cube. The lemma applies again, and some *k* of them involve at most 2*k* − 2 of the free variables. These hyperplanes join our set, bringing so few new variables with them that it stays crowded.

![The coefficients of a cover, with a row for each hyperplane and a column for each variable, form a staircase with zeros above it. The steps have 3, 2 and 4 hyperplanes, and at most 4, 2 and 6 new variables.](figures/staircase.svg)

*The coefficients of the equations form a staircase that gets one step longer whenever the lemma is used.*

Repeat, each time with a vertex that the enlarged set misses, until the set has taken in every hyperplane. Now the whole cover is crowded: its *m* hyperplanes involve at most 2*m* − 2 variables. Since they involve all *n*, we have *m* ≥ *n*/2 + 1, and the theorem is proved.

## The algebra behind the lemma

The lemma has an algebraic proof, which puts each equation in the form "expression = 0" and multiplies the expressions together. The hyperplanes cover the cube exactly when this product is zero at every vertex. In the expanded product, the terms to look for are those that take a different variable from each equation. If even one of them survives, then some vertex is uncovered, by a standard tool called Alon's Combinatorial Nullstellensatz. Write the coefficients as a matrix, with a row for each equation and a column for each variable. The coefficient of such a term is then the permanent of the columns for its variables, which is defined like the determinant but without the signs.

Only one variable for each hyperplane is needed to form such a term, but terms can cancel. The two diagonals *x* = *y* and *x* + *y* = 1 cover the square, and sure enough, in (*x* − *y*)(*x* + *y* − 1) the term *xy* appears once with each sign. This cannot happen if no variable has a negative coefficient, and Saxton showed that an essential cover with that restriction needs *n* + 1 hyperplanes.

The pairing construction has about half as many, so it must owe the difference to cancellation. Saxton conjectured, and the [companion note](../000214-list-1-2-3-conjecture/README.md) shows, that this is the limit of what cancellation can do. When no set of hyperplanes is crowded, some term with a different variable from each equation always survives.

We can say this only because we work with real numbers rather than modulo a prime, where far more can cancel. Modulo 2, the two equations "the sum of the bits is even" and "the sum is odd" cover the cube for every *n* ≥ 1, with every variable involved and neither equation redundant.

The proof of the theorem from the lemma is written out in [the paper](cube-essential-cover-size.pdf), where we also explain the [companion note](../000214-list-1-2-3-conjecture/README.md)'s trick for keeping cancellation under control. The theorem has a complete [proof in Lean](lean), including the part that comes from the companion note.
