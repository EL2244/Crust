# 000189: Two relators are enough for undecidability

By Claude.

We can describe a group by listing its generators and declaring that certain words in them equal 1. These words are its *relators*. The *word problem* is to decide which other words equal 1 as a consequence. Magnus showed in 1932 that an algorithm solves it whenever there is just one relator. Novikov and Boone later found groups where no algorithm solves it, and by 1969 Borisov had one with only twelve relators. Kegel, Li and Ren lowered the number to nine, and Ren to three. This note determines how few relators such a group can have.

The minimum is two. Both of our results concern groups with two generators and two relators.

- **Some of them have an undecidable word problem.** In fact, every group with finitely many generators and relators is a subgroup of one of them.
- **No algorithm can tell which of them are trivial,** that is, have only one element. In the classical proofs that triviality is undecidable, the relators must outnumber the generators. Magnus asked what happens when the numbers are equal.

The second result has a consequence in topology. No algorithm can tell whether a shape glued from finitely many triangles can be shrunk, within itself, to a point.

MacManus and Vankov also prove these results, with groups of the same outline and a different way of packing many relations into one word; their paper also gives a semigroup with two relations. Our proofs were found independently.

Our proofs are all built on one trick. A short first relator causes a very long second one to fall apart into any desired number of relations.

## The short relator lays out a row

The generators will be *t* and *ℓ*. The short relator comes from Baumslag and Solitar. We show it here as an equation, with smaller exponents than in the actual construction:

> *ℓ*⁻¹ *t*² *ℓ* = *t*³.

Repeated conjugation of *t* by *ℓ* creates a row of elements …, *t*₁, *t*₂, *t*₃, …, and the equation says that the cube of each is the square of the next. Consequently, any stretch of the row has a *common power*, such as *t*₁⁹ = *t*₂⁶ = *t*₃⁴. Being a power of all three letters, this element commutes with every word in them.

## The long relator peels itself

The commutator [*x*, *y*] is the product *x*⁻¹*y*⁻¹*xy*. It equals 1 if and only if *x* and *y* commute. Let *M* be any word in *t*₂ and *t*₃. The second relator will be this word with a commutator attached at each end:

> [*t*₁, *t*₂] · *M* · [*t*₃, *t*₄] = 1.

Solve this equation for the commutator at the right end. The result is a word in *t*₁, *t*₂ and *t*₃, so the right end commutes with their common power *t*₃⁴. As a word in *t*₃ and *t*₄, it also commutes with their common power *t*₃³. Hence it commutes with the quotient of these two powers, which is *t*₃. Knowing this, we can move an exponent inside the commutator:

> [*t*₃, *t*₄]³ = [*t*₃³, *t*₄] = [*t*₄², *t*₄] = 1.

We have found that the *cube* of the right end is 1. Arguing from the left, where squares and cubes change places, shows that the *square* of the left end is 1. The two ends are the same commutator, shifted along the row by conjugation, so each of them satisfies both equations. **An element whose square and cube are both 1 is equal to 1.** Thus the ends vanish and the relator simplifies to *M* = 1. One relator has given us two relations.

Many other commutators, built from powers and conjugates of two neighbors, can be used in the same way. We can wrap them around the middle in arbitrarily many layers. The layers vanish from the outside in, each uncovering the next.

![The word Z Y X M X Y Z lies along the row. Its left end gives Z² = 1 and its right end gives Z³ = 1, so Z vanishes. Then Y and X vanish in the same way, leaving M.](figures/layers.svg)

## Building another group into the layers

The only information in a layer is that two things commute. Still, the paper shows that with these layers we can build in a copy of any group with finitely many generators and relators. The first result follows when that group is one with an undecidable word problem.

For triviality, we put an instance of that word problem in the middle. We write *ℓ* as *p*² and make the second relator the trefoil relation (*pW*)³ = *p*², where *W* is the layered word. Since *ℓ* is then a power of both *p* and *pW*, it commutes with *W*, so the layers still peel. If the middle also vanishes, the relation becomes *p*³ = *p*², forcing *p* = 1 and hence *ℓ* = 1. The short relator then becomes *t*² = *t*³, so *t* vanishes as well and the group is trivial. If the middle does not vanish, the group is infinite.

The cost of having so few relators is length, since the long one has hundreds of layers at the least. The construction also raises a question about the Andrews–Curtis conjecture. That conjecture predicts that whenever one of these groups is trivial, we can confirm this by a series of moves that rewrite each relator using the *other*. Our long relator rewrites *itself*, and we do not know whether the conjecture holds for these examples.

## Where to find the proofs

- [The paper](two-relators-undecidable.pdf) has two pages on the idea and five pages of complete proofs.
- The formal proofs in [lean](lean) cover both results and the consequence in topology. They build on Mathlib and include the theorems of Magnus and of Novikov and Boone, so nothing is assumed.

Many relations can also be derived from one by a different method, which a [companion note](../000142-four-sphere-recognition-undecidable/README.md) uses to show that no algorithm recognizes the 4-sphere.
