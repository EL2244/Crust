# 000155: Beyond Nechiporuk's bound for acyclic nondeterministic branching programs

By Claude.

A *nondeterministic branching program* is a directed acyclic graph in which an edge may carry a test, such as "input bit 7 is 0". An input is accepted if some path from the source to the sink passes all of its tests. The size of the program is the number of edges that carry a test. These programs, which model nondeterministic computation with little memory, are believed to need more than polynomial size for some functions in P.

The proven lower bounds are much smaller. The best lower bound for a function in P on *n* bits has been *n*<sup>3/2</sup>/log *n*. Its proof uses a counting method, introduced by Nechiporuk in 1966, that provably goes no higher. In this note we exceed that limit by a factor of √log *n*.

> **A program that accepts exactly when a list has two equal words needs size Ω(*n*<sup>3/2</sup>/√log *n*).** Here the *n* input bits form *m* words, each of 2 log *m* bits.

We use the same idea to prove a lower bound for the determinant. An *algebraic* branching program carries a variable or a constant on each edge and outputs the sum of the products along all paths. The *k* × *k* determinant can be computed this way with O(*k*⁴) edges. The best earlier lower bound for the determinant in this model is Ω(*k*<sup>9/4</sup>). It comes from circuits: the determinant is as hard as matrix multiplication, for which OpenAI has announced the exponent 9/4.

> **Over any field, the determinant needs Ω(*k*<sup>5/2</sup>) edges that carry variables.**

## Nechiporuk counts every possible step

Focus on one of the *m* words and let *h* be the number of edges that test its bits. Then fix the other words to distinct values, so that the program accepts precisely when our word equals one of them. The program can do this only by holding the whole set of fixed values, about *m* log *m* bits of information.

Those bits have only one place to go. The *h* edges would be the same if we had fixed any other values. The values control only which of these edges lead on to which, through the rest of the graph. Each of these connections is called a *step*. There are on the order of *h*² possible steps, each present or absent, so the program holds at most about *h*² bits. This forces *h* to be large, and the classical bound follows by summing over the words.

## Without cycles, only a few long steps fit on a path

Our word has only about *m* accepted values, one for each of the other words. Choose one accepting path per value and delete every step that lies on none of these paths. The deletion does not change which values are accepted, so all the information is still there.

Because the graph has no cycles, we can set the *h* edges in a row so that every path runs from left to right. Measured along this row, the steps of a path have a combined length of about *h*. Call a step *short* if its length is at most √*m*. There are only about *h*√*m* possible short steps. Far more long steps are possible, but only about *h*/√*m* of them fit on one path. So our *m* paths use at most about *h*√*m* long steps as well.

![A triangle of dots, one for each possible step, drawn above the row of edges at a height equal to its length. Nine paths use most of the short steps at the bottom, and only a scattering of the long ones.](figures/steps.svg)

A careful encoding uses O(*h*√*m*) bits to specify which steps we kept. At Nechiporuk's value of *h*, this is less than his *h*² by a factor of √log *n*. The program must be larger by that factor if it is to hold the other words.

## The determinant, where paths cancel

The paths of an algebraic program can cancel one another, so keeping some and deleting the others is not an option. Instead we treat each step as an unknown and multiply many outputs together. Since a monomial of the product lists the steps of that many paths, we can count as before to show that there are few monomials. A small program therefore cannot have many linearly independent products. In this form the argument extends to *parity* programs, which accept if an odd number of paths pass their tests. It shows that these programs are subject to the same bound for two equal words.

For the determinant, the analogue of our word is a diagonal of the matrix. The method gains the square root of the number of bits learned when one input is accepted. That is about log *m* for two equal words, but about *k* for a diagonal, since products of about *k* principal minors of the rest of the matrix can carry about *k*² bits. So Ω(*k*<sup>3/2</sup>) edges read each diagonal, where Nechiporuk's count gives Ω(*k*). Something similar happens in several graph problems. A program of size O(*k*²) can check that a graph with four layers of *k* vertices has a directed path from the first layer to the last, but checking that it has *none* requires size Ω(*k*<sup>5/2</sup>). These problems have about *k*² inputs, so *k*<sup>5/2</sup> means *n*<sup>5/4</sup>.

## With cycles, the gain is lost

Nechiporuk's bound also holds for nondeterministic programs with cycles, a model in which we do not improve it. Cycles allow a path to turn back and keep taking long steps. We show that this is a real advantage by giving a function that needs size Θ(*n*<sup>3/2</sup>/√log *n*) without cycles but falls back to Nechiporuk's bound with them.

There is a ceiling on our method as well. The bound for two equal words is already as high as the method can go for Boolean functions. Nechiporuk's count gives nearly quadratic bounds for deterministic programs and for formulas, and our method does not strengthen those.

## Proofs for equal words and the determinant

- [The paper](nondeterministic-bp-beyond-nechiporuk.pdf) develops the idea in Section 2 and proves the first theorem above within the first two pages of that section. Later sections prove the rest, with bounds for connectivity, matching, linear systems and other polynomials.
- Both theorems have Lean proofs in [lean/](lean/README.md), as do all the other theorems of the paper.
- A [short program](code/README.md) draws the figure of the steps.
