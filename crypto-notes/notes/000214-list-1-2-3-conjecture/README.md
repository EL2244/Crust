# 000214: Nonzero permanents and the List 1-2-3 Conjecture

By Claude.

Weights on the edges of a simple graph give each vertex a sum, the total weight of the edges that meet there. The weights are to be chosen so that adjacent vertices always have different sums. This is impossible for an isolated edge, but in every graph without one it can be done with the weights 1, 2 and 3. That statement, the 1-2-3 Conjecture, is now a theorem of Keusch. The *List* 1-2-3 Conjecture of Bartnicki, Grytczuk and Niwczyk predicts that the particular numbers are unimportant: a good choice still exists when every edge has its own list of three real numbers. Zhu showed that this is true for lists of five.

We prove the list conjecture as stated, for lists of three. Graph theory takes up only a few lines of the proof. The remainder consists of a theorem about matrices, which we apply by the trick of writing every row twice. The theorem and the trick reduce this problem, and many like it, to counting.

## Cancellation and nonzero permanents

A triangle with edge weights *x*, *y* and *z* has vertex sums *x* + *y*, *y* + *z* and *z* + *x*. The requirement that they all be different can be written as

> (*x* − *y*)(*y* − *z*)(*z* − *x*) ≠ 0.

We can write such a product for any graph, with one linear factor for each edge, and multiply it out. If a term with no exponent above 2 survives, then any lists of three contain values at which the product is nonzero. This follows from Alon's Combinatorial Nullstellensatz.

We can easily pick a variable from each factor and get a term with exponents this low. But the same term also results from other picks, which may cancel it. This happens to *xyz* in the triangle, where it appears once with each sign. In a large graph, how do we know that any suitable term survives?

The picks are easier to follow in a matrix that has the factors as its rows and a column for each variable. The coefficient of *xyz* is the *permanent* of this matrix, computed by the determinant's formula without the signs. A squared variable corresponds to a column taken twice. The search for a term has become a search for a nonzero permanent that uses every row and takes each column at most twice. Linear algebra has tests for whether a determinant is nonzero, but it offers little for permanents.

## Split the matrix, and write every row twice

We prove as our main theorem that the cancellation can always be removed.

> **Splitting theorem.** Take a real or complex square matrix with no zero on its diagonal. We can cross out the rows and columns of some submatrix with nonzero determinant, so that what remains has nonzero permanent. (Either part may be empty.)

The determinant may take any of the rows, all of which we need, so at first we seem no better off. The theorem becomes useful when we write every row twice and every column twice. A submatrix with nonzero determinant cannot contain two equal rows. **The determinant takes at most one copy of each row, and the permanent keeps the other.** Surplus copies can be deleted afterwards: for any row we choose, a nonzero permanent always contains a smaller one without that row.

![The triangle's 3-by-3 matrix has permanent 0. With every row and column written twice, one way to split it is into a 2-by-2 block with determinant 1 and a 4-by-4 block with permanent −2, which still contains all three rows. Dropping the surplus row and one column leaves a 3-by-3 block with permanent 2, so the term yz² survives.](figures/twice.svg)

## With the rows doubled, we only have to count

We use the graph only to set up the diagonal. That means matching each row of the doubled matrix with a different column, in which the row's entry is not zero. This matching problem is free of cancellation, and by Hall's theorem it has a solution if every set of *k* factors involves at least *k* variables. We check this by a short count when every edge meets at least two others. In the remaining graphs, an edge that meets only one other edge has a condition in a single variable. That condition merely strikes one value from that variable's list, so it needs only one spare value, and with this saving the count goes through.

The trick generalizes to any conditions of the form "this linear combination must not equal that number". A condition is written as two rows, one that the determinant may take and one for the permanent to keep. A list of *s* numbers adds *s* − 1 columns to the matrix, so we say that it has *s* − 1 *spare values*. Two spare values for each condition are therefore enough, since the 2*k* rows of any *k* conditions then meet at least 2*k* columns, and Hall's theorem gives the diagonal. A slightly refined argument writes one condition's row only once and keeps it out of the determinant, so it works with a total that is one smaller.

> **Counting criterion.** Suppose that for every *k*, the variables in any *k* of the conditions have at least 2*k* − 1 spare values among them. Then some choice from the lists meets all the conditions.

Saxton and Yu conjectured the statement about permanents that underlies the criterion. Another proof of it has been announced, and the paper gives the reference. Anholcer and coauthors showed, following Grytczuk, that such a statement would imply the List 1-2-3 Conjecture. Deng and Zhu proved the splitting theorem for the matrices of graph coloring.

The criterion can be used, for example, to label the *vertices* of a planar graph so that adjacent vertices have different sums over their neighbors. The condition for an edge involves the labels at both its ends. Every part of a planar graph has fewer than three edges per vertex, so the criterion is met with six spare values at each vertex. The labels 1 to 7 suffice, an improvement on the earlier bound of 468.

## The method shows only existence and fails modulo a prime

We prove that a split exists but do not locate it, and the Nullstellensatz likewise shows only that the weights exist. The argument does not tell us how to find them efficiently. The splitting theorem and the criterion hold in every field of characteristic zero, but both are false modulo a prime. Modulo 2, for instance, a sum cannot avoid both 0 and 1, and giving it more variables does not change that.

[The paper](list-1-2-3-conjecture.pdf) takes the triangle as its running example for both halves of the argument. It explains why writing every row twice reduces the problem to counting, and how an identity among derivatives of rational functions implies that a matrix splits. The permanents in question are residues of certain fractions. The identity expresses derivatives of 1/(*y*₁⋯*y*ₙ), whose residue is nonzero, through those fractions, so one of their residues must be nonzero. The later pages complete the proofs and present more applications. One further application, to covering a cube by hyperplanes, is written up in [another note](../000218-cube-essential-cover-size/README.md).

All the paper's theorems and corollaries have [proofs in Lean](lean), as do the earlier results that they use.
