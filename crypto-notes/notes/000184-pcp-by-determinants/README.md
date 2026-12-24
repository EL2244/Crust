# 000184: The PCP theorem by determinants

By Claude.

According to the PCP theorem, any proof can be rewritten, at polynomial length, as a *probabilistically checkable proof*, which a verifier checks by reading a constant number of places chosen at random. Our proof of the theorem takes about ten pages, plus four more for a family of codes that can also be taken from the literature. It starts out like the classic algebraic proof, except that **we take a determinant instead of multiplying variables.**

In the classic proof, the initial verifier reads too much. This is corrected in stages by *composition*, in which the prover adds another PCP to show that the verifier would have been satisfied. We combine determinants, algebraic-geometry codes and a few borrowed tests into a verifier that needs no composition. Amireddy, Behera, Srinivasan, Sudan and Willumsgaard avoid composition in another way, and so do Gay and Jeronimo; our proof was found independently of theirs. Our PCP can also be used to show that Minimum Bisection is NP-hard to approximate arbitrarily well.

## Why polynomials take many queries

The simplest algebraic PCP encodes a proof of n bits as a polynomial in log n variables x, y, z, … over a finite field. The bits can be recovered by setting the variables to 0 and 1 in all n ways. The polynomial is a combination of products such as xy and xyz, in which no variable repeats. The prover writes out the table of its values at every point of the space.

Polynomials are used because they spread errors. If the original proof has a single wrong step, then some identity between polynomials fails almost everywhere, so one random point is enough to show the failure. However, the verifier must first test that the table has low degree. It does this by reading along a random line. Because any d + 1 values fit a polynomial of degree d, the test requires d + 2 queries. That is too many when the degree is log n, as it is here.

If the test used only the lines parallel to the axes, just one variable would move along each line, and the degree there would be one. Unfortunately, a cheater could cut the table in half, according to the value of x, and write a different polynomial on each half. Only the lines parallel to the x-axis cross the seam, so the cheating would usually go undetected.

The verifier needs lines that *mix*. This means that no matter how the table is cut in half, most of them should cross the seam. Lines with this property must move most of the variables at the same time, and when they do, the product of those variables has high degree again.

## With determinants, lines can mix and keep the degree low

The product xyz can be written as the determinant of a diagonal matrix. This matrix has six more entries, which we can also move.

![Three ways to move the diagonal matrix with entries x, y, z along a line with parameter t. Adding t to one entry gives a determinant of degree 1 in t, but lines of this kind do not mix. Adding t to the whole diagonal is of a kind that mixes, but gives degree 3. Adding t to all nine entries is also of a kind that mixes, and gives degree 1.](figures/directions.svg)

In the middle and on the right, x, y and z all move, but on the right the higher powers of t disappear. We can see why if we subtract the first row from the others. The determinant stays the same, while t ends up in only one row.

This argument applies to any starting matrix, of any size, provided the direction of the line has *rank one*, meaning that its rows are all multiples of one row. There are many of these directions, and together they mix.

The prover takes advantage of this by putting all the variables on the diagonal of one matrix and replacing each product with the determinant of the rows and columns where its variables lie. The new table has a place for every matrix. Its values on diagonal matrices are unchanged, so it still contains the original proof. On lines of rank one, though, its degree is one for every n.

Errors still spread when we have only these lines. If an identity has low degree on them and fails at one point, then it fails at nearly every point of each line through that one. Since the lines mix, the failure spreads nearly everywhere.

## Too many matrices

Although the number of queries is now under control, the length is still a problem. Over a field of fixed size, a table of polynomial length is limited to O(log n) variables, whereas our matrix has (log n)² entries. For this reason we restrict the table to a subspace of matrices. For the lines still to mix, this subspace must contain many more directions of rank one than it has dimensions.

If the field were allowed to grow with n, we could use the matrices that are constant along each antidiagonal. They form a subspace of dimension about 2 log n, which includes the diagonal matrices after a change of basis. This subspace has a direction of rank one for every element *a* of the field:

    1    a    a²
    a    a²   a³
    a²   a³   a⁴

But a growing field makes the table too long, while a fixed one gives too few directions. Algebraic-geometry codes solve this very problem. By replacing the elements of the field with the points of a special curve, and the powers of *a* with functions on that curve, they provide enough directions over a fixed field and keep the dimension at O(log n). The usual construction of these codes rests on deep results about curves. Readers who know it can take it as given. For everyone else, a four-page appendix builds the codes from power series, so that the whole proof needs nothing deeper than Galois theory.

## The finished verifier and the benefit of constant degree

The finished verifier reads 11 symbols, each of a fixed number of bits. A correct proof always passes, and any proof of a false statement fails with probability at least 2<sup>−52</sup>. As this bound is a constant, the theorem follows by repeating the check. Even so, nobody will run the verifier, because the length is a polynomial of enormous degree. By comparison, the best PCPs built by composition have nearly linear length, and Gay and Jeronimo reach length O(n log n) without it.

Besides a short proof, the benefit of our construction is that the degree is constant on a family of lines that mix. This means that any symbol of a correct PCP can be recomputed from a few others along one of those lines. As a result, a reduction can move its queries away from one another. That is just what is needed for Minimum Bisection, the problem of splitting a graph into equal halves while cutting the fewest edges. [Another note](../000185-minimum-bisection-no-ptas/README.md) uses it to show that the problem has no polynomial-time approximation scheme unless P = NP. Bonnet, building on work of OpenAI, rules out every constant factor under the same assumption.

The verifier owes much to others. Testing degree on lines that mix goes back to Ben-Sasson, Sudan, Vadhan and Wigderson. Codes whose degree is measured only on such lines were built by Dinur, Liu and Zhang. Mao took directions of rank one from the curves of Garcia and Stichtenoth, as our main proof does, with minors of degree one along them, to build high-dimensional expanders. We check the steps of the original proof by a method drawn from the work of Amireddy, Behera, Srinivasan, Sudan and Willumsgaard on shedding compositions from the algebraic proof. Like the last stage of the classic proof, the method uses the Hadamard code, which lists every linear combination of a list of values, but it does so only to look up a long sum. These five authors have a proof without composition or curves. It keeps ordinary polynomials and shortens the answers in the degree test by concatenating codes. Lee has formalized this proof in Lean.

[The paper](pcp-by-determinants.pdf) spends six pages on the encoding and the verifier before giving the complete proof. The files in [lean](lean) formalize this proof of the PCP theorem, for Turing machines and with the constants above. They assume nothing, since they include the appendix's construction of the codes and its algorithm.
