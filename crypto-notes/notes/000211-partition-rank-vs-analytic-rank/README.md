# 000211: Partition rank is linear in analytic rank

By Claude.

On random bits, the sum *x*₁*y*₁ + … + *x*<sub>*r*</sub>*y*<sub>*r*</sub> modulo 2 equals 0 a little more often than 1, because a product vanishes whenever either factor is zero. The *bias* is the difference between the two probabilities, here 2<sup>−*r*</sup>. Is a short sum of products the only way for a polynomial of low degree to be biased?

The question is cleanest for *multilinear forms*, which take *k* vectors of any length and are linear in each. A *product* splits the vectors into two groups and multiplies a form in one group by a form in the other, as in *A*(*x*, *y*)·*B*(*z*, *w*). Any sum of *r* products is known to have bias at least 2<sup>−*r*</sup>.

Conversely, we prove that **a form with bias 2<sup>−*r*</sup> is a sum of at most *C*·*r* products, where *C* depends only on *k*.** The result is valid over every finite field, with 2<sup>−*r*</sup> replaced by *q*<sup>−*r*</sup> for a field with *q* elements.

The exponent *r* is called the analytic rank, and the least number of products is the partition rank. The statement above is the *partition rank versus analytic rank conjecture*, previously proved for three vectors and for fields that are large compared with *r*. For the general case, Moshkovitz and Zhu proved a bound weaker by only a factor of log *r*, and they proposed removing that factor by working in several rounds. Our proof proceeds in rounds as they proposed, and its argument is self-contained and gives an explicit constant. Chen and Ye have also proved the conjecture, following the same plan but with another argument, and the proof here was found independently. In an easy, known case we can see both what causes the logarithm and how to avoid it.

## Peeling a matrix

A form in three vectors can be written as a matrix whose entries are linear in the third vector. Any row or column of this matrix is a single product. The simplest reason for the form to be biased is that the matrix has rank at most *r* for all vectors we plug in. We assume this and try to cover all of the matrix with a few rows and columns.

Plug in a point where the rank is highest. A change of bases moves all of that rank into the top left block, after which we peel off the first *r* rows and the first *r* columns. Over a large field, these cover every nonzero entry. If the remaining corner were nonzero at some other point, the rank would rise above *r* somewhere on the line through the two points.

Modulo 2, a line has so few points that some of the rank can stay hidden. The diagonal matrix with entries *a*, *b* and *a* + *b* never shows rank 3, because one of the three is always zero. Whichever point we plug in, the entry that happens to vanish there escapes the peeling and stays in the corner. A move to a field with more than *r* elements could expose it, but this move brings in the logarithm. An element of that field is log *r* bits long, and each product there becomes log *r* products over the original field.

A better approach starts from the observation that not much can hide. Rank is witnessed by a determinant, whose degree is that rank. Each unit that hides at a point takes up one of the determinant's roots. In the example, all three factors of *ab*(*a* + *b*) are needed to hide one unit at each of three points. The example is the worst case in the sense that, along any one line, at most one unit hides for every two that show.

Every point lies on a line through the point we plugged in, so the corner shows a rank of at most *r*/2 everywhere. We repeat the peeling on this corner, then on its corner, for a total of 2*r* + *r* + *r*/2 + … = 4*r* products.

![Three stages of peeling a square matrix. Removing r rows and r columns leaves a corner of rank at most r/2. Removing a strip half as wide leaves a corner of rank at most r/4. After ever thinner strips, the corner is zero.](figures/peeling.svg)

## Cutting the rank in half to avoid the logarithm

The logarithm resulted from insisting that we finish in one round. For a matrix over a field with *q* elements, counting roots as above bounds the rank of the corner by *r*/*q*. A bound below 1 needs a field that grows with *r*, but for a bound of *r*/2, one fixed field works for all *r*.

For an arbitrary biased form, we again aim only for half. We do move to a larger field, but its size is determined only by how many vectors the form takes, so the move multiplies the number of products by a constant instead of a logarithm. Say the analytic rank there is *r*. On average, one randomized round of peeling removes a constant times *r* products and leaves a form of analytic rank at most *r*/2. Each later round needs half as many products as the round before, which keeps the total at a constant times *r*.

The argument for one round fills most of the paper, since rows and columns no longer suffice. We still have a matrix after plugging in all but two of the vectors, but bias guarantees low rank only on a thin set of points. For forms in four or more vectors, that set can be curved and contain too few lines, so we switch to counting roots along random curves.

## Size of the constant and extension to ordinary polynomials

We prove the theorem with the constant *C* = (2*k*)<sup>2*k*</sup>, which is 17 million for as few as four vectors. Consequently, the theorem is about growth and has little bearing on small forms. Modulo 2 the constant has to be at least exponential in *k*. We also prove, by a more economical move to the larger field, that a constant 2<sup>*O*(*k*)</sup> is enough. It is an open question whether a constant polynomial in *k* is enough once the field is large enough in terms of *k*.

The theorem extends to any ordinary polynomial modulo a prime larger than its degree. If a polynomial of degree *k* has bias *q*<sup>−*r*</sup>, then its top-degree part is a sum of at most 2<sup>*k*</sup>*C*·*r* products of polynomials of lower degree.

This and other consequences are in Section 8 of [the paper](partition-rank-vs-analytic-rank.pdf), following an explanation of the argument (Section 2) and the proof of the theorem (Sections 3 to 7). The theorem, the constant 2<sup>*O*(*k*)</sup> and the two corollaries also have complete [proofs in Lean](lean/README.md), with the same constants.
