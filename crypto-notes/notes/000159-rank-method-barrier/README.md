# 000159: A barrier for rank methods against arithmetic circuits

By Claude.

In proofs that a polynomial requires many additions and multiplications to compute, the standard tool is a *rank method*. You spread the polynomial's coefficients over a large matrix, for instance by listing its partial derivatives as rows. After showing that this matrix has low rank for every easy polynomial, you find a target polynomial for which the rank is much higher.

The approach has been very successful against restricted types of circuit. Against general circuits, one matrix after another has failed because some easy polynomial was found to have high rank as well. We give an unconditional proof that this happens to every matrix whose entries have low degree in the coefficients.

**Over an infinite field, consider any matrix whose entries are linear in the coefficients. For every target, some polynomial with a small circuit reaches 99% of the target's rank.**

By *small* we mean polynomial in the degree and in the number *n* of variables, regardless of the size of the matrix. It follows that if a method relies on a gap in rank of more than 1%, it cannot prove a superpolynomial lower bound for circuits. Since our easy polynomial is also a small determinant, the method cannot separate the permanent from the determinant either. The recent proofs of that separation use other tools.

We can shrink the 1% to any fraction δ and allow entries of any degree *a* in the coefficients, but the circuit then grows polynomially with *a*/δ. For this reason our result does not exclude proofs with a tiny gap, such as a very large matrix whose rank drops by just one on easy polynomials. Over small fields the result is weaker. If we work modulo 2, the 99% falls to about a half.

## The two factors of a product can change places

First consider a case where a rank method succeeds, namely Nisan's lower bound for formulas whose variables do not commute. In that setting monomials are words. The matrix has a row for each first half of a word and a column for each second half, with the word's coefficient in the entry where they meet. For a product *gh* of two polynomials of half the degree, the matrix is a column (the coefficients of *g*) times a row (the coefficients of *h*). Because a column times a row has rank one, a target of exponentially large rank requires exponentially many of these products.

The analogue for ordinary variables would be a matrix that represents *gh* as column(*g*) × row(*h*), for some way of forming a column from *g* and a row from *h*. But this time *gh* = *hg*, which means that the same matrix is also column(*h*) × row(*g*). The two columns must be parallel. Since *g* and *h* were arbitrary, one column is shared by all products and by their sums. Every homogeneous polynomial of the same degree as *gh* ends up with rank at most one, making the method useless.

A more sophisticated method might allow products a rank above one, in the hope that the target's rank is exponentially higher still. Our proof centers on showing that this hope also fails, because of the freedom to reorder variables. That takes a longer argument, which builds on Efremenko, Garg, Oliveira and Wigderson's barrier for tensor rank. We prove that **for any linear matrix and any target in *n* variables, some single product *gh* comes within a factor of about 2*n* of the target's rank.**

## From one product to a small circuit

As *g* and *h* may be hard to compute, that product is not necessarily easy. However, they have only half the degree, so by induction we can replace them with easy polynomials while keeping a fixed fraction of the rank. We compensate for the factor of 2*n* by summing on the order of *n* such products. The sum achieves a third of the target's rank. Finally, a separate argument improves the third to 99%. It keeps adding easy forms, but it measures progress by how deeply each missing unit of rank is buried along a generic line (the exponents of a Smith normal form) rather than by the rank itself.

So that the circuit stays small, we make the products share intermediate results, something that formulas do not allow. For formulas in ordinary variables, we do not know whether a rank method can prove superpolynomial bounds.

Section 2 of [the paper](rank-method-barrier.pdf) goes over the argument from start to finish, ahead of the proofs. The paper also extends the barrier to low-degree nonlinear matrices and to other types of circuit. For possible ways around the barrier, see Section 8. The theorems have [proofs in Lean](lean/README.md) as well.
