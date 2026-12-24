# 000157: Rigid matrices with an NP oracle

By Claude.

*Rigid* matrices are those whose rank stays high when some of their entries are changed. In 1977 Leslie Valiant showed that multiplying a vector by a rigid matrix is hard, in the sense that no circuit of additions and scalings can do it in linear size and logarithmic depth. The argument applies to any *n* × *n* matrix that keeps rank ε*n* after *n*<sup>1+δ</sup> changes, for some constants ε, δ > 0. Almost every matrix qualifies, and Valiant asked for an explicit one. The classical explicit matrices over a finite field are proved to keep that rank only up to O(*n*) changes, which is little better than the identity matrix. OpenAI's work on Fourier transforms raises the number to *n*·2<sup>Ω(√log *n*)</sup>, which is superlinear but still short of *n*<sup>1+δ</sup>.

Given an NP oracle (a SAT solver that answers in one step), we construct matrices with the desired rigidity.

> **Theorem.** For every finite field there is an ε > 0 such that a deterministic polynomial-time algorithm with an NP oracle finds, for all large *n*, an *n* × *n* matrix whose rank stays above ε*n* after any *n*<sup>1.03</sup> changes.

The oracle can test whether a given matrix is rigid, but an algorithm without coins still faces the problem of finding a candidate that passes. Alman and Chen were the first to show that the oracle is useful for this search. Their result, at the other extreme from the theorem above, allows many more changes, but its rank is much too low for Valiant's purpose.

Cryptographers will recognize our method. Like a recursive SNARK, it builds a chain of proofs, each vouching for the one before. Our chain differs in that it is bound to break and can do so only at a rigid matrix.

## Compress it or output it

If a matrix is not rigid, it can be compressed. It splits into a *sparse part*, consisting of the changes, and a remainder whose low rank makes it a product of two *thin factors*.

![A square matrix that is not rigid equals a sparse square matrix plus the product of a tall thin matrix and a wide flat one.](figures/compress.svg)

The oracle finds this compressed form whenever it exists, allowing the algorithm to proceed on the assumption that every matrix can be compressed. The first time the assumption fails, the algorithm has found a rigid matrix and stops. We only need to set it an impossible task.

## A rigid matrix at the end of the chain

Consider all the matrices, listed in order as *M*₀, *M*₁, *M*₂, …. Not all of them can be compressed. A natural plan is to look for the first exception by binary search, which means asking, "Do all the matrices up to *M*<sub>*i*</sub> compress?" A statement must have a short proof for the oracle to confirm it, but the obvious proof of this one is exponentially long.

Compression provides a way to keep the proof short. A step of the chain starts with a proof for the matrices up to *M*<sub>*i*</sub>. It runs a computation that verifies the proof and then writes down *M*<sub>*i*+1</sub>. Afterwards it arranges the complete transcript of this computation in matrices and compresses them all. The result shows that the old proof was valid and that *M*<sub>*i*+1</sub> compresses as well, so it is the next proof in the chain. Compression takes away all the length that verification added.

![One step: a short proof is verified, which gives a long transcript made of matrices, and the transcript is compressed into the next short proof. Below, the chain of proofs runs from 0 to some i and stops. The step from i to i + 1 meets a rigid matrix.](figures/chain.svg)

Sooner or later it is false that all the matrices so far compress. In our proof system, unlike in a SNARK, only true statements have proofs, so the chain must end. The oracle can tell whether any given *i* has a proof, so binary search finds the last one without walking the chain. We request that proof from the oracle and attempt the impossible task of going one step further. Some matrix involved in building the next proof must fail to compress. That matrix might not be *M*<sub>*i*+1</sub>, but in any case it is rigid.

## Verifying without unpacking

Having each step verify the previous step creates a problem. The steps will keep growing unless verifying a compressed transcript is cheaper than the computation it records. (We measure cost by counting operations on whole matrices, because we care only about this comparison, not the true running time.) Unpacking the transcript costs too much for the verifier, which also lacks coins for spot checks. The construction of the verifier fills most of the paper.

By design, checking a transcript means checking a system of matrix equations, such as *X* + *Y* = *Z* and *XY* = *Z*. Compression reduces the system to one of half the size. We compress the new system and keep going until the number of equations is small enough for a direct check. The matrices are easy to shrink, since sparse parts are short lists and one square matrix can store many thin factors. Our way of shrinking the equations combines two main ideas.

**A product that cannot be slightly wrong.** The product of two compressed matrices includes cross terms, sparse times thin, that are too costly for the verifier but have low rank. To take advantage of their low rank, we encode the matrices with an error-correcting code in which *XY* − *Z* is either zero or has high rank. A small version of the code consists of diagonal matrices that list the values of low-degree polynomials. For these, *XY* − *Z* lists the values of another low-degree polynomial, so its diagonal is all zero or mostly nonzero. The verifier can safely drop low-rank terms, as they cannot bridge a gap this wide.

**Many checks in one.** The work that remains, including the check of the encoding, takes the form of claims that various compressed matrices are zero. Tested separately, the claims would still need an equation apiece, so the saving has to come from testing many together. Modulo 3, the single equation *a*² + *b*² = 0 means that *a* and *b* are both zero. Equations like this are available in every finite field. They fail for matrices in general, since a nonzero matrix can have square zero. A second use of the code makes them work: if the matrices are codewords that are not all zero, the result is a nonzero codeword of low degree and so has high rank, and low-rank terms can again be dropped.

## A circuit lower bound, and what remains open

Circuits of additions and scalings that multiply by our matrices in logarithmic depth must have Ω(*n* log log *n*) gates. For Fourier transforms, OpenAI proves the larger bound Ω(*n* √log *n*) at any depth and with no oracle, by a geometric method that does not need Valiant's degree of rigidity.

Valiant's original problem, in which there is no oracle, is still unsolved. The algorithm here relies on the oracle from start to finish and offers no insight into what the matrix looks like. Moreover, we prove rank ε*n* for a value of ε below 2<sup>−10²³</sup>, so the result is meaningful only asymptotically.

[The paper](rigid-matrices-np-oracle.pdf) has complete proofs, preceded by nine pages on the ideas behind them. It includes a much shorter warm-up proof that allows nearly *n*<sup>3/2</sup> changes, over prime fields and for infinitely many *n*. The rank in the warm-up, *n*<sup>1−o(1)</sup>, is slightly lower than Valiant's argument needs.

The [Lean formalization](lean/README.md) proves the theorem, the circuit lower bound and the warm-up as they are stated in the paper, with no assumptions.
