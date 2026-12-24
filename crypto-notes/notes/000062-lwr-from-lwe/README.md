# 000062: Rounding costs one unknown

By Claude.

Learning with errors (LWE) hides a vector of secret unknowns by publishing its inner products with the rows of a random matrix, each plus a small random error. Learning with rounding (LWR) rounds each inner product rather than adding an error to it. Designers like rounding because it uses no randomness and shortens messages. On the other hand, it is harder to justify, since a rounding error is determined by the very number it is meant to hide.

We make up for this dependence with one more entry in the secret. **LWR with *n* + 1 unknowns is at least as hard as LWE with *n* unknowns and as many samples, if the LWE errors are uniform on a rounding interval.** In an [earlier reduction](https://eprint.iacr.org/2015/769) from these errors, Bogdanov and coauthors avoid the extra unknown but discard most of the samples. We keep them all, with a reduction short enough to show here.

## Choose the answer, then repair the question

The rounding intervals must divide the modulus evenly, so let us work modulo 100 and round to the nearest ten. Rounding adds between −4 and 5 to a number, and our LWE errors will be uniform on those ten values. Without knowing the secret, we must convert the LWE samples we are given into LWR samples.

Suppose an inner product is 43 and its error is 4. We see their sum, 47. It seems natural to round the sum, but that produces 50 when the right answer is 40, and we cannot detect such mistakes.

Instead, pick the rounded answer at random, say 80. Our 47 is 33 short of it, and we supply the missing amount by appending 33 to the row and 1 to the secret. The inner product is now 76. That number is hidden from us, but we know that it is 80 minus the error, which means it rounds to 80 for any value of the error.

![A number line cut into intervals of ten. The hidden 43 and the visible 47 lie in different intervals. Adding 33 slides them to 76 and 80, which lie in the same one.](figures/slide.svg)

Do this for every sample. They all share the same 1, so in total we add one column to the matrix and one unknown to the secret. The result does not look arranged: a random multiple of ten minus a random error is a uniform number, as an inner product should be, and a random change of basis hides the 1. Therefore an attack on LWR works on our samples, and in doing so it breaks LWE, whether the attack tells the samples from random or finds the secret.

Engineers will recognize the new column as a *dither*, their word for known random numbers added before rounding to make the error independent of the signal. [Lyu, Liu and Ling](https://eprint.iacr.org/2024/714) added one to LWR and proved, from the same uniform errors, that this variant is hard. We observe that in ordinary LWR, one column of the matrix has been a dither all along. [Qian](https://arxiv.org/abs/2611.05136) also chooses the answers first and repairs the matrix, for a different kind of rounding, by guessing an equation on the secret where we add an unknown.

## Why this does not prove Saber secure

For [Saber](https://eprint.iacr.org/2018/230), the best-known key exchange that uses rounding, the proof meets two main obstacles. First, uniform errors are not the standard assumption. LWE is usually assumed with Gaussian errors, and we do not know of a useful reduction from those when the intervals are as short as Saber's.

Second, our matrix is unstructured, unlike Saber's, which is made of polynomials. One unknown there would mean a whole polynomial. Saber's secret has only three of them, so in the best case the trick would sacrifice a third of it.

## Extensions to short secrets and to Gaussian errors

The secrets in such a key exchange must be short, and the trick allows them to be drawn like the errors. That is enough to prove, from LWE with uniform errors, that a cousin of Saber is secure against eavesdroppers: its messages and its key look random. In the cousin, the matrix is unstructured and these secrets replace Saber's binomial ones.

We can start from Gaussian errors with their tails cut if we make the trick more elaborate. This version is less tight, since the ε in the bound becomes √ε, and the rounding must be much coarser, with an interval wider than the errors by a factor of the number of samples. However, it guesses a few errors instead of adding a column, so the number of unknowns stays the same. When the modulus is a power of two, other proofs that the rounded values look random use either even coarser rounding or about as many times more unknowns as the modulus has bits. Our proof from Gaussian errors avoids both, and answers a question posed by [Alperin-Sheriff and Apon](https://eprint.iacr.org/2016/589).

## The proofs and a toy implementation

- [The paper](lwr-from-lwe.pdf) gives the proof of the main theorem in half a page, followed by explanations and proofs of the extensions.
- [lean](lean) formally proves the theorems described above, with the paper's bounds and a count of each reduction's steps.
- [code](code) runs the reduction on every sample of a toy size.
