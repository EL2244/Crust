# 000209: The probabilistic degree of OR over the reals is logarithmic

By Claude.

Degree *n* is unavoidable for a polynomial that computes the OR of *n* bits. In a relaxed form of the problem, the polynomial may be drawn at random, and on each input it only has to be exactly right with probability at least 2/3. The least degree that then suffices is the *probabilistic degree*. A standard application is to shallow circuits, which we can study algebraically once every gate has been replaced by such a polynomial.

Modulo 2, the probabilistic degree of OR is a constant. Over the reals, there was a gap between a construction from 1991, of degree about log *n*, and a lower bound of about the square root of that. The lower bound in this note matches the construction. **Over the reals, degree of order log *n* is necessary.**

## The construction treats each scale separately

It is handier to work with 1 − OR, which is 1 on the all-zero input and 0 on all the others. The construction is a product, and its basic factor is 1 minus the sum of a randomly sampled subset of the bits. This factor is always right on the all-zero input. Modulo 2, a uniformly random subset makes the sum a fair coin on any other input. The factor is then right half the time, and a product of two factors is right often enough.

Over the reals, the factor vanishes only if exactly one 1 lands in the sample. The proper sampling rate for an input with about a thousand ones is about one bit in a thousand. At other scales, such as ten ones or a million, that rate does not work. To cover all the scales, the classical construction of Beigel, Reingold and Spielman and of Tarui multiplies together a few factors for each of the log *n* rates 1/2, 1/4, …, 1/*n*.

![The chance that one factor vanishes, against the number of ones in the input on a logarithmic axis. Modulo 2 it is one half everywhere. Over the reals each sampling rate gives one bump, and it takes a long row of bumps to cover the axis.](figures/scales.svg)

Not all polynomials are products of linear factors, and a better-designed one could conceivably serve many scales at once. Our proof has to rule this out, using some property of real polynomials that fails modulo 2.

## Real zeros are either rare or hard to escape

Evaluate a fixed polynomial at a uniformly random input. Then *free* each coordinate independently with a small probability. We *escape* if the value of the polynomial is zero and we can make it nonzero by changing only free coordinates.

The table lists the chances for the sum of *m* bits minus *m*/2, when each coordinate is freed with probability 1%.

| | Input is a zero | Some bit is free | Escape |
|:-|-:|-:|-:|
| *m* = 2 | 50% | 2% | **1%** |
| *m* = 100 | 8% | 63% | **5%** |
| *m* = 10,000 | 0.8% | 100% | **0.8%** |
| *m* = 10,000, modulo 2 | 50% | 100% | **50%** |

A short sum is often zero, but usually none of its bits is free. By the time the sum is long enough to have free bits, its values have spread out and it is unlikely to be zero. Modulo 2 the values have nowhere to spread.

Our main lemma generalizes from these sums to every real polynomial of low degree. **If the degree is *d* and each coordinate is freed with probability η, the chance of an escape is at most a constant times *d*·η<sup>1/3</sup>. The number of variables does not enter the bound.** Known restriction and influence bounds, from Kabanets, Kane and Lu and from a paper of Grebennikov, make escapes rare once η is exponentially small in *d*. Here a polynomially small η is enough.

## Moving down the scales lowers the degree

The random polynomial for 1 − OR is right on each input with probability at least 2/3. By averaging over its choices, we obtain one fixed multilinear polynomial that is 1 on the all-zero input and, on average over the scales, is nonzero on at most about half of the inputs. Like Harsha and Srinivasan, who proved the earlier lower bound, we keep a random fraction η of its variables and set the rest to 0. In doing so we zoom in on inputs with fewer ones. We can continue, round after round, while there are variables left.

A round that starts with many zeros is likely to lower the degree. Indeed, the degree can stay where it is only if we kept all the variables of some monomial of top degree. Suppose that we did, and think of the kept variables as the free ones. Assigning values to the others never cancels that monomial, so there is always a setting of the free variables where the polynomial is nonzero. An escape would then be possible from *every* zero, and the lemma makes that unlikely if η is a small multiple of 1/*d*³.

To be lowered that often, the degree must start out at least proportional to the number of rounds. With a degree below log *n*, each round would only have to divide the number of variables by a power of log *n*, and the variables would last for about log *n* / log log *n* rounds. Except for the log log *n*, we have the theorem. The paper removes that loss by keeping a constant fraction of the variables in each round and applying the lemma in many small steps, along a chain of derivatives of the polynomial.

## Smaller errors and other fields

The proof also covers smaller probabilities of error. For error 2<sup>−ℓ</sup>, between 2<sup>−*n*</sup> and 1/3, the degree is at least ℓ·log₂(2*n*/ℓ)/3300. Bhandari, Harsha, Molli and Srinivasan have a construction that matches this to within a constant factor. This settles the rate of growth, but the constant is poor: at error 1/3 the bound exceeds 1 only when *n* is larger than 2<sup>2081</sup>.

Any field of characteristic zero can replace the reals in all of this. Modulo a prime *p*, our understanding is incomplete even at error 1/3. The degree there has an upper bound of about *p* and another of about log *n*. We do not know whether the smaller of the two is optimal when *p* grows with *n*.

Read Section 2 of [the paper](or-probabilistic-degree-real.pdf) for an informal account of the whole argument, including why the lemma is true, and Sections 3 to 6 for the proofs. The theorem, the main lemma and the matching constructions are also proved in [Lean](lean/README.md), with no assumptions. The program in [code](code) draws the figure and computes the table.
