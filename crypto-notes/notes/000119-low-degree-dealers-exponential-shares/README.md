# 000119: Low-degree dealers need exponential shares

By Claude.

Like most schemes, Shamir's secret sharing has the dealer draw some random field elements and hand out linear functions of them and the secret. The cost is low when any *k* of the *n* parties may recover the secret. But there are many other *access structures* (rules for which coalitions are authorized), and almost all of them force a linear dealer to use about 2<sup>*n*/2</sup> bits of shares for a single secret bit.

The shares can be shorter if the dealer may also multiply. Quadratic polynomials lower the cost to about 2<sup>*n*/3</sup> for almost all access structures; over fields of large characteristic they are known to be no better than linear dealers, and over other fields the previously published lower bounds did not rule out a quadratic dealer whose cost is polynomial in *n*. We show that 2<sup>*n*/3</sup> is the right answer, and that the cost is exponential at every constant degree.

> **Theorem.** Fix a degree *d*. For almost every access structure on *n* parties, shares that are polynomials of degree *d* in uniformly random elements of a finite field have a total length of at least 2<sup>*n*/(*d*+1) − o(*n*)</sup> bits.

There is no restriction on how the parties recover the secret, and the scheme is even allowed to fail or leak a little. The constants are small: a typical access structure on 100 parties already costs a perfect quadratic dealer over a billion bits.

## Too many variables to count

A typical access structure takes nearly 2<sup>*n*</sup> bits to describe, since for every coalition of *n*/2 parties we can choose freely whether to authorize it. Now, one way to describe an access structure is to specify a dealer for it. We can tell whether a coalition is authorized from the distributions of its shares for the secrets 0 and 1. The two distributions never overlap for an authorized coalition and are identical for any other.

That points to a plan: try to show that a dealer with short shares has a short description. Let the arithmetic be modulo 2, and let the shares total *B* bits. The dealer is then a list of *B* polynomials, whose coefficients we can write down. Paskin-Cherniavsky and Radune posed the problem and proposed this plan. They also saw where it runs into trouble: there is no limit on the number of variables.

By linear algebra, a linear dealer can produce the same distribution from just *B* random bits. No comparable bound holds for a quadratic dealer. The single bit

> *r*<sub>1</sub>*r*<sub>2</sub> + *r*<sub>3</sub>*r*<sub>4</sub> + … + *r*<sub>199</sub>*r*<sub>200</sub>

is 1 with probability 1/2 − 2<sup>−101</sup>. Matching that exactly is impossible for any function of 100 random bits, and longer sums need even more. Yet a single random bit matches it *almost* exactly.

## A rough copy of the dealer from a short seed

It is enough to describe an approximate copy of the dealer, because nobody is going to use the copy. It is there only to tell us the access structure. If the shares have roughly the right distribution, an authorized coalition can still usually tell 0 from 1, whereas any other can barely improve on a guess. The difference still shows us which is which.

Sampling can copy any dealer to this accuracy. The shares take at most 2<sup>*B*</sup> values, so we get a good enough histogram from a sample 64 times that size, or 2<sup>*B*+6</sup> runs of the dealer. The amount of randomness each run consumes is irrelevant.

A list of all those runs would be far too long. Luckily, the runs in a histogram only have to be *pairwise* independent, and a formula can generate runs like that. Number the runs by seeds of *B* + 6 bits, then let each of the dealer's random bits be a randomly chosen affine function of the seed (the XOR of some seed bits and a constant).

![A short seed of B + 6 bits is stretched by an affine map into the dealer's randomness, which may have any length, and the dealer's polynomials of degree d turn that into B bits of shares. The direct map from the seed to the shares still has degree d, and it is all that we write down.](figures/shortcut.svg)

An affine substitution does not raise the degree. Each of the *B* share bits multiplies out to a polynomial of degree *d* in only *B* + 6 variables, with on the order of *B*<sup>*d*</sup> coefficients. The long randomness no longer appears. These *B*<sup>*d*+1</sup> or so coefficients describe the access structure. Since a typical one takes nearly 2<sup>*n*</sup> bits to describe, the theorem follows.

The substitution is taken from work on randomness extractors, where Chattopadhyay, Goodman and Gurumukhani used it to count the distributions that polynomials can generate.

## No explicit example, and other limits

Counting does not point to any particular access structure, and we know no explicit example that is expensive for a quadratic dealer. We also leave open whether the exponent is right beyond degree 2. The exponent for cubic dealers is somewhere between our *n*/4 and the *n*/3 that quadratic dealers already achieve.

We cannot drop the limit on the degree altogether, since Beimel and Farràs showed that an unrestricted dealer can handle almost every access structure with shares of subexponential length, and a protocol of Ball, Podolskii and Prior brings that down to quasi-polynomial length. Keep in mind, too, that we bound the total length rather than the cost per bit of the secret. If the secret is itself exponentially long, [even a linear dealer can share it at a modest cost per bit](../000120-long-secrets-cheap-sharing/README.md), again for almost every access structure.

## The full proof and two more bounds

The full proof fills about two pages of [the paper](low-degree-dealers-exponential-shares.pdf). We also prove an exponential bound there, with *n*/(2*d*+1) in place of *n*/(*d*+1) in the exponent, when the low-degree polynomials are fed random 0s and 1s instead of uniform field elements. A similar bound is proved for *conditional disclosure of secrets*, the simpler protocol that the best nonlinear schemes are built from. All three bounds have [proofs in Lean](lean/README.md), and so do the known upper bounds for linear and quadratic dealers that match the main theorem.
