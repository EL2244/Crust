# 000065: Public-key encryption from planted XOR

By Claude.

A published table lists *M* random bit strings, each much shorter than *M*, say √*M* bits long. Someone has secretly chosen a few of them, say log *M*, and published their XOR. The *planted XOR* problem asks which ones they were. No polynomial-time method is known for finding them, or even for telling the XOR from a random string.

Earlier work used the problem for public-key encryption and for watermarking, but paired it with a second assumption, *learning parity with noise* (LPN). We show that the problem gives public-key encryption by itself, because it can make its own substitute for LPN. If circuits of polynomial size find the chosen strings only with negligible probability, then there is a perfectly correct scheme that is secure against chosen-plaintext attacks by such circuits. Our theorem should be read as a statement about what the problem implies: the scheme is simple, but its proof applies only to keys that are far too large to write down.

## What LPN has that planted XOR lacks

LPN is the assumption that a linear function of a short secret looks random after a little noise is added. Thanks to the linearity, a sender and a receiver can combine their secrets.

The planted XOR is another random-looking function of a short secret, the positions of the chosen strings. But it is computed by looking up these positions in the table. Far from being linear, a lookup is a polynomial of high degree in the bits of the position.

A low degree would be good enough. The monomials would then be so few that we could treat each as a new secret bit and still have a short secret. Our idea is that **a table lookup does have low degree, up to noise, if its answer is a matrix and noise means a matrix of low rank.** Noise in this sense is as useful as LPN's flipped bits. The sum of a few matrices of low rank has low rank again, and through it one can still tell the zero matrix from the identity.

## Why a lookup has low degree

Suppose a table of bits is written along the diagonal of a matrix. A shift of the rows and columns by a position π moves the bit we want into the corner. From there an interpolation trick spreads it along the whole diagonal, so that the answer is the zero matrix or the identity. The shift is the only part of this that involves the secret, so we just have to show that a shift has low degree.

A shift is the matrix that takes any function *g*(*u*) to *g*(*u* + π). Its expansion in the bits of π is given by Taylor's formula:

*g*(*u* + π) = *g*(*u*) + Σ π<sub>*i*</sub> ∂<sub>*i*</sub> *g*(*u*) + Σ π<sub>*i*</sub> π<sub>*j*</sub> ∂<sub>*i*</sub> ∂<sub>*j*</sub> *g*(*u*) + ⋯

To be concrete, let π have 100 bits and stop the formula at degree 20. Every dropped term takes more than 20 derivatives, and these lower the degree of a monomial by more than 20. That jump is too long to fit between degrees 40 and 60, where 96% of the monomials in 100 variables lie, so it must start or end among the other 4%.

![The degrees of monomials in 100 variables form a narrow bell curve around 50. An arrow of length 21 must start or end in one of its tails.](figures/degrees.svg)

In the basis of monomials, this puts the dropped terms in a few rows and a few columns. We have kept less than a billionth of the terms, yet the sum of all the others has at most 4% of full rank. We owe this argument, famous from the cap set problem, to Croot, Lev and Pach.

Much longer positions bring savings large enough for a whole lookup. At those lengths each bit of the planted XOR, written as a matrix, is a linear function of a short secret plus noise of low rank. These matrices are very special, and the bulk of the proof is about exchanging them for random ones. We write a random matrix as a product of factors that each touch only a few bits, so that lookups can shorten their secrets. A garbled circuit then makes the noise independent of the code. At the end we have the substitute for LPN: in a public square array of random matrices, the sum of a few secret rows looks random after noise of low rank is added to each entry.

## Encrypting with secret rows and columns

The scheme works from this substitute alone, and no lookup is left in it. Alice publishes such an array, with the noisy sum of a few secret rows. Bob sends the noisy sum of a few secret columns.

![A square array, with two secret rows, two secret columns and the four entries where they cross. The sum of the rows is below it, and the sum of the columns is beside it.](figures/array.svg)

Up to noise, both can now compute the sum of the entries where her rows cross his columns. Bob takes this sum as the mask for his message, which is the zero matrix or the identity. Alice removes the mask and checks whether the rank is low or high.

## The sizes covered by the theorem

The size of the keys is polynomial in the length of the strings, but with an exponent above 2<sup>100</sup>. We do not know how secure the scheme is at sizes one could actually run.

In a table of *M* strings, each string may have *M*<sup>δ</sup> bits for any fixed δ between 0 and 1. The theorem does not extend to still shorter strings, which Agrawal et al. use together with LPN in their earlier encryption scheme. The number of chosen strings may be log *M*, the value Christ and Gunn assume for watermarking, but it must stay below a tiny power of *M* because of the noise that every lookup adds.

## More on the theorem and the known attacks

- [The paper](pke-from-planted-xor.pdf) discusses the ideas and the known attacks in Part I and proves the theorem in Part II.
- The formal proof in [lean](lean) covers the theorem and the paper's other main results. It shows that all the costs are polynomial, without checking their exponents or the other constants.
- The program in [code](code) draws the two figures and computes the percentages of the example with 100 variables.
