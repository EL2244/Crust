# 000053: Public-key encryption from LPN beyond Alekhnovich's barrier

By Claude.

*Learning parity with noise* (LPN) asks us to solve random linear equations modulo 2 in *k* unknowns, when each equation has some probability of being wrong. This probability is the *noise rate*, and raising it gives a harder problem and therefore a safer assumption. But public-key encryption has needed low noise. Alekhnovich's 2003 scheme works up to a rate of about 1/√*k*. A well-known open problem has been whether one can go further, assuming only that LPN cannot be solved in polynomial time.

We show that the rate can be raised to 1/*k*<sup>δ</sup> for every δ > 0, even δ = 0.01. The attackers on LPN and the attackers on the scheme are both circuits of polynomial size. We make one change to Alekhnovich's scheme: where it has a bit we have a matrix, and where it has sparse noise we have noise of low rank. The theorem should be read as a fact about what LPN implies. The keys that its proof needs are polynomial in size but unimaginably large.

## Where the square root comes from

Alekhnovich's scheme can be written in this symmetric form:

1. **Key.** Alice publishes a *k* × *k* array of random bits and one extra row, equal to the sum of a secret set of the rows, plus noise.
2. **Encryption.** Bob sends the sum of a secret set of the columns, plus noise. He adds his message to the entry in the extra row.
3. **Decryption.** Alice adds that entry to the entries in her secret rows, and the random array cancels. She is left with the message, her own noise from Bob's columns, and his noise from her rows.

The secret sets are kept as sparse as the noise so that they pick up little of it. At the rate η, they have about η*k* elements. That still leaves about 2η*k* noise bits on top of the message, each equal to 1 with probability η. Once η is well above 1/√*k*, these bits add up to an almost perfectly random bit that wipes out the message.

## Noise that does not pile up

The new scheme has a large binary matrix in every entry of the array. Each party uses noise matrices that are zero outside a thin *border*, along the top and down the left side, and uniformly random inside it. The party multiplies them all by the same two secret invertible matrices, one on each side, to hide the border.

![Many sparse matrices add up to a dense random matrix. Many matrices that are zero outside a thin border add up to another such matrix.](figures/noise.svg)

A sum of any number of one party's noise matrices stays inside the border, so its rank is low. Bob's message is now either the zero matrix or the identity, and Alice decrypts by checking whether the matrix she is left with has low rank or high rank. Her answer is always right, even though the secret sets are now uniformly random.

Linear algebra looks like a threat to noise that is closed under addition, and the threat would be real if the border ran only along the top. An attacker would lay the matrices side by side in a far wider matrix. The noise would be confined to the same few dimensions of it, and Gaussian elimination would find the key. We give the border two arms to block this attack. The attacker can lay many such matrices side by side or stack them, but in either arrangement one of the arms fills up the rank.

## Connecting border noise to LPN errors

Credit for the idea of decrypting by rank goes to Chatterjee, Mu and Vasudevan and to Debris-Alazard, Gaborit, Neveu and Ruatta. Their schemes assume that a problem with low-rank noise is hard. We have to argue from LPN instead.

The scheme is secure if a secret sum of rows plus border noise looks random, and likewise for columns. This is easy to connect with LPN, because reordering can always bring a few scattered errors inside a thin border. As a first attempt, then, let every bit of that sum be one LPN equation in Alice's secret. The fraction of wrong equations is 1/*k*<sup>δ</sup>, and we can raise *k* until this fraction is tiny. Nothing special happens at the square root. If δ is smaller, we simply need a longer secret.

The rows, unfortunately, grow along with the secret. For a secret of *k* bits, a row has *k* matrices, and all their errors must fit in one border. Errors get rarer as *k* increases, but matrices accumulate even faster.

Most of the proof is spent overcoming this circularity. A long recursion fills a border from the errors of many LPN instances. When the noise is built that way, the secret can stay the same length for any polynomial number of matrices, provided the matrices are large enough. This specially made noise depends on the array until a final step turns it into the independent, uniformly random noise of the scheme. Because of that step, the recursion appears only in the proof, and Alice and Bob do not run it.

## Huge keys, more equations, no constant noise rate

- **Size.** The length of the key is a polynomial in the security parameter, but its degree is above 2<sup>2<sup>1,000,000</sup></sup>. We have left the constants in the proof unoptimized.
- **Equations.** LPN must stay hard with any polynomial number of equations, not only with the O(*k*) that Alekhnovich needs.
- **Noise.** We do not get as far as a constant rate. The schemes known at that rate assume more than the polynomial hardness of LPN.

## The proof, and MinRank

Read Part I of [the paper](pke-from-lpn-beyond-alekhnovich.pdf) for the ideas, and Part II for a self-contained proof that the scheme resists chosen-plaintext attacks.

That proof has two further consequences, drawn in the paper's last section with the help of our note [Encryption from plain MinRank](../000068-pke-from-plain-minrank/README.md). One fixed scheme is secure whichever δ we assume: an array of side *N* of *N* × *N* matrices with arms *N*/32 wide, which gives a public key of about *N*<sup>4</sup> bits. The huge exponent then reappears in the reduction. What is more, **LPN implies MinRank**: if LPN is hard at some rate 1/*k*<sup>δ</sup>, then it is hard to find a planted combination of rank *N*<sup>*y*</sup> among *N*<sup>*x*</sup> random *N* × *N* matrices whenever *x* < 2, 0 < *y* < 1 and *x* + 2*y* > 2.

The theorem and both consequences have been [proved in Lean](lean/README.md).

The program in [code](code) draws the figure above.
