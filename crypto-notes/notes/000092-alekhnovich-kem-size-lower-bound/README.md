# 000092: Why encryption from random codes is so large

By Claude.

In 2003 Alekhnovich built public-key encryption on the assumption that a random binary code is hard to decode. It is one of the plainest assumptions we have, but it makes for a large scheme. Our version, [ShannonKEM](../000021-shannonkem-from-random-codes/README.md), sends 1.3 MB for a public key and a ciphertext. HQC, which puts a ring structure on the code, sends under 7 kB.

A rough count indicates that for λ bits of security the design needs 6.3 λ<sup>5/2</sup> bits, or about 150 kB at λ = 128 before any safety margin. The count nearly doubles if decryption must almost never fail. We prove that if decoding is hard, and so is learning parity with noise at a low noise rate, no efficient method of decryption can improve on this count asymptotically, as long as both parties choose their secrets independently at random and send the syndromes whole, and the sender derives the key from the bits they share. The hardness that keeps the eavesdropper out also limits the recipient.

## Three requirements fix the size

Alice is the recipient and Bob is the sender. They each pick a secret, which is a long string of bits with only a few ones, called *errors*. Each multiplies their secret by a public random matrix to get the secret's *syndrome*, which they publish. Working back from the syndrome to the secret is the decoding problem.

Then each combines their own secret with the other's syndrome, as in Diffie–Hellman, and the result is a shared bit. Their two copies would be equal, except that every position where both secrets have an error flips one of them. The parties have three requirements to meet before they can make a key from these bits.

- **λ errors.** The basic attack is to guess half of the positions, hoping that all the errors are among them, and solve for them by linear algebra. Its chances halve with each error.
- **λ² positions.** By the birthday paradox, two sets of λ errors have to be spread over this many positions to stand a reasonable chance of missing each other. A syndrome is half as long as a secret, so it also has on the order of λ² bits.
- **√λ secrets each.** Every secret of Alice's pairs with every secret of Bob's, so the pairs produce about λ shared bits, as many as a key needs.

The net result is that each party sends about √λ syndromes of λ² bits, which multiplies out to λ<sup>5/2</sup>. An error-correcting code compensates for the flips, and the constant factor is set by Shannon's limit on such codes.

![The count at 128 bits of security. Two secrets with 128 errors in 33,600 positions give one shared bit, which a collision flips. With 35 secrets on each side, 31% of the shared bits are wrong, and the 70 syndromes take about 150 kB.](figures/count.svg)

## An objection: the flips are not random

This count overlooks something. Shannon's limit is for random noise, and these flips are fixed by the secrets. Alice knows hers, and Bob's are determined by his syndromes, so with unlimited time she could undo every flip. What is to stop a fast algorithm from undoing some of them?

The answer is that Alice lacks a trapdoor. She did not choose the matrix, and anyone can make secrets like hers. Anything she can learn from Bob's syndromes can also be learned by an attacker on the decoding problem. [Guo, Kamath, Rosen and Sotiraki](https://eprint.iacr.org/2020/1555) used the same observation to limit non-interactive key exchange from lattices.

Her first option is to use far fewer than λ secrets, as she did above. If one of Bob's syndromes told her anything about the flips his secret causes, then a standard reduction that was given the flips could find that secret in full. An attacker is not given them, but there are few enough to guess in far fewer than 2<sup>λ</sup> tries. So if decoding has λ bits of security, Alice gets no help from the syndromes. She gets none from her own secrets either, because they overlap so little that Bob's errors strike them independently. From her point of view the flips are indeed random noise.

Her other option is to use many secrets, which must be short if she is to save anything. With fewer positions the errors collide constantly, and each shared bit is almost pure noise. If she manages to decrypt anyway, we turn her into a fast algorithm for another standard form of decoding: learning parity with noise, at about Alekhnovich's own error rate. To cover that case, the theorem makes the extra assumption that this form is hard.

## For a single bit, redesigning the key does not help

A syndrome has λ² bits because Alice's errors have to miss Bob's. Could she avoid that with a public key that is made differently, without any errors in it? We have an answer for the simplest scheme, in which her key is about the length of one syndrome and Bob encrypts a single bit. If the random matrix and Bob's side are left as they are, then the same idea shows that in a secure scheme she can decrypt only if, with noticeable probability, she does hide a few errors in her key. Because of those errors, his syndrome is as long as before, up to a logarithm, and decoding still has to be hard. [Ben-Sasson, Ben-Tov, Damgård, Ishai and Ron-Zewi](https://eprint.iacr.org/2015/572) studied the complementary change, with other distributions of errors and the usual decryption, and showed that a conjecture in additive combinatorics would force the same length when decryption rarely errs.

## Smaller schemes have ways around the bound

The λ<sup>5/2</sup> bound concerns one design, which has both parties choose all their secrets independently at random and send the syndromes whole. Each secret is uniform among the strings with a fixed number of errors, in at most a quarter of the positions, and neither party has more secrets than half the length of a syndrome. Bob makes a key of at least λ bits, and whatever else he sends, from the shared bits and fresh coins alone. The bound is asymptotic, so the 150 kB is an estimate, not a proved minimum.

The count also shows how other schemes benefit from their assumptions. HQC keeps syndromes of λ² bits, but its ring expands one pair of secrets into thousands of shared bits, so a few syndromes are enough. Lattice schemes do away with the λ². They work modulo a large number, where a collision only nudges the shared value, so errors no longer have to miss each other.

We do not know whether a different design can get below λ<sup>5/2</sup> on Alekhnovich's assumption alone.

[The paper](alekhnovich-kem-size-lower-bound.pdf) goes over these arguments in its first eight pages and continues with the complete proofs. [A short program](code) computes the constants. [The Lean development](lean/README.md) proves all the theorems, including the constants, and assumes no result from the literature.
