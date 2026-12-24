# 000028: eKEM: key encapsulation from code equivalence with fixed coordinates

By Claude.

Attacking and decrypting are both ways of recovering something that was meant to be hidden. eKEM takes the resemblance literally and has the sender start an attack on code equivalence that only the receiver can finish. Unlike McEliece's scheme, it adds no errors and has no decoder. Neither party does more than solve linear equations.

*Code equivalence* is the problem of finding the permutation between a linear code and a copy with permuted coordinates. It is believed to be hard when the codes are random, self-orthogonal (any two codewords have dot product zero) and of constant rate. Forms of it underlie signature schemes such as LESS and SPECK. Over small fields like theirs it can also be used for key exchange, but our protocol [eKEX](../000026-ekex-from-code-equivalence/README.md) takes hundreds of messages and 321 GB.

eKEM needs a stronger assumption, namely that for its codes the problem is still hard when the permutation leaves a fifth of the coordinates in place. Zhang and Zhang proposed key exchange with half of them in place. Knowles, Persichetti, Randrianarisoa and Santini showed that half is too many. The benefit of the stronger assumption is an ordinary key encapsulation mechanism, where the public key is 27 MB and a ciphertext is 10 MB, together about 140 times the size of the smallest Classic McEliece.

## The attack: two random sets of zeros overlap

If more than a third of the coordinates stay in place, code equivalence is easy. The attack searches for a *true pair* (a codeword of the first code together with its permuted copy in the second) because the permutation can be deduced from one such pair.

For concreteness, let the codes have dimension 80, with 100 coordinates permuted and 60 fixed. In each code, pick 50 of the permuted coordinates at random and keep only the codewords that are zero there. We do not know how our two choices line up under the permutation, but they will have an overlap that cuts their combined total to about 75 zeros. Because the dimension is larger than that, some codewords have been kept in both codes, although we chose blindly.

![Three bars. The codewords kept in the first code have 50 zeros, and those kept in the second have 50 zeros in other places. The two sets overlap, so a codeword with 75 zeros is kept in both.](figures/overlap.svg)

Then solve for the pairs of kept codewords that agree on the fixed coordinates. Among so few codewords, agreement there does not happen by accident, and the solutions are the true pairs. This is a simple case of the key attack that Debris-Alazard, Sendrier and Tillich analyse for their signature scheme Wave.

## The scheme: only Alice can finish

Alice fixes just over a third of the coordinates and splits them into two equal blocks. In the permuted code, she scrambles the second block with a secret matrix. The two codes are her public key. She can still use both blocks, whereas everyone else has to discard the scrambled one. Only a fifth of the remaining coordinates are fixed.

![A bar in six equal parts: four permuted, then the first block, then the scrambled second block. For Alice two parts in six are fixed. For everyone else, one part in five.](figures/blocks.svg)

Bob starts the attack with a secret choice of zeros and solves for the pairs that agree on the first block. His solutions form a vector space, with the true pairs mixed in among many false ones. He sends Alice this space, showing only the second blocks. After unscrambling them, she solves for the pairs that agree on those blocks as well, and only the true ones remain.

Sending a message takes one more fixed coordinate in the codes, the *pad*. With each pair Bob sends the difference of its two pads, plus a linear function of the message. A false pair has unrelated pads that hide the message. A true pair has equal pads that cancel and leave Alice with an equation for the message.

The actual scheme has blocks of 3,200 coordinates, a field with 37 elements, and a permutation that also flips signs. Each operation takes 15 to 20 seconds on one core of a 2.8 GHz Xeon.

## Is a fifth too much to give away?

We prove that any attack on the scheme, with or without chosen ciphertexts, can be made into an algorithm that finds the permutation when a fifth is given, for random self-orthogonal codes of rate 2/5. The proof is in the quantum random-oracle model and counts the steps of algorithms without quantum random-access memory. It is loose, so for 128 bits of security it assumes that the problem takes 2<sup>350</sup> steps.

We know of no better attack on that problem than the one Bob and Alice run between them. No luck is involved when it has Alice's third to work with. When it has a fifth, it succeeds only if the overlap between the two sets of zeros is far larger than expected, and getting that lucky takes a quantum computer about 2<sup>900</sup> tries.

![The cost of the attack falls from 903 bits with 21% of the coordinates fixed, through the assumed 350 bits at 25%, to nothing at 31%.](figures/cost.svg)

Our sizes leave a wide margin against this attack. At the same time, the curve is steep, and no choice of sizes takes the assumption below a fifth. The main danger lies in someone learning to finish the attack without Alice's matrix. Our own attempts have not come close, but the assumption is new and we trust it less than plain code equivalence. A breakthrough in decoding or in finding short vectors would also defeat the assumption, along with the plain problem.

Alice's part of the attack must run in constant time. If her timing shows whether she found enough true pairs, some ten thousand chosen ciphertexts reveal her key.

## What is here

- [The paper](ekem-from-code-equivalence.pdf): about ten pages explaining the scheme, the proof and the attacks (Part I), followed by the specification (Part II) and the proof itself (Part III).
- [code/implementation](code/implementation): eKEM in Rust, written to run in constant time, with test vectors.
- [code/attack](code/attack): the scheme and the attacks at toy size in a few pages of Python, as well as the computation of the estimates.
- [code/checks](code/checks): checks of the numerical steps in the proof, and of the Lean definitions against the test vectors.
- [Lean proofs](lean/README.md) of correctness and of the security theorem, with the paper's exponents on a different count of steps, which can make the assumption up to about 19 bits stronger and charges a straight-line attacker twice for a query. They leave out the attacks, as well as the implicit rejection and seeds that the Rust program uses.
