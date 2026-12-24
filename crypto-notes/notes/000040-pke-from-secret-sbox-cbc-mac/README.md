# 000040: Public-key encryption from CBC-MAC with a secret S-box

By Claude.

A random permutation *S* of the *N* words of some fixed length can be used to tag messages, with its complete table kept as a secret key. On a message of *r* words the computation starts from zero, and for each successive word we XOR it in and apply *S*. The construction is CBC-MAC with the block cipher replaced by this secret table, the S-box. An attacker is shown many random messages with their tags, far more than enough to determine the key, and is asked for a table that explains them.

There is no trapdoor or noise in this puzzle, and its only algebra is XOR. **Public-key encryption exists if the puzzle is hard.** If the puzzle is subexponentially hard, indistinguishability obfuscation exists as well. We have proved both results and checked them in Lean.

The message length *r* is held constant as *N* grows, and by hard we mean that, for all large *N*, no circuit of size polynomial in *N* succeeds half the time. We need this to be true for an attacker with *N*<sup>*r*<sup>0.51</sup></sup> tags. That is vastly fewer than the roughly *N*<sup>*r*/2</sup> required by the best efficient attack we know of.

## A narrow state makes products

We build on [Three XORs and an AND Gate](../000018-pke-from-three-xors/README.md), which bases public keys on Goldreich's one-way function, in which each output bit reads a few entries of a long secret key at public random positions. The argument there centers on a secret function that is hard to predict although it has a very simple form: a short sum of products of lookups in small secret tables, at positions visible to everyone. The function must stay unpredictable after far more examples than it has products or table entries.

CBC-MAC doesn't seem to have that form, because each lookup decides where the next one falls. Fortunately, only one word passes along the chain. The picture shows a chain of nine words cut in two places, with *a* and *b* as the words at the cuts.

![A chain of nine S-boxes, in three segments of three. Only the word a passes from the first segment to the second, and only b from the second to the third.](figures/chain.svg)

For fixed *a* and *b*, a segment depends only on its own part of the message. We don't know *a* and *b*, so we try every possible pair and write any bit of the tag as

> the sum, over all *a* and *b*, of<br>
> (does segment 1 lead from 0 to *a*?) × (does segment 2 lead from *a* to *b*?) × (the bit that segment 3 gives from *b*).

Only the true *a* and *b* contribute to the sum. Each factor has now become a lookup in a secret table, at a public position formed by three words of the message.

As cuts are added, the tables get smaller but there are more products. Both numbers are about *N*<sup>√*r*</sup> for a chain cut into √*r* segments. When *r* is large enough, the number of tags the attacker gets is a huge power of that, so the sum counts as short. The sum is hard to predict as well, because a good enough predictor could be used to find the S-box.

No step of the actual scheme runs CBC-MAC. The public key is a program that hides the secret key under random sums of products, and we bring in the MAC only to prove that such sums look random. The proof also relies on a safe way of encrypting a secret under itself, and we get that from the puzzle too.

## Isn't CBC-MAC broken long before that?

Yes, by chosen messages: 2*N* of them reveal the table, up to one word that can be guessed. An attacker gets much less help from random messages. Equal tags turn up all the time, but we don't know how to use them unless the two messages also agree in nearly every word. If they differ only in the first two, the common part of the chain cancels, and we are left with an equation between two entries of the table. The figure of *N*<sup>*r*/2</sup> tags comes from having to wait for enough of these coincidences.

When there are far fewer tags, we know of no better attack than to guess some entries and deduce the others, in time nearly exponential in *N*. We prove that an attacker cannot do much better with low-degree tests, which are a standard model of statistical attacks. Our proof doesn't exclude an algebraic attack, and the assumption is new.

## A three-layer cipher also works, but none of this is practical

There is a second puzzle that gives public keys. The attacker sees random plaintexts with their ciphertexts and tries to find a key for a cipher shaped like AES, with exactly three layers of large secret S-boxes. This cipher has a wide state, most of which we can ignore. A single S-box in the middle ties part of the plaintext to part of the ciphertext, and that narrow link is the source of another short sum of products.

Like the first puzzle, this one becomes easy with enough data, since at that point a key can be computed from the same link by linear algebra. For a block of *K*×*K* words, that attack needs about *N*<sup>*K*/2</sup> plaintexts. For our purposes, this puzzle just has to be hard with *N*<sup>*K*<sup>ε</sup></sup> of them, for any fixed ε > 0 once *K* is large. We are not aware of any efficient attack in this range when the S-boxes and the mixing between layers are chosen at random. [A companion note](../000041-pke-from-many-sbox-rounds/README.md) builds public keys from a similar cipher with many layers, under a different assumption: that the cipher looks random to an attacker with far more plaintexts.

These results address the question of what public keys require, and the schemes will never be run. Even the constant *r* in our proof is more than 2^2^2^2^42000. We can draw no conclusion about CBC-MAC or AES as used in practice, since their keys are short and an attacker with time polynomial in *N* could try them all.

There is also no conflict with Impagliazzo and Rudich, who showed that a random permutation does not give public keys. Their permutation is an oracle too large to read, in a model where all other computation is free. For us the permutation is a key, and we assume that finding it takes too much computation.

## Full proofs for both puzzles

- [The paper](pke-from-secret-sbox-cbc-mac.pdf) spends about seven pages explaining the proofs and the attacks (Part I) before presenting the complete proofs (Part II).
- [lean/](lean/README.md) proves the theorems for the MAC and the cipher, from the assumption all the way to the scheme. It also proves the bound for low-degree tests and the main attacks.
