# 000052: A one-way group action is not enough for key agreement

By Claude.

In a *one-way* group action, it is easy to apply a secret group element *g* to an object *x* but hard to work back from *x* and the result to *g*. Secretly shuffling and scaling the columns of a linear code is believed to be an example, and [it can be used for key agreement](../000019-walking-out-of-minicrypt/README.md). Is that true of every one-way action? Impagliazzo and Rudich showed that it is not true of a one-way *function* used as a black box. But the box in their attack has to be a table of unrelated random answers, whereas the answers of an action are related by algebra: applying *g* and then *h* is the same as applying *gh*.

We prove that their conclusion holds for actions in spite of this algebra. **Relative to an oracle, an action of the permutations of *n* letters is exponentially hard to invert, while every key agreement protocol is broken in polynomial time.** So there can be no black-box construction of key agreement, let alone public-key encryption, from an action that is merely one-way against classical attackers.

This oracle also rules out black-box constructions from two other assumptions that have come up in published open questions about public-key encryption:

- **A homomorphic one-way function is not enough.** A one-way function is homomorphic if anyone can compute *f*(*u* + *v*) from *f*(*u*) and *f*(*v*). [Alamati, Montgomery, Patranabis and Roy](https://eprint.iacr.org/2019/108) asked whether such a function gives encryption.
- **A hard problem in NP that has a statistical zero-knowledge proof is not enough,** even if its yes-instances can be generated together with their solutions. [Berman, Degwekar, Rothblum and Vasudevan](https://eprint.iacr.org/2018/548) asked the same about problems of this kind. It follows from the work of [Fischlin and Rohrbach](https://eprint.iacr.org/2023/1403) on lossy functions that a hard problem with such a proof is not enough without the solutions.

## Vectors that can only be added

For every *N*-bit vector, pick a random string to be its *encoding*. The oracle answers requests to encode a vector or to add two encoded vectors modulo 2, but it refuses to decode. Relative to this oracle, encoding is a homomorphic one-way function, and adding a secret vector is a one-way action.

We will have to improve on this first attempt at the oracle, because it allows key agreement. The picture shows [a protocol by Anokhin](https://eprint.iacr.org/2015/1127) that starts from a public *N* × *N* grid of encoded random vectors.

![Alice picks secret rows of the grid and sends their sum in each column. Bob picks secret columns and sends their sum in each row. Both can compute the sum of the cells where her rows cross his columns, which is the key.](figures/grid.svg)

The parties find the key by adding some of the sums they have received from each other. If the vectors were visible, the eavesdropper Eve could find Alice's rows by linear algebra. Since they are hidden, the oracle has to help her. The help must let her break this protocol and every other, but it must not let her decode a random vector.

## The oracle takes a vote

A short *hash* of each vector, made of a few random parities of its bits, is the right amount of help. From two-bit hashes Eve can write two equations for each column and solve the system for Alice's rows. Yet she learns almost nothing about a single long vector from two bits.

The oracle cannot return hashes directly, whether it fixes the parities or draws new ones each time. Alice and Bob could evade fixed parities by sticking to vectors that hash to zero. New parities would let Eve keep asking until she had enough of them to decode.

The hashes go instead to a *program* that Eve sends to the oracle with some encodings. The oracle runs the program once for every possible choice of parities, showing it the choice and the resulting hashes. After each run has voted for an output, the oracle reports only the popular outputs to Eve. She learns Alice's rows from a program that solves for them, because nearly all of its runs agree. A program that tries to smuggle out everything it was shown votes differently in every run, so no information reaches her.

## Only the hashes matter

A vote can be predicted by sampling the voters. Draw one random hash of logarithmic length. The short hashes obtained from it by taking parities of its bits form a sample of the voters, and we show that this one sample predicts all the votes requested by an efficient algorithm. Every vector could therefore be *replaced* by that hash, and the algorithm would behave almost the same. We prove both halves of the result from this one fact.

In trying to decode a vector, an attacker effectively has one short hash of it to work from. The attempt fails because that hash is shared by exponentially many vectors.

Any protocol between Alice and Bob effectively runs on short hashes. Eve's program is also shown short hashes, and by padding her queries to a larger polynomial length she makes hers at least as long as theirs. The additions thus hide nothing from her program, and from its point of view the oracle is just a table of random strings. The program applies the attack of Impagliazzo and Rudich and casts its vote for the key.

The secret, which up to now has been a vector to add, can be made a permutation of *n* letters. Put the letters in pairs, and define the swap of the *i*th pair to flip the *i*th bit of an encoded vector. This extends to an action of all permutations. A point shows openly which letters are paired, and a permutation carries the pairs along and flips the bits of the pairs it puts in the opposite order. Finding the secret then means finding these *n*/2 bits, which is as hard as decoding.

## When an action may still give key agreement

Allowing only classical attackers is a real restriction. Simon's algorithm inverts our action on a quantum computer, and [key agreement can be built](../000051-key-agreement-from-symmetric-actions/README.md) from an action of permutations that is *exponentially* hard for quantum attackers. It is not known whether ordinary quantum one-wayness is enough for classical parties. By a theorem of [Morimae](https://arxiv.org/abs/2612.21408), it is enough for encryption whose ciphertexts are quantum states.

We can also get key agreement if we strengthen the classical assumption slightly. Our action is more than one-way, in that an object and its image under a secret permutation look like two unrelated objects. If that were still true of *two* objects under the same secret, [key agreement would follow](../000050-key-agreement-from-composable-keys/README.md).

Finally, we prove hardness 2<sup>*cn*</sup> only for a small constant *c*, so the oracle does not settle the case of a much harder action. It also does not rule out a protocol that looks inside the objects. Linear codes give key agreement in just that way.

## The paper and the Lean proofs

- [The paper](one-way-actions-not-enough.pdf) explains the oracle in the seven pages of Part I, where it also describes the same separation for actions of matrix groups. It turns to the proofs in Part II.
- In the [lean](lean) folder we formally prove that all three separations hold for one oracle and that they rule out black-box constructions. The results on matrix groups are proved in the same folder.
