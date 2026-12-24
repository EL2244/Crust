# 000042: Public-key encryption from the mod-2/mod-3 function

By Claude.

The "[crypto dark matter](https://eprint.iacr.org/2018/1218)" function *F* multiplies an *n*-bit input by a secret matrix (the key) mod 2, and then counts the ones in the result mod 3. It is one of the simplest symmetric primitives ever proposed. Its designers, Boneh, Ishai, Passelègue, Sahai and Wu, conjecture that its values on *random* inputs look random, even to a circuit of exponential size that is shown exponentially many of them.

**We take their conjecture as a hypothesis and prove that public-key encryption exists.** The function has no trapdoor, and we assume nothing else. Oddly, the proof depends on a weakness the designers themselves pointed out: the function is easy to break if you can *choose* the inputs.

## The missing piece is circular security

We take the scheme from our note [Three XORs](../000018-pke-from-three-xors/README.md). It builds its own weak obfuscator and outputs an obfuscated program as the public key. We bring in *F* only to prove security, and that proof has two prerequisites. One is a [hidden structure](../000161-shallow-functions-sums-of-products/README.md) that turns out to be common to all circuits of low depth, *F* among them: each value is secretly a short sum of products of lookups, in tables that depend only on the key, at short pointers that depend only on the input. A random oracle is not such a circuit, and this difference gets us past the black-box barrier of Impagliazzo and Rudich.

The other is a key that can safely be encrypted under itself. To show that this is safe for *F*, we put the ciphertext together from random examples (*x*, *F*(*x*)), which an attacker has anyway. It sounds impossible to do that when we know neither the message nor the key to encrypt it with, but we can learn how from the chosen-input attack.

## The chosen-input attack

*F* is a sum mod 3, with one term for each row of the key. Pick two directions *a* and *b* for the sides of a square, then go around it, adding the values of the function with alternating signs:

> *F*(*x*) − *F*(*x* ⊕ *a*) + *F*(*x* ⊕ *a* ⊕ *b*) − *F*(*x* ⊕ *b*).

Any row that is orthogonal to either direction cancels out. Further directions extend the square to a cube and cancel more rows. If every row cancels, the sum is zero wherever we put the cube.

This raises a yes-or-no question about each choice of directions: is the sum always zero? A well-chosen list of the answers is as good as the key, and an attacker who chooses inputs can read them straight off. We cannot do the same, because random inputs contain no large cubes. Then again, we don't need to learn the answers, only to encrypt them.

## Encrypting an answer that we don't know

Our ciphertext will contain a string for the key holder to predict. She can get it right if the answer is yes, and otherwise the string is pure noise to her. She decrypts by checking her prediction.

We never have a whole cube, but every example is *one corner* of a cube. A square will illustrate how to use this. Given an example, decide at random which corner it is to be. Publish the four points, but keep the corner and the value to yourself.

![We know the value at one corner of a public square. Someone with the key knows the values at all four corners, but not which one is ours.](figures/corner.svg)

Suppose the key holder wants to know whether our value is 0. She can compute all four values but does not know which is ours. How unsure she is depends on how many of them are 0. That number depends on the answer we are encrypting, because if the sum is always zero, three zeros force a fourth. For values that are otherwise random, her average uncertainty works out to

> **0.685 bits if the answer is yes, and 0.697 bits if it is no.**

We know no more about the answer than when we started, but we are holding a bit whose entropy, to her, depends on it.

The difference becomes sharp when we apply coding theory. Repeat with many examples and publish 0.69 parity checks for each of our bits. If the answer is yes, she can recover the bits from these checks, so she can predict a hash of them. If it is no, some entropy is left over, and the hash is noise to her. This hash will be the string in our ciphertext.

When the cubes have about √*n* corners, the list has 2^O(√*n*) answers and each needs 2^O(√*n*) examples, so the procedure is cheap enough to repeat for every answer on the attacker's list. Doing so encrypts the key under itself and fills in the only missing piece of the proof.

## An impractical scheme whose proof needs the attack

The scheme is there to prove existence and will never be run. Its proved security is barely more than polynomial, and the smallest public key has more than 2^2^2^2^42000 bits.

Our proof needs *F* to withstand 2^(*n*<sup>*s*</sup>) steps and examples, for some *s* just below 1. Every attack on random inputs that we know is slower than that. The chosen-input attack is essential to the proof as well. The designers propose a repaired version of *F* that should resist chosen inputs, and we do not know how to get public-key encryption from that version when its key is a random matrix.

## The full argument and a result for shorter keys

[The paper](pke-from-mod2-mod3-prf.pdf) is divided between the idea, in Part I, and the proofs, in Part II. It also shows that public-key encryption can be built from any nearly exponentially secure function of low depth that, unlike *F*, has a key no longer than its input. Both results are also [proved in Lean](lean/README.md), from the function all the way to the scheme.
