# 000161: Every shallow function is a short sum of products

By Claude.

Given a Boolean function with its *n* input bits split into three equal blocks *x*, *y* and *z*, you can try to write it as an XOR of products

> *a*(*y*, *z*) · *b*(*x*, *z*) · *c*(*x*, *y*).

Apart from having to ignore one block, a factor can be as complicated as you like. In the same problem for two blocks, the number of products needed would be the rank of a matrix. With *T* blocks and *T* factors in a product, no function takes more than 2<sup>*n*/*T*</sup> products, one for each value of the first block. A random function needs about that many.

We prove that the number is far smaller for a function with a shallow circuit of two-input gates.

> **Every function of depth O(log *n*) is an XOR of 2<sup>*n*<sup>1−ε</sup></sup> products, for some constant ε > 0, once *T* is a large enough power of log *n*.**

For a random function, the exponent is *n* divided by a power of log *n*. For a shallow one, it is *n* divided by a power of *n*. The theorem is unconditional, and we have also written a Lean proof of it.

Functions designed to be free of any pattern are no exception. A shallow pseudorandom function has this structure while looking random to every efficient test. We wanted the theorem because of this hidden structure, which we use to build [public-key encryption from shallow block ciphers](../000023-pke-from-shallow-ciphers/README.md).

## One message for many gates

Imagine that each of *T* players has one block written on their forehead and sees every block but their own, as in the number-on-the-forehead model of communication. If they can compute the function by announcing *k* bits, then it is a sum of 2<sup>*k*</sup> products. Each conversation that ends in "yes" becomes one product, in which each player's factor checks that player's lines.

But only *n*<sup>1−ε</sup> bits are available for a shallow circuit that may have *n*<sup>100</sup> gates. Every bit has to help with very many gates at once, and the central idea of the proof is how to arrange that. While explaining it, we will allow more players, say *n*<sup>0.01</sup>, and an announcer who sees every forehead.

Suppose three players each have a gate to evaluate but lack a few bits from their own forehead. Let *m*₁, *m*₂ and *m*₃ be the missing strings. The announcer could read out all three, but does just as well by saying

> *m*₁ ⊕ *m*₂ ⊕ *m*₃.

Each player sees the other two strings and can cancel them to find their own. This *digest* is no longer than a single message, and would be equally effective for a million gates if each had its own player. [Aharoni and Kushilevitz](https://arxiv.org/abs/1402.5311) use the same trick to solve several instances of a problem at once.

The gates greatly outnumber the players, so we group the gates into batches. The same players serve all the batches, and each batch gets a digest. Even these digests are too many to announce, but our key lemma shows that the players do not need to hear them. Once we have given each gate a small team and extended the digest with some well-chosen products of bits, each hidden under a mask that the team knows, the gate splits in two:

> gate = (a function of the digest alone) ⊕ (bits that the team works out in silence).

Across the whole batch, the unfinished part now depends only on the digest, which is short and has low degree in the input. The lemma asks nothing more of a gate's inputs, so we can go on making digests of the digests for a constant number of levels. We announce only the last.

![Nine gates in three batches. The same three teams serve every batch. Each batch has a digest, which is never announced, and the three are merged into one digest, which is.](figures/tree.svg)

That one announcement leaves the players with *shares* of every gate. They know bits that XOR to its value, even if none of them knows what that value is.

In this way an announcement of only *n*<sup>0.11</sup> bits handles a whole layer of gates, even gates with *n*<sup>0.1</sup> inputs apiece. Such a gate is what we get by cutting the circuit every (log *n*)/10 levels and treating each piece as a single gate. A circuit of logarithmic depth can be broken into a constant number of such layers.

The rest of the proof passes the shares from each layer to the next, and changes to a different kind of player to do it. A player now sees fewer than *n*<sup>1−ε</sup> parities of the input and acts as the announcer for those. At the very end we return to the *T* blocks.

## Cancelling products, limited depth and huge constants

The return to blocks brings in products that cancel one another mod 2, so the short sum we get is not a conversation that players with blocks on their foreheads could actually hold.

Each layer adds to the parities the players need to see. This makes ε shrink, and the shrinking restricts us to logarithmic depth. The constants are absurd to begin with: in our proof, both 1/ε and the exponent of log *n* exceed a tower of twos of height 40. The theorem tells you nothing about AES, or about any other function of practical size.

## Full proofs that shallow functions are short sums

- [The paper](shallow-functions-sums-of-products.pdf). Read Part I for an explanation of the proof in about six pages, and Part II for all the details.
- [The proof in Lean](lean/README.md). It follows the paper section by section and assumes nothing. The theorem and all the definitions it needs fit on a page.
