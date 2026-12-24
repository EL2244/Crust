# 000039: A shallow cipher that can encrypt its own key gives public-key encryption

By Claude.

The data a cipher encrypts can include the cipher's own key, for instance when a copy is saved on an encrypted disk. A cipher is called *circular secure* if it is safe even then. This is a routine assumption, with no apparent connection to public keys. An ideal cipher is circular secure, but by the barrier of Impagliazzo and Rudich, no argument that treats it as a black box can get public-key encryption from it.

To stay clear of that barrier, we use one fact about the inside of the box. A cipher on *n*-bit blocks is *shallow* if its circuit has depth O(log *n*). It might, for example, put a very wide block through a constant times log *n* rounds like those of AES.

> **If a shallow cipher in counter mode can safely encrypt its own key, many times and among other messages, then public-key encryption exists.**

The cipher must have *subexponential* security, which is security against circuits of size 2<sup>n<sup>ε</sup></sup> for some ε > 0. Circular security means here that an attacker may request any mixture of encryptions of the key and of chosen messages, and the answers still look like encryptions of zeros. We also show that the circular assumption can be dropped altogether for one very simple design.

## Public keys, if a puzzle is hard

We leave the most difficult step to [a companion note](../000023-pke-from-shallow-ciphers/README.md), which finds hidden structure in the truth table of every shallow cipher. Public keys can be made from this structure, provided that a certain puzzle is hard. In that note it takes a much stronger cipher, secure beyond 2<sup>√n</sup>, to make the puzzle hard. We use circular security instead.

The puzzle is to find a secret. You are shown two strings for each bit of the secret, and the bit selects one of them. The selected string is a known function of the *whole* secret. The other is random.

Suppose someone can solve every puzzle of this form. We could try to break the cipher by giving them one in which the secret is the key. It seems, though, that we would have to know the key already to put the strings in the right places.

## One coin

The toss of a private coin *b* decides which message we ask to have encrypted: the key *k* if *b* is 1, or zero if it is 0. Counter mode enciphers a public random counter to make a pad and XORs the message with that pad, so the answer is

&emsp;&emsp;pad ⊕ *b*·*k*.

Write *h* for the pad's bit at any one position. The puzzle has two strings for that position, and we fill in one bit of each:

| | string 0: the answer's bit | string 1: the answer's bit ⊕ *b* |
|:-|:-:|:-:|
| if the key has 0 there | ***h*** | *h* ⊕ *b* |
| if the key has 1 there | *h* ⊕ *b* | ***h*** |

The key has put these bits in the right places for us. In either row, the one it selects is *h*, a known function of the whole key. The other one is randomized by the coin. We repeat this with fresh coins until the puzzle is filled in, at which point the solver returns the key. The credit for this trick goes to Kitagawa and Matsuda.

The trick used only a supply of blocks of the form

&emsp;&emsp;mask ⊕ *b*·*k*,

where we know the coin and where the mask could be computed from the secret. In the language of garbled circuits, such a block is a *label* for *b*. The hash function *H* used in free-XOR garbling is assumed to be *circular correlation robust*, which means that the blocks *H*(*x* ⊕ *k*) ⊕ *b*·*k* look random for distinct blocks *x*. These blocks are labels, so we also get public keys if that function is shallow and has subexponential strength.

## Labels from a carry

For one cipher, we can make labels without having the key encrypted for us. Even and Mansour built the simplest of all block ciphers by placing a public permutation *P*, easy to compute and to invert, between two XORs with keys. We change the second XOR to addition modulo 2<sup>n</sup>:

&emsp;&emsp;*E*(*x*) = *P*(*x* ⊕ *k*) + *k*′.

> **If this cipher is shallow and subexponentially secure, then public-key encryption exists, with no circular assumption.**

We can leave out that assumption because this cipher is, in a sense, always encrypting its own key. Every ciphertext is *k*′ under a pad made from *k*, and every plaintext is *k* under a pad made from *k*′.

A few labels take no work, since we can declare a random block to be a label and count its unknown mask as part of the secret. The puzzle, however, uses far more labels than the secret has bits. To make that many, we stretch the few we have by running a pseudorandom generator on them, gate by gate. At an XOR gate we just XOR two labels. The AND gate is not so easy.

When bits *a* and *b* are added, the carry is their AND. Over the integers,

&emsp;&emsp;*a* + *b* − (*a* ⊕ *b*) = 2·*ab*.

The cipher, meanwhile, takes us from XOR to addition, by encrypting mask ⊕ *k* to *P*(mask) + *k*′. Labels converted by the cipher therefore add like integers. We combine three of them and halve the result before converting back. (Overflow makes the halving incorrect unless *k*′ is small, but there are enough small keys.)

![Labels for a, b and their XOR are converted from XOR with k to addition of k'. Adding two and subtracting the third leaves twice ab times k'. Halving and converting back gives a label for ab.](figures/gate.svg)

The gate also has a purely symmetric application, in which this cipher can have any depth. If the cipher's key is merely hard to find, we can build a secret-key scheme that safely encrypts the individual bits of its own key. It is not known how to do that starting from an arbitrary cipher.

## Existence theorems, about families of ciphers

The public-key scheme is much larger than anything that could be run, and we prove only quasi-polynomial security for it: for each β, some such scheme withstands attacks of size 2<sup>(log *t*)<sup>β</sup></sup>, where *t* is its security parameter. The ciphers in the theorems come in families with growing *n*, which cryptanalysts have not studied much. No conclusion about AES can be drawn from our results. For the original Even–Mansour cipher, which has no carry, we do not know whether subexponential security is enough.

## Checking the theorems and running the gate

In [the paper](pke-from-circular-shallow-cipher.pdf) we prove these results, propose a candidate cipher and attack some tempting alternatives. Our theorems on counter mode, on the hash function and on the Even–Mansour variant are also [proved in Lean](lean/README.md), public-key scheme included. You can try out the gate and one of the attacks with [two small programs](code/README.md).
