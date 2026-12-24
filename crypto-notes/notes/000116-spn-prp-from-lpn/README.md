# 000116: A substitution-permutation network with a security proof from LPN

By Claude.

In the textbook recipe, a block cipher works in three steps: XOR a fresh random key into the block, pass each group of a few bits through a small table called the S-box, and rearrange the bits. The steps are then repeated, with only the key changing.

People trust ciphers built this way because attacks on them have failed. There seems to be no hard mathematical problem inside them to base their security on. Lacking such a problem, proofs have had to settle for ruling out particular kinds of attack, for an idealized random S-box, or for an attacker who sees less data than there is key.

The cipher in this note follows the recipe exactly and comes with a proof from a standard problem, learning parity with noise (LPN). Its S-box has four bits and a single gate:

> (a, b, c, d) → (a, b, c ⊕ ab, d)

**If LPN is hard at a low noise rate, no efficient classical attacker can distinguish this cipher from a random permutation,** even by choosing both plaintexts and ciphertexts, and even with many more queries than there are key bits. Both the assumption and the conclusion are about circuits of polynomial size.

Ding, Jain and Komargodski (STOC 2025, TCC 2026) showed that pseudorandom functions whose rounds have these three steps can be built from LPN and its variants. A block cipher must be a permutation, and those functions are not.

The rearrangement of the bits is designed for the proof, so the result has no implications for AES or any other cipher in use. As for this one, it could never be run. Its size is polynomial, but the constants are so large that a block would not fit in the observable universe. Still, it shows that the recipe itself does not make a proof impossible.

## The round keys get in the way

AND and XOR can compute anything, and the wiring is up to us. Can we just wire up some cipher that already has a proof?

We could make that work if we were also free to choose the round keys and set most of their bits to zero. As it is, random keys negate every wire at random before every gate. Three times out of four, a gate does something we did not ask for. We cannot even erase a temporary value by computing it again. Our computation needs to tolerate all of this.

## Shuffle and cut

Two things survive the negations. One is a random permutation, the very thing these gates make anyway. Read four wires as the position of a card in a deck of sixteen. Enough gates on those wires **shuffle** the deck.

The other is the inner product, mod 2, of two random vectors. Each coordinate is handled by one gate, and a random vector is just as random with some of its coordinates negated. XOR the inner product into the top wire of the four. An inner product of 1 makes the two halves of the deck change places: it **cuts** the deck.

![Four wires pass through a row of shuffles. Between one shuffle and the next, an inner product is XORed into the top wire, and cuts the deck if it is 1.](figures/deck.svg)

We put a deck through many new random shuffles. After each one, the inner product of a secret vector with a new random vector decides whether to cut. If LPN is hard at a low noise rate, the final order looks like an unrelated shuffle, deck after deck, even with all the shuffles and all the random vectors in full view.

## Where did the noise go?

The LPN assumption is that inner products with a secret vector look like coin tosses, provided a few of them are flipped at random. Linear algebra finds the secret if those errors are left out. But our cuts have no errors.

Say someone can distinguish our decks from random ones, and we want their help in breaking LPN. We need to show them correctly ordered decks, with only noisy inner products to work from. We will get a few cuts wrong without knowing which, and even one wrong cut throws off the order.

We do not need to see an error to copy it, though. The sum of two noisy inner products is another one, carrying both errors. We can take advantage of this to make a cut go wrong whenever some other cut does. In a sum of several noisy inner products, the errors add up to a parity check of an error-correcting code, and a few such checks locate the errors. The checks are hidden from us, but the deck can read them.

![A long row of cuts. One is wrong. Its error is copied to a few scattered later cuts, which together undo it.](figures/repair.svg)

A sequence of shuffles, with cuts switched on and off by bits, is a computer, as we know from Barrington's theorem. What is more, a long random sequence contains any short program, if we pick the right cuts to switch. The program we choose is a decoder, which reads the checks and undoes the effect of the errors. The deck ends in the order we predicted, and we never learn where the errors were.

This decoder appears nowhere outside the proof. It can repair only a few errors, so the noise must be low. For secrets of N bits, the rate is 1/(log N)<sup>C</sup> with a very large constant C. It is an open question whether a constant rate is enough.

## Wiring the decks into a cipher

Other decks generate the vectors. Each half of the input drives a smaller circuit of the same design. On every run of that circuit under new round keys, the top wire of its deck yields one more random-looking bit. One of these two streams becomes the secret vectors, and the other becomes the random ones. The outcome of this recursion is a pseudorandom function, which a Feistel network makes into a cipher.

The recipe also demands the same wiring in every round. To that end, we lay the gates out in a row, one to an S-box, and have each round move the data one step past them, as on a conveyor belt. An n-bit block needs no more than n² rounds.

You can follow all this with pictures in [the paper](spn-prp-from-lpn.pdf), which works through a decoder on five cards before moving on to the complete proof. The theorem is also [proved in Lean](lean/README.md), with LPN as the only hypothesis. The wiring there follows the same design and differs in its details.
