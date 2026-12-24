# 000038: Public-key encryption from key recovery for an ordinary cipher

By Claude.

At a minimum, the key of a block cipher should be hard to find. Public-key encryption has seemed to need much more, such as a group, a lattice or a code. For one quite ordinary family of ciphers, this note shows that the minimum is enough.

These ciphers act on a block of *n* bits, and their rounds resemble AES rounds. A round shuffles the words, applies a typical small S-box to each, mixes them a few at a time with an MDS matrix, and adds the key and a round constant. The shuffle and the constants are drawn at random and published, with nothing planted in them. The number of rounds is a constant times log *n*, at least twice as many as full diffusion takes. The S-box and the matrix must meet a condition that appears to be mild for words of four bits or more.

> **If finding the key from chosen plaintexts takes circuits of size 2<sup>n<sup>0.51</sup></sup>, then public-key encryption exists.**

We are only claiming existence. We reuse the [Three XORs](../000018-pke-from-three-xors/README.md) scheme, which takes polynomial time but is much too big to run, and its inner workings won't come up. This note adds an attack that finds the cipher's key if that scheme is insecure. It is a fault attack, but the fault is imaginary.

## An imaginary fault

Let's first see what the attacker would do if it could tamper with the round constants. It wants to test a guess *b* for some bit *V* inside the cipher. Through the plaintext, it XORs *b* into *V* and sets a second wire to 0. We suppose for now that the two meet in an AND gate. The attacker alters one round constant to flip the second wire, and a later one to flip it back.

![A wire that holds 0 is flipped before an AND gate and flipped back after it. The gate's other input is V + b, which is therefore added to a third wire.](figures/fault.svg)

On a right guess, *V* + *b* is 0 and this fault leaves no trace. A wrong guess shows up as a change in the ciphertext. So the attacker finds out *V* when it compares the faulty ciphertext with the fault-free one, and enough such bits reveal the key.

A third input to the gate, set by the plaintext, works as a switch for the fault. More gates can turn the fault on for some plaintexts and off for others, in any pattern that a small formula describes. The bulk of [the paper](pke-from-spn-key-recovery.pdf) explains how to build all this from the S-boxes the cipher really has.

Our attacker cannot tamper with anything. It can still *pretend that someone has*. Random constants are no less random with a few bits flipped, so the attacker picks a fault and undoes it on paper. It declares that the result is the intended cipher and the real one is a faulty copy. Everything is distributed exactly as if that were true. The search-to-decision reductions of Impagliazzo and Naor, Regev and Applebaum alter public randomness in a similar way.

But nobody holds the intended cipher, so every ciphertext the attacker sees comes from the faulty copy. With nothing to compare against, how is it to tell whether the fault left a trace?

## Noticing the fault

Suppose that the public-key scheme is insecure. A [companion note](../000023-pke-from-shallow-ciphers/README.md) shows that this would give us one of two general-purpose algorithms, and the attack can be completed with either.

**The first algorithm predicts a random entry of a function's table of values** from all the others, for any function of small depth, our cipher included (as a function of part of the plaintext). To use it, the attacker switches the fault on at just that entry. All the others are fault-free, and from them the algorithm predicts the fault-free value of the last one. The attacker finally has something to compare against.

**The second algorithm sorts signal from noise.** It takes one string for every guess at every bit of a secret. If the strings for right guesses are a known function of the whole secret and the others are random, it finds the secret. The way to use this algorithm is to switch the fault on and off pseudorandomly. Right guesses never show the fault, and their ciphertexts are a known function of the key. The noise comes from wrong guesses, where the fault shows unpredictably.

Either algorithm leads the attacker to the key. The argument works on individual gates inside the cipher, and that exempts it from the black-box barrier of Impagliazzo and Rudich.

The round constants are not the only public randomness in which a fault can be imagined. The paper's second theorem puts it in a large random matrix that is used once, at the end of the first round, and allows any later rounds that have logarithmic depth and are easy to invert with the key.

## How much we assume about the cipher, and how much we get

We assumed that the key costs 2<sup>n<sup>0.51</sup></sup> to find, but we could have taken any exponent above 1/2. From a smaller one the scheme is proved secure only at infinitely many key sizes (the second theorem does not have this limit). A key counts as found if it encrypts all but a fraction 1/*n* of the plaintexts correctly, and the assumption has to hold for a quarter of the shuffles and constants. We prove quasi-polynomial security against classical attackers.

The security of AES itself implies nothing here, since our assumption is about a growing family. Little cryptanalysis has been done on the assumption. We estimate that it fails below about 2.5 times the rounds of full diffusion. We conjecture that it holds for 8 log₂ *n* rounds, three times the reach of the differential attacks we have estimated.

## Proofs, an S-box test and attacks on small instances

- [The paper](pke-from-spn-key-recovery.pdf) spends about ten pages explaining the imaginary fault and the attacks (Part I), then proves the results (Part II).
- [lean/](lean) proves both theorems in full, from the assumption all the way to the scheme.
- [code/](code) tests whether an S-box and an MDS matrix suit the proof. Nearly all our random samples on 4 to 8 bits passed. The code also breaks small instances with too few rounds.
