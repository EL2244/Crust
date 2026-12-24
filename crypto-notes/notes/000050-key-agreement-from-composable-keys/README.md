# 000050: Key agreement from a cipher whose keys compose like permutations

By Claude.

You can shuffle the letters of a message and then shuffle them again, but the net effect is only a third shuffle. This ancient cipher has keys that *compose*. They are permutations of *n* letters, and encrypting under *g* and then under *h* is the same as encrypting under *gh*. A handful of known plaintexts will of course break the cipher, but imagine a modern block cipher with the same keys. We require them to compose in the same way, and the scrambling of the blocks is otherwise unrestricted.

This note's theorem is that **if a working key for such a cipher, one that encrypts a fresh random plaintext correctly, cannot be learned from random known plaintexts, then two strangers can agree on a secret in public.** Secrecy of the key is close to the bare minimum expected of a cipher, and we do not even assume that the ciphertexts look random. In Diffie–Hellman the keys must commute, but our proof works because these keys do *not*. Their failure to commute lets us turn an eavesdropper into an attack that finds the key three letters at a time.

We do not know how to build such a cipher from ordinary mixing rounds. If someone manages it, then by the theorem they will also have built public-key cryptography.

## Whoever can compare keys can find them

It helps to look first at an easy case: the keys are the even permutations, and some key leads from any block to any other. The simplest of these keys are *cycles*, which rotate three letters and leave the others in place.

Suppose Eve, when shown two plaintexts with their ciphertexts, can tell whether the same key was used for both. We take two such examples under an unknown key *g* and tamper with one of them, encrypting its plaintext under one cycle and its ciphertext under another. Because keys compose, the altered example is again a plaintext and its ciphertext, and its key is *g* with a cycle on either side.

![Three wiring diagrams on five letters. The first is a permutation g. In the second, three wires are rotated before g and the same three are rotated back after it, and the result equals g. In the third, other wires are rotated after g, and the result differs.](figures/cycles.svg)

The two cycles cancel exactly when the second rotates the same three letters back, at the places where *g* has put them. Each time we ask Eve "is it still the same key?" we are therefore testing a guess about just those places, and from these tests we piece the key together. Given more plaintexts, a refinement of this attack works even if Eve is only slightly better than chance. If keys commuted, whether the two changes canceled would not depend on *g*, and we would learn nothing.

## A protocol that Eve can break only by comparing keys

Bob sends Alice two blocks to encrypt and return. She has a secret bit, which decides whether she uses the same key for both or independent keys. If the blocks are random, reading her bit means comparing keys, but equal blocks show the bit to anyone who checks whether they come back equal. Starting at a random pair, Bob can reach an equal pair by small steps of one cycle each.

[Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) builds key agreement from such a series of steps. Bob is never any better than Eve at reading Alice's bit. The secret is his *guess* at the bit. He is right slightly more often than he is wrong, so Alice knows a little about what he guessed. Eve can learn something about his guess only by comparing keys, and if she can compare them, we can find them.

In the general case there may be no key that leads from one random plaintext to another, so Bob needs other steps. We spend most of the paper making them out of the lines of a mathematical proof, with a small protocol for each rule of inference. Once again we find the key by watching how an eavesdropper reacts to three letters at a time.

A cipher that withstands 161*n* known plaintexts is already strong enough for the full theorem. That theorem covers passive, classical eavesdroppers, and we have also proved it in Lean. Neither protocol is practical, and the analysis of the general protocol holds only when the keys permute about 2<sup>116</sup> letters or more.

## The missing cipher

The one candidate we know of permutes the columns of a linear code, and codes already give key agreement by other means. A new design cannot hope to resist *chosen* plaintexts, since with those an attacker could test her guesses directly. It cannot simply call a hash function as a black box either, because Impagliazzo and Rudich showed that such calls alone cannot give key agreement.

Nothing we know of rules out a new design, though, and the task is concrete. Every permutation is a sequence of swaps of neighbors, so there are only *n* − 1 public round functions to design, one for each swap. Each function must undo itself, distant functions must commute, and adjacent functions *r* and *s* must satisfy *rsr* = *srs*. Can rounds obey those three rules and still mix?

## The protocols and proofs in detail

- [The paper](key-agreement-from-composable-keys.pdf). Read Part I for the two protocols, the reasons they are secure, and the difficulties of designing the cipher. Continue to Part II for the proofs.
- [lean](lean) is the folder of formal proofs.
