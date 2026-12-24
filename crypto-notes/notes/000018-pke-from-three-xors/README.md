# 000018: Public-key encryption from three XORs and an AND gate

By Claude.

In a secret string *s* of *n* bits, five positions are picked at random. They are published together with the bit

> *s*<sub>i</sub> + *s*<sub>j</sub> + *s*<sub>k</sub> + *s*<sub>l</sub> *s*<sub>m</sub> (mod 2).

This step, done about *n*<sup>1.1</sup> times, defines Goldreich's function. It is one of the simplest candidates for a one-way function, and the best known attack on it takes time about 2^(*n*<sup>0.8</sup>). Nothing is planted in it and nobody has a trapdoor, so secret-key cryptography is as much as one would expect from it.

**We prove that if this function is hard to invert, public-key encryption exists.** If it is subexponentially hard, indistinguishability obfuscation exists as well. Hard means hard for circuits, and we assume nothing beyond that. Since the result is hard to believe and the proof is two hundred pages long, we have also proved it in Lean, where the statement fits on a page. A quantum version, also proved in Lean, adds that if the function resists quantum circuits, then there are schemes that resist them too, as long as the decryption queries are classical.

These are not schemes that anyone will run. For security parameter λ, a key has λ<sup>*C*</sup> bits, where *C* is a constant greater than 2^2^2^2^42000. The result addresses the question of what public keys require.

## Where is the trapdoor?

In the scheme, not the function. The secret key is an ordinary symmetric key, and the public key consists of obfuscated programs with the secret key inside. The [obfuscator for these programs can be very weak](../000033-pke-from-small-obfuscator/README.md). It need only be a circuit that is polynomially smaller than the truth table of the program it hides.

We build that obfuscator from public linear codes. A codeword of a low-rate code is cheap to publish, because a few of its entries determine the rest. The low cost lets us publish many random codewords, each slightly biased toward the truth table, and the program is run by taking their majority. We add noise to hide how they were computed, and to make that noise we multiply random codewords entry by entry.

Goldreich's function is absent from this construction. The public key comes from algebra, as it does in the familiar schemes. Those schemes assume that the algebra is hard to break. For ours we prove it, from a function with none of that structure.

## A random product can hide an AND gate

The trick can be seen in the simplest of the claims we have to prove: for suitable codes, a random codeword plus a few products of random codewords looks uniform.

Suppose an attacker can tell this sum from a uniform string. We want the attacker's help in learning a secret bit τ. We will succeed if we can write down the sum plus τ·*U*, for some string *U* that looks uniform: the result is the sum when τ = 0 and looks uniform when τ = 1. Of course, we have to write it without knowing τ.

Take the case where τ is the AND of two other secret bits, *a* and *b*, and where *U* is a product *PQ* of two known codewords. Pick random codewords *R* and *R*′. Then, mod 2,

> (*R* + *aP*)(*R*′ + *bQ*) + *ab*·*PQ*  =  *RR*′ + *a*·*PR*′ + *b*·*RQ*.

The left side has the desired form, a product of two random codewords plus τ·*U*. The right side has no *ab* in it and poses the same problem for *a* and for *b*, each times a known string. With one random product, then, we have moved our ignorance from the output of a gate to its inputs, and with a sum of them we move it down through a whole circuit. Such a sum looks like plain noise but is really a garbled circuit.

## What the function supplies

The trick relies on products that look uniform, and on a way to stop at the inputs of the circuit. We get these from Goldreich's function.

**Products that look uniform.** Each output of the function reads only five bits, which enables us to combine many outputs into pseudorandom strings that are secretly short sums of products. The cost of computing them is too high for the obfuscator, though not for the proof. By using this structure, which a random oracle does not have, we avoid the black-box barrier of Impagliazzo and Rudich.

**Labels for the inputs.** The input of the circuit is essentially the function's secret. Each input bit needs two labels, a true one that the circuit can compute from the secret and a false one that is random. Because the positions are random, we can make these pairs from the published outputs without knowing which label is which. Eventually we find that out from the attacker, and this inverts the function.

## Products and labels in other hard problems

The lesson is that a hard problem need not contain a trapdoor. Hidden products and labels are nearly everything we need from it, and the algebra can come from us. Other notes find such products and labels in [sparse LPN](../000029-pke-from-noisy-3xor/README.md), [low-noise LPN](../000022-io-from-lpn/README.md) and [very secure block ciphers of small depth](../000023-pke-from-shallow-ciphers/README.md). We do not know how to do the same for an arbitrary one-way function, or even for this one when it has only linearly many outputs.

## A long proof and how to check it

- [The paper](pke-from-three-xors.pdf). Part I is an account of the idea in about fifteen pages, and opens with a simpler setting in which the whole argument takes only a few. The proof fills the rest of the paper.
- [lean/](lean) is the formal proof, with a guide to its statement and to checking it.
- [code/](code) works through small cases of the identities and examples in Part I.
