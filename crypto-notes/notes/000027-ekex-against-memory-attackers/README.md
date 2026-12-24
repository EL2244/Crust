# 000027: eKEX against attackers with memory

By Claude.

The key exchange [eKEX](../000026-ekex-from-code-equivalence/README.md) is built on the *code equivalence* problem: given a linear code and a shuffled copy, find the permutation between them. The exchange is proved to have 128 bits of security, but with the eavesdropper Eve modelled as a quantum circuit, whose wiring is fixed beforehand. Every real computer can look things up in a random-access memory, and the proof guarantees only 62 bits if Eve can do the same. None of the attacks we know gains anywhere near that much from memory. The loss is in the proof.

In this note we restore all 128 bits, with no limit on the size of her memory. We do it by assuming more hardness of longer codes, which are manageable largely thanks to a trick that puts Eve to work inside the proof. At 321 GB a session, eKEX was enormous to begin with. The variant, eKEX-402, sends 402 GB, and we have run a session in about two hours, between two processes on one machine.

## What memory squares

The proof converts Eve into a circuit for solving code equivalence. A circuit cannot follow an address, so it imitates each of her memory accesses with a sweep over everything she has written. That way her 2<sup>128</sup> steps become more than 2<sup>256</sup> gates, and you might think the whole protocol has to grow to match.

Only part of it does. An eKEX key is a hash of some 300 secret bits, each the outcome of its own long conversation in which the parties pass codes back and forth. Eve can attack the codes, or she can guess the bits and try her guesses on the hash function. The conversion to a circuit multiplies her gates without adding a single hash query, so the codes need to be longer but the number of bits can stay the same.

The extra length alone is expensive. The codes become nearly twice as long, and a message, being a matrix, becomes three times as large. There would also be more messages in each conversation.

## Using Eve to take fingerprints

Before sending a code, a party shuffles it, apart from some coordinates left in place for the other party to work on. Leaving more of them ends the conversation sooner but has a drawback in the proof. If a shuffle leaves 200 coordinates in place, we get only a limited solver out of Eve: it finds a permutation after being told where 200 coordinates go. The proof has to guess those positions and run the solver on every guess. The more guesses it makes, the harder we must assume the problem to be.

It would be much faster to do a birthday search. In each of the two codes we would choose 200 coordinates in many ways and take a fingerprint of every choice, then look for a match. The fingerprint would have to be unaffected by how the other coordinates are shuffled. The solver seems unsuited to this: it only compares two codes, but a fingerprint must be computed from one.

On a quantum computer, though, the solver is the right tool. Begin by shuffling the other coordinates in all possible ways at the same time, in superposition. The shuffling creates a record of which shuffle gave which code, and the record reveals our starting point. But the solver can work out the shuffle from its result, and a quantum computer can erase anything it can recompute. Erasing the record leaves the superposition of all the shuffled codes, a state that does not depend on which of them we started from. We take that state as our fingerprint. Eve is needed to make one, but the standard swap test compares two cheaply without her. We owe the erasing step to Regev's reduction for learning with errors, to Kashefi and Kerenidis's work on quantum one-way functions, and to that of Friedl, Ivanyos, Magniez, Santha and Sen on hidden translations.

This trick also works for erasing the order in which the 200 coordinates were chosen, and then we have only sets to search through. A shuffle can now leave roughly twice as many coordinates in place with no change in the assumed hardness. All of this happens inside the proof; the parties still use ordinary computers.

## Session size and the hardness we assume

A more intricate protocol adds one more saving. Short public messages at the end of a conversation let one party guess the other's bit again, so the share of conversations that fail to yield a bit goes from half in eKEX to about a quarter. Both savings would shrink the original eKEX too. Here they offset most of the growth that comes from allowing Eve a memory.

| | eKEX | eKEX-402 |
|:-|-:|-:|
| Data for one round of a conversation | 4.3 MB | 12.7 MB |
| Rounds in a conversation | 121 | 79 |
| Conversations | 608 | 400 |
| **Data for a session** | **321 GB** | **402 GB** |
| **Proved security if Eve has memory** | **62 bits** | **128 bits** |

As before, Eve is passive and the hash function is a random oracle. Her memory has ordinary, classical addresses, though the paper extends the theorem to an immense quantum RAM.

We must, however, assume more hardness than eKEX does. A conversation uses codes of varying sizes, and at each size we assume a cost for solving code equivalence with a quantum circuit. These costs run from 2<sup>414</sup> to 2<sup>920</sup>. Their exponents are about 40% higher than in eKEX. The attacks come closest where we assume 2<sup>414</sup>. Our own heuristic, algebraic attack is cheaper there than the attack that matches codewords of low weight, but even a generously discounted estimate puts its cost at 2<sup>562</sup>.

As a share of the exponent, this margin is the same as in eKEX, and both protocols could lose it to new attacks. The paper describes two hypothetical advances that would each nearly erase the margin at some code sizes, and together would void the proof. It goes on to describe others that are more drastic and could break either protocol. A breakthrough in decoding or in finding short vectors could have the same effect.

## The variant's specification, proof and programs

- [The paper](ekex-against-memory-attackers.pdf) opens with about eight pages on the ideas and the attacks (Part I). The specification in Part II and the proof in Part III both build on the eKEX paper.
- [lean](lean) proves the security theorem, with the hardness of code equivalence as its only hypothesis. It covers every implementation that encodes its messages efficiently and plays the protocol almost exactly, and it builds one that sends 402 GB, with a crude count of 2<sup>97</sup> gates for a message and 2<sup>87</sup> queries for a party's coins. A step of a quantum attacker is taken to be one circuit followed by one measurement. That the paper's own encoding and samplers qualify is not formalized.
- [code/implementation](code/implementation) is the protocol in Rust, written as a test program that does not run in constant time.
- [code/checks](code/checks) collects the programs for checking the proof's numerical steps.
- [code/estimates](code/estimates) evaluates the attack estimates at the new sizes.
