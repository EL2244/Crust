# 000094: The sponge is a random oracle up to the quantum collision attack

By Claude.

Post-quantum schemes usually have a random oracle in their security proofs and SHA-3 or SHAKE in their implementations. These functions are *sponges*. A sponge alternates between adding a block of the message into the outer part of its state and stirring the state with a public permutation. The other *c* bits form the *inner part* and are kept away from both the message and the output.

![A sponge hashing two blocks. The block m₁ is added to the starting state, and the permutation gives the state s₁. The block m₂ is added, and the permutation gives s₂. The hash is the outer part of s₂.](figures/sponge.svg)

A sponge differs from a random oracle in having workings that an attacker can run for herself. A quantum attacker can run them in superposition. In about 2<sup>c/3</sup> calls to the permutation she can find two messages that lead to the same inner part, then use them to make any number of hash collisions.

We prove that a sponge whose permutation is random cannot be told from a random oracle any sooner. It is *indifferentiable* from one: an attacker's advantage after *q* calls, counting those inside her hash queries, is at most about 15√(q³/2<sup>c</sup>).

[Kim](https://eprint.iacr.org/2026/2135), and [Carolan and Majenz](https://arxiv.org/abs/2609.28469), recently proved tight bounds for two particular attacks, finding collisions and preimages, when the output is one block. But a security proof can lean on any property of a random oracle. At that level of generality the [earlier bound](https://eprint.iacr.org/2025/731), by Alagic, Carolan, Majenz and Tokat, was good for 2<sup>c/9</sup> calls at best.

| Calls needed to tell it from a random oracle | *c* | Bound of Alagic et al., at best | Our bound | The attack |
|:-|-:|-:|-:|-:|
| The sponge of SHAKE128 | 256 | 2<sup>28</sup> | **2<sup>82</sup>** | 2<sup>85</sup> |
| The sponge of SHA3-256 and SHAKE256 | 512 | 2<sup>57</sup> | **2<sup>167</sup>** | 2<sup>171</sup> |

Our figures are for advantage 1/2; the others ignore constant factors. Finding one collision in a short output is less work, but a random oracle is open to the same attack.

## The simulator has to forget

A proof of indifferentiability swaps the sponge for a true random oracle and brings in a *simulator* to fake a matching permutation. The attacker must not notice the change. A classical simulator keeps a log of her calls. When they link up into a message, it asks the oracle for the hash of that message and puts it in its answer.

A quantum attacker can detect the log with a test that uses two ways of hashing a message m₁m₂. The direct way is to ask for the hash. The longer way is to compute it from the permutation, passing through the intermediate state s₁, and then erase everything but the hash. The two ways have the same outcome on a real sponge, so they interfere if she takes both in superposition. By showing which way she went, a log would destroy the interference. The simulator passes the test only if it remembers s₁ while she holds it and forgets it when she erases it.

[Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* is a database with the ability to forget. It keeps each output in superposition, and an entry disappears when nothing else depends on its value. [Carolan](https://eprint.iacr.org/2025/1734)'s extension to permutations equips the real permutation with the same sort of database. We want the real world's database to match the simulated world's.

## Write each state down once

They do not match entry by entry, for a reason [Guo and Guo](https://eprint.iacr.org/2026/1347) noticed in Merkle–Damgård hashing. By the time the attacker has computed the hash and erased the rest, the simulated world is down to a single entry, the oracle's value at m₁m₂. The real permutation still has two:

| Input | Output |
|:-|:-|
| start ⊕ m₁ | **s₁** |
| **s₁** ⊕ m₂ | s₂ |

The first entry cannot be forgotten, because the second still depends on s₁.

Our way around this is to file each state under the message that leads to it:

| Message | State |
|:-|:-|
| m₁ | **s₁** |
| m₁m₂ | s₂ |

The new table records the same information with s₁ written once. Now that no other entry depends on this state, it stays while the attacker holds it and disappears when she erases it. The inner part of s₂ follows the same rule, leaving just the hash.

Even better, a table from messages to random values is the very definition of a random oracle. **Filed by message, the real world's database is already the simulated world's database.** The outer parts are the random oracle, and the inner parts are the simulator's memory.

From this we can see how the simulator should work. Given a state, it searches its memory for the inner part. The place where that part is stored identifies the entire message so far, even if the earlier states have been forgotten. The simulator answers with the state one block further on. Inverse calls are similar. Calls that do not belong to any message are answered at random.

Accidental matches between inner parts are the remaining source of error. A call has probability about q/2<sup>c</sup> of causing one when *q* states are on file. Expressed as an amplitude, this is √(q/2<sup>c</sup>). The sum of these amplitudes over *q* calls is our bound, √(q³/2<sup>c</sup>).

## Security of a scheme run with the sponge

Proofs with a quantum random oracle now transfer to the sponge for the usual security games, in which a single attacker has no prior knowledge of the permutation. The smallest *c* sets the bound for a scheme that uses several functions of the SHA-3 family. We still treat the permutation as ideal, so none of this is a claim about the particular one in SHA-3.

The transfer involves a loss if the proof also makes a computational assumption. The reduction has to run the simulator, whose time is quadratic in the number of calls. At that speed, an assumption that holds against 2<sup>128</sup> gates yields a proof for well under 2<sup>64</sup> calls, and no increase in *c* can change that.

## Proofs and checks of the sponge bound

- [The paper](sponge-quantum-indifferentiable.pdf) opens with seven pages (Part I) on how filing by message allows a state to be forgotten. The proofs follow in Part II, including those for prefix-free and chopped Merkle–Damgård over a random function, which have the same bound, with *c* the length of the chaining value or the number of bits chopped off respectively.
- The theorem is proved in [lean](lean) with the same constant, along with the matching attack, the extensions to the SHA-3 family and to Merkle–Damgård, the transfer of security proofs, and the simulator's gate count. The proofs use Lean 4.34.1 and Mathlib, and the README there says what to read.
- Run the script in [code](code) to check the paper's numerical constants.
