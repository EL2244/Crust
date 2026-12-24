# 000109: Random oracles and ideal ciphers are equivalent against quantum attackers

By Claude.

It is common to assume, for the sake of a security proof, that a hash function is a *random oracle* or that a block cipher is an *ideal cipher* (an independent random permutation for every key). Classically these are equally strong assumptions, because each object can be built from the other. But the classical proofs of this do not apply to a quantum attacker, who can make her queries in superposition. After building a random oracle from an ideal cipher in the quantum setting, Zhandry [asked](https://eprint.iacr.org/2021/288) whether one can go the other way.

One can do so with the same construction that is used classically, the Feistel network. A round of this network hashes one half of the block together with the key and the round number. It XORs the result into the other half and then swaps the halves. We prove that **thirteen Feistel rounds turn a random oracle into something as good as an ideal cipher, even against quantum attackers.**

## One lap around the cipher

"As good as" means *indifferentiable*. A proof of this property needs a *simulator*, which is given a true ideal cipher *E* and invents the hash function of each round to go with it. The attacker queries both, and she must come away believing that *E* is the Feistel network built from those functions.

She can put that belief to a test. She copies a random plaintext and pushes the copy through the thirteen rounds, overwriting it as she goes. Then she asks *E* for the encryption of the original and XORs the answer into her result. If she is dealing with a real Feistel network, the outcome is zero and she is back where she started.

![A cycle. Rounds 1 to 13 lead from the plaintext to the ciphertext, and the cipher E joins the ciphertext back to the plaintext.](figures/cycle.svg)

Next she runs this lap in one branch of a superposition and stays idle in the other. The two branches finish in the same state, so they should interfere, and she can check for that interference.

The simulator now faces opposing demands. It cannot produce the zero unless it remembers its answers and steers them toward the ciphertext returned by *E*. But if it is left with any trace of the lap, the interference is lost. This kind of conflict led Carstens, Ebrahimi, Tabia and Unruh to [argue](https://eprint.iacr.org/2018/257) that no simulator exists. Their argument concerns simulators that make no error at all, and ours makes a small one.

## Build the cycle, then take it down

Zhandry faced the same conflict for hash functions and invented [compressed oracles](https://eprint.iacr.org/2018/276) to resolve it. They are our starting point. A quantum simulator draws each random answer as a uniform superposition, which becomes entangled with the attacker's copy. She cannot restore the superposition by measuring that copy or discarding it. But if she *erases* it, with another query that XORs it away, the answer returns to uniform superposition. The simulator can test for that state and, on finding it, safely forget the answer too.

With the help of these tests, our simulator follows one rule:

> Store as little as will explain what the attacker has not erased, except that four rounds in a row must always be completed to a whole cycle that agrees with *E*.

Classical simulators complete cycles early to stay ahead of an attacker. Our simulator both completes them and takes them down again.

![The stored answers during the lap. After round 3, the first three rounds. From round 4 to round 9, the whole cycle. After round 10, only the last three rounds, next to E. After round 13, none.](figures/lap.svg)

As the attacker runs the lap, her queries erase the intermediate values. The plaintext and her working copy are the only two things she holds, and the stored answers must connect them. At round 4 the simulator asks *E* for the ciphertext and fills in the rest of the cycle. After round 10 a connection runs along the other side of the cycle, through *E* and only three rounds, so the simulator deletes the first ten. After round 13 the connection consists of just *E*, and the simulator's memory is empty.

The rule must never leave a choice, such as between a short connection on one side of the cycle and a short one on the other. Thirteen rounds make the cycle long enough for us to prove that no choice ever comes up. The simulator's memory thus depends only on what the attacker knows. How she came to know it makes no difference.

## Checking every other attack with linear algebra

We have looked at only one test, the lap, and have no hope of following the amplitudes through all the others. It helps that the simulator does just three things with its values: it XORs them, tests them for equality, and tests them for uniform superposition. Thanks to compressed oracles for permutations by [Carolan](https://eprint.iacr.org/2025/1734) and [Kim](https://eprint.iacr.org/2026/2135), *E* can be modeled in the same terms. A circuit composed of these operations can be run on paper. The values are written as formal variables, and "uniform" is read as "linearly independent of everything else".

We can check on paper that the simulator always matches the real Feistel network. To show that such a check can be trusted, we prove a general theorem: circuits that match on formal variables also match on quantum states, whatever the attacker computes. The error is of order √(*ab*)/2<sup>*n*/4</sup> for a circuit with *a* equality tests and *b* uniformity tests. The theorem makes no mention of ciphers.

## An asymptotic equivalence for single-stage games

We can now take a scheme that is quantum-secure with an ideal cipher and convert it into one that needs only a random oracle. Security here refers, as in the classical case, to the usual *single-stage* games. These have one attacker, who keeps her state and has done no precomputation on the oracle.

The result should be read asymptotically. For *n*-bit round functions, the bound stops being useful near 2<sup>*n*/14</sup> queries. At *n* = 128 that comes to only a few hundred, even if we ignore a large constant. So while the result settles how the models compare, it is no guide to choosing parameters. None of the attacks we know comes anywhere close to the bound. And the count of thirteen rounds reflects only the needs of our proof. When the attacker is classical, [six are enough](../000104-six-round-feistel-ideal-cipher/README.md).

## The proof, and code that traces the simulator's memory

- [The paper](quantum-feistel-ideal-cipher.pdf). See Part I for an explanation of the simulator, the linear algebra and the number thirteen. The proof comes in Part II, and an appendix adapts it to the Even–Mansour cipher with nine rounds.
- [lean](lean). The main results are proved in Lean with nothing assumed. They are the Feistel and Even–Mansour theorems with efficient simulators, the general theorem on checking circuits with formal variables, and the equivalence of the models. The formal proof uses Lean 4.34.1 and Mathlib. It follows the same plan, but replaces several of the paper's lemmas.
- [code](code). Run this short program to compute what the simulator stores after each round, as in the second picture.
