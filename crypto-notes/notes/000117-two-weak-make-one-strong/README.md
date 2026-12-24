# 000117: Two weak make one strong, against quantum queries

By Claude.

If a cipher swaps 0 with some other block, then encrypting 0 twice returns 0. This flaw is immediately obvious to an attacker who can feed an answer back in. But in an otherwise random cipher, an attacker who must submit all her plaintexts together, *non-adaptively*, will almost never notice it.

Maurer and Pietrzak showed that a single repair works for all such flaws. You choose two independent ciphers that look random to non-adaptive attackers, then encrypt with one and decrypt with the other. This *cascade* looks random even to an adaptive attacker who may also ask for decryptions. Their proof follows the list of her queries, but that list does not exist when a quantum attacker queries a superposition of all plaintexts.

We replace the list with a symmetry to show that the repair still works. **If *Q* non-adaptive quantum encryption queries tell each cipher from random with advantage at most ε, then *Q* adaptive queries, in both directions, have advantage at most 9*Q*√ε against the cascade.** All these queries are *in place*: they overwrite a plaintext with its ciphertext and leave no copy behind.

## Non-adaptivity is a symmetry

We need to recognise a non-adaptive attacker without watching her queries. We let her finish making them, and then we change the cipher by relabelling its outputs. If she was non-adaptive, her state is easy to bring up to date: we relabel the answers she holds. The update fails for an attacker who fed an answer back in, because the relabelled answer would have led her to a different question.

As a test of non-adaptivity, this is exact: if her state after *Q* queries can be brought up to date for every relabelling, without consulting the cipher, then *Q* non-adaptive queries could have produced it.

Inside the cascade, a cipher A encrypts *x* and a cipher B decrypts the result. The answer is *y* exactly when A(*x*) = B(*y*). The attacker never sees this middle value, so from the outside it makes no difference if we apply the same relabelling to the outputs of both ciphers.

![The cascade maps x to y when A(x) and B(y) are the same middle value. Applying one relabelling h to the outputs of both A and B changes the middle value, but x still goes to y.](figures/middle.svg)

This symmetry becomes useful if we temporarily pretend that A is perfectly random, so that a relabelled A is as likely as the original. Count A's table as part of the attacker's state. When B's outputs are relabelled, a matching relabelling of A's outputs brings that state up to date. She passes the test! Her queries to the cascade may be fully adaptive, but she is non-adaptive as far as B is concerned. So B would look random even if she could stop the attack and open up A.

Of course, neither cipher is perfect, but the same symmetry protects both. In the proof we pretend that A is perfect during evaluations of B, and that B is perfect during evaluations of A. The bound follows because we switch between these two views twice in every query, and each switch costs about √ε. Relabelling also makes sense in other groups. It leads to the paper's versions for random functions, whose XOR resists adaptive standard queries, and for random unitaries *U*₁, *U*₂, whose cascade *U*₁<sup>†</sup>*U*₂ resists adaptive queries if each factor resists controlled queries to itself and to its complex conjugate.

## The theorem's conditions on the two ciphers

- The ciphers must resist attackers who have unlimited computing power and are restricted only in their number of queries. The classical theorem has the same condition.
- ε must be much smaller than 1/*Q*². Our factor *Q* is absent from the classical bound of 2ε, and we do not know whether it is necessary.
- The ciphers must resist in-place queries, even if the cascade is only meant to resist *standard* quantum queries, which keep the plaintext and XOR the ciphertext into a second register. The paper exhibits two ciphers that resist non-adaptive standard encryption queries but have an easily broken cascade. The example does not settle the case of ciphers that resist standard queries in both directions.

## Composition also shrinks large advantages

A cipher is weak in a different sense if efficient attackers can tell it from random, but only with advantage ε, possibly as large as 0.99. This weakness also has a classical repair: compose *m* independently keyed copies and XOR in a secret key at each end. The advantage shrinks to essentially ε<sup>*m*</sup> when the blocks are large.

By a separate argument, we prove the same bound for adaptive quantum attackers, where ε now refers to their best advantage against one copy. As in the classical proof, an attacker on the product yields an attacker on one copy, which repeats the attack to estimate how much its oracle helps. Quantum queries allow this because the oracle keeps no state. The step needs the attacker to succeed about equally often against almost all uniformly random oracles, and for unitaries this follows from concentration of measure. Applied to keyed unitaries, the argument involves no extra keys. It shows that **even very weak pseudorandom unitaries can be strengthened to full ones.** Applied to ciphers, with standard queries, it also draws on the Aaronson–Ambainis conjecture, proved by [Turturean](https://arxiv.org/abs/2611.09773) and in [a companion note](../000140-aaronson-ambainis-proof/README.md).

[The paper](two-weak-make-one-strong.pdf) consists of Part I, on adaptive security, and Part II, on large advantages. In each, an explanation of the argument comes before the proof. Our theorems in both parts have been checked in [Lean](lean).
