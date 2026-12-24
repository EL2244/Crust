# The Lean proof

If the secret of noisy 3-XOR is hard to find from n^(1+ε) equations at a constant noise rate, then there is public-key encryption secure against chosen ciphertexts. If it is subexponentially hard, then there is also indistinguishability obfuscation. The same holds with quantum circuits in the assumption and the conclusion.

    theorem main_theorem : MainTheorem
    theorem quantum_main_theorem : QuantumMainTheorem

The proof uses Lean 4.34.1 and Mathlib. It covers the running times of the schemes and the sizes of all reductions, and it assumes no result from the literature. The general construction and the step from extra gates to quantum circuits are imported from *Three XORs*, through the project of *Obfuscation from LPN Alone*.

**To know what is proved,** read [Statements.lean](NoisyXor/Statements.lean), which has the results of Sections 1 and 2 in about ninety lines. It uses the shared library's definitions of circuits, local functions, encryption, obfuscation and quantum attackers. The general theorems of Part II are in [ExactStatements.lean](NoisyXor/ExactStatements.lean), with [Definitions.lean](NoisyXor/Definitions.lean). Their hint problem takes the descriptions of circuits from *Three XORs* (`Description` and `Description.run`, a dozen lines of its `Paper/StatementsInFull.lean`). [Sanity.lean](NoisyXor/Sanity.lean) tests the definitions, with objects that meet them and objects that fail. For example, an attacker that tries all secrets finds the right one, and the conclusion implies one-way functions. Theorem 1.1 states its assumption as a hypothesis. The attacks of Section 4 show that this assumption fails at the rate 0, for ε > 1/2, and for sizes 2^(n^δ) with δ > 1 − 2ε; in these cases the theorem is empty.

**To see why it is true,** read [Generator/Tilting.lean](NoisyXor/Generator/Tilting.lean), which is the main idea in a hundred lines, and [Route.lean](NoisyXor/Route.lean), which is Figure 2.

| Paper | Lean, in the namespace `NoisyXor` | File |
|:-|:-|:-|
| Theorem 1.1, positions may repeat | `main_theorem`, `quantum_main_theorem` | Main |
| Theorem 1.1, repeated or distinct positions | `three_xor_in_both_models` | Main |
| Section 2, coins and dice at the rate 1/4 | `coins_remove_noise`, `dice_remove_noise` | Coins |
| Section 2, any other rate | `Bets.tosses_look_uniform`, `Die.teams_error_le` | Generator/Tilting, Die |
| Section 2, no noise at all; feeding back | `exists_noiseless_generator`; `WordGenerator.iterate` | Generator/Favorites; Feedback |
| Section 3, parities with one position in each block are the weakest assumption | `parities_are_weakest` | Main |
| Theorem 5.1 | `any_predicate` | Main |
| Corollary 5.2 | `from_one_wayness`, `from_noisy_outputs` | Main |
| Theorem 5.7 | `from_noisy_generators` | Main |
| Proposition 5.9, from *Three XORs* | `constructionWorks_classical` | ThreeXors/Construction |
| Lemmas 6.1, 6.2, 6.4 | `Die.teams_error_le`, `Bets.applyOnce_looks_uniform`, `matrices_of_generator` | Generator |
| Lemma 7.2 | `NoisyMatrix.Secure.weakPrf` | Shallow |
| Proposition 8.1 | `hypothesis_of_generator`, from `pads_of_matrices` and `shallow_of_matrices` | Route, Pads, Shallow |
| Lemma 8.5, Proposition 8.6, Lemma 8.7, the rounds | in `Pads`: `Splitting.splits_of_fewOnes`, `pads_of_three_parts`, `identities_exist`, `HasThreeParts.round` | Pads |
| Lemmas 9.4 to 9.7 | in `Parities`: `sums_look_uniform`, `Makes.block`, `exists_intervals`, `not_hard_of_list` | Parities |
| Proposition 9.3 | `predicate_gives_parities` | Main, Parities |
| Proposition 10.3 | `parities_give_generator_and_hint` | Main, Circular |
| Proposition 11.2 | `any_predicate_any_attackers`, and the attackers `V` in 5.2 and 5.7 | Main |

## Where Lean and the paper differ

**Lean says more** in three respects. Probabilities and noise rates are any real numbers. In Theorem 5.7 the local map may have any distribution, whether or not it can be sampled. And that theorem holds with e = 1, for classical and quantum attackers alike, because the sum of two copies of a generator has about the square of its advantage (Generator/TwoCopies).

**Lean says less** in these.
- The conclusions are the main ones of *Three XORs*, as Section 5.1 lists them. The scheme encrypts one bit, and the extension to longer messages is not formalized. Keys may have any polynomial length, so security at size 2^t is subexponential security. The obfuscators of *Three XORs* for short inputs, with a common random string, or given by circuits are not restated. The obfuscator's error is bounded for each circuit, where the paper bounds it for all circuits at once.
- Proposition 11.2 is stated for quantum circuits over a finite gate set, with classical or quantum advice, and not for every class of adversaries. A size counts gates, queries and ancillas together, whereas the paper bounds each of them. The schemes may depend on the gate set and on the kind of advice.
- Lemma 6.4 and Propositions 8.1, 9.3 and 10.3 are asymptotic and do not name their constants.
- The estimate of the scheme's size (Remark 11.1), the aside on majorities at the start of Section 2, and the known attacks of Section 4 are not formalized.

**The route** is the paper's, with other constants. The reductions are proved once, for circuits with arbitrary extra gates, where the paper argues by inspection. Sections 9 and 10 take some shortcuts, which their files explain; Lemma 10.2 appears only as a variant. Proposition 8.6 rests on inner lemmas of *Three XORs*, which are about ordinary circuits. As in that paper's project, [a command](../../000018-pke-from-three-xors/lean/ThreeXors/Quantum/ExtraGates/Lift.lean) copies the proof with the extra gates as a parameter. The kernel checks the copy, so the command does not have to be trusted.

To check these proofs, run `python3 check.py pke-from-noisy-3xor` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
