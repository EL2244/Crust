# One more round makes Luby–Rackoff and Even–Mansour quantum-secure, in Lean

Two Even–Mansour rounds and five Feistel rounds withstand about 2^(n/3) quantum queries in both directions, and four Feistel rounds withstand about 2^(n/5) forward queries. With one round fewer, Simon's algorithm breaks each cipher with O(n) queries. All this is proved here, with the paper's constants and its three corollaries.

The project uses Lean 4.34.1 and Mathlib, and no result is taken on trust. The two published theorems that the proofs use, Kim's embedding of a random permutation (Lemmas 8.4 and 8.6) and Zhandry's switching lemma, are proved in `Shared.Quantum.Permutation` and `Shared.Quantum.Switching`.

## What to read

To trust the theorems, read [Definitions](QuantumLubyRackoff/Definitions.lean) and [Statements](QuantumLubyRackoff/Statements.lean), which have about a hundred lines each. They take distributions from `Shared.Probability.Definitions`, and states, measurements and query algorithms from `States`, `Mixed` and `Queries` in `Shared.Quantum.Definitions`. The attacker has complex amplitudes and a finite workspace of any size.

| Paper | Statement |
|-|-|
| Theorem 1.1 | `TwoRounds`, `TwoRoundsGivenKey` |
| Theorem 1.2 | `FiveRounds` |
| Remark 11.9: the outer functions may be revealed | `FiveRoundsGivenOuterRounds` |
| Theorem 1.3 | `FourRounds`, `FourRoundsAgainstFunction` |
| Corollary 13.2 | `FiveRoundsLimitedIndependence`, `FourRoundsLimitedIndependence` |
| Corollary 13.3 | `FiveRoundsSurrounded`, `FiveOrMoreRounds` |
| The known attacks of Sections 2 and 4.1 | `OneRoundBroken`, `ThreeRoundsBroken`, `FourRoundsBroken` |

Corollary 13.1 counts gates as well as queries, so it has [its own statements](QuantumLubyRackoff/Pseudorandom/Statements.lean). These also use quantum circuits (`Circuits` and `Efficient` in `Shared.Quantum.Definitions`), Boolean circuits and polynomial time (`Bits`, `Encoding`, `TuringMachine` and `PolyTime` in `Shared.Complexity.Definitions`), and the usual notions of cryptography (`Attackers`, `Algorithms` and `Levels` in `Shared.Cryptography.Definitions`).

| Paper | Statement |
|-|-|
| Corollary 13.1: the reductions | `FiveRoundReduction`, `FourRoundReduction` |
| Corollary 13.1: pseudorandom permutations | `FiveRoundsStrongPRP`, `FourRoundsPRP`, `NetworkEfficient` |
| One round fewer is broken by circuits of polynomial size | `ThreeRoundsNotPRP`, `FourRoundsNotStrongPRP` |
| Corollary 13.1 with an independent key in each round, for round functions with Boolean circuits of polynomial size (not stated in the paper) | `IndependentRoundKeys` |
| The remark on two field multiplications | `UniversalOuterRounds`, applied to [Multiplication](QuantumLubyRackoff/Pseudorandom/Multiplication.lean) in `multiplications_strong_prp` |

[Examples](QuantumLubyRackoff/Examples.lean) and [Pseudorandom/Examples](QuantumLubyRackoff/Pseudorandom/Examples.lean) test the definitions. So do the attacks, which win the games of the theorems with the same kind of attacker. They also win against two Even–Mansour rounds with first key 0, and against five Feistel rounds with last function 0 (`two_rounds_need_uniform_keys`, `five_rounds_need_universal_last`).

## The proofs

Begin with [Method](QuantumLubyRackoff/Method.lean), which is Section 3: translate ideal databases into real ones, compare one query at a time, and draw the key last. [TwoRounds](QuantumLubyRackoff/TwoRounds.lean), [FiveRounds](QuantumLubyRackoff/FiveRounds.lean) and [FourRounds](QuantumLubyRackoff/FourRounds.lean) each apply it in a few steps, whose details are in the folder of the same name. The other statements are proved in [Corollaries](QuantumLubyRackoff/Corollaries.lean), [Pseudorandom](QuantumLubyRackoff/Pseudorandom.lean), [Attacks](QuantumLubyRackoff/Attacks.lean) and their folders. The proof of `FiveRounds` is called `five_rounds`, and so on.

| Step of the paper | Lean | File |
|-|-|-|
| Sections 3 and 11.4: the hybrid argument | `ErrorAtMost.run_close` | Method/Hybrid |
| Lemma 9.1: one Even–Mansour query | `one_query` | TwoRounds |
| Lemma 11.2: a database can be read back | `IsTriple.same_words`, `IsTriple.subset` | FiveRounds/Reading |
| Lemma 11.3: few answers make it bad | `Universal.ex_risk_le` | FiveRounds/Extending |
| Lemmas 11.4 and 11.5: a new entry and an old one | `new_entry`, `old_entry` | FiveRounds/NewEntry, FiveRounds/LastCell |
| Lemma 11.7, in the form (11.9): the bad part grows slowly | `bad_databases` | FiveRounds/Risk |
| Proposition 11.8 | `small_error`, `small_loss` | FiveRounds |
| Lemma 12.2: the shift-invariant part is small | `shiftInvariant_small` | FourRounds/ShiftsSmall |
| Lemma 12.4: the interference averages out | `ShiftFree.orthogonal_in_expectation` | FourRounds/Orthogonality |
| Lemma 12.5: one query to four rounds | `one_query` | FourRounds/OneQuery |

## Where Lean and paper differ

- A polynomial-time attacker is a non-uniform family of circuits without quantum advice, in both the hypothesis and the conclusion of Corollary 13.1. Its gates come from any finite set that contains NOT, CNOT, Toffoli and Hadamard. The uniform version of the corollary and the version with quantum advice are not proved. The machine that multiplies field elements is given the n² products of basis vectors.
- Queries are those of Section 1. Of the extended queries of Section 10.1, the Lean has only those that Corollary 13.3 needs.
- The attacks are distinguishers, which do not recover a key. They make at most 20n queries and have an advantage of at least 1 − 1090/2ⁿ. The two attacks on Feistel networks are also built as circuits of polynomial size, while for Even–Mansour only the queries are counted.
- The constant in Theorem 1.1 can be 80 (`EvenMansour.advantage_le`). The proof gives each hidden word the amplitude 1/√N, as in (3.1), instead of normalizing exactly as in Section 9.2.
- Zhandry's switching lemma takes the place of Lemma 12.6. Lemmas 11.2, 11.4, 11.7 and 12.4 and Proposition 11.8 are proved only in the form in which they are used: Lemma 11.2 for two rigid databases, Lemmas 11.4 and 11.7 for t ≤ N/144 and t³ ≤ N/36, and Lemma 12.4 for g equal to N^(−|I|/2) times an indicator. The constants of some lemmas differ a little from the paper's.
- The formalization omits Remark 11.6 and the square-root form of Remark 11.9. It also omits the results that the paper only cites, namely the last column of Table 1 and the attacks on related ciphers in Section 5.

To check these proofs, run `python3 check.py quantum-secure-luby-rackoff` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
