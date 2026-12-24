# Formal proof

This project proves in Lean that fully black-box combiners for semi-honest OT exist if and only if the candidates cannot
be divided between Alice and Bob. In particular a secure majority is necessary and sufficient. The impossibility holds
for non-uniform reductions, for any polynomial number of rounds, and with a random oracle. The combiners have uniform
reductions that are fixed in advance. Nothing is assumed. The project uses Lean 4.34.1 and Mathlib.

## What to read

Paths are relative to `OTCombiners/`. To trust the results, read `Statements.lean` and the three files in
`Definitions/`, about 340 lines in all. Besides Mathlib, they use the shared library's finite distributions (`Law`),
negligible functions (`Negligible`), polynomial time on Turing machines (`Coded`, `PolyTime`, `PolyBounded`) and oracle
algorithms (`OracleAlgorithm`). `Main.lean` is a guide to the proof.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1: no k-out-of-m combiner if 2k ≤ m | `NoCombinerWithoutMajority` | `Impossibility` |
| Theorem 7.1, for errorless candidates with two messages | `NoCombinerIfCovered` | `Impossibility` |
| Remark 7.2: nor with a programmable random oracle | `NoCombinerWithRandomOracle` | `RandomOracle` |
| Proposition 7.4: the converse | `WhichCombinersExist`, `MajoritySuffices` | `Main`, `Converse` |
| Proposition 7.4: uniform reductions, and adversaries with coins | `UniformReductionsSuffice` | `Converse` |
| Section 3: one unconditional guarantee is enough | `OneUnconditionalGuaranteeSuffices` | `Converse` |
| Section 3: no such guarantee can be added | `NoUnconditionalGuaranteeCanBeAdded` | `Main` |

As in Definition 4.1, the number of candidates is constant, even a broken candidate never errs, and the reductions of
`IsCombiner` may depend on the adversary and on the candidates. These theorems test the definitions.

- `exists_correct_combiner` (`Converse`): a protocol that never errs meets the definition of a combiner.
- `exists_hashCombiner` (`Sanity/WithHash`): the same holds for the definition with a random oracle, whenever the candidates cannot be divided.
- `not_isCombiner_runCandidate` (`Sanity/InTheClear`): running a candidate that may be broken is not a combiner.
- `IsUniformCombiner.isCombiner` (`Converse/Simulation`): uniform reductions are a special case.
- `exists_unconditional_guarantee` (`Sanity/InTheClear`): some candidates have an unconditional guarantee.
- `exists_broken_eq` (`Sanity/InTheClear`): any set can be the set of broken candidates, whatever the adversary.
- `mem_broken_iff_circuits` (`Sanity/Circuits`): reductions break the same candidates as the circuits of Definition 4.1.
- `nonNegligible_iff` (`Background/Negligible`): to break a protocol is to reach an inverse polynomial infinitely often.
- `integrable_attack`, `integrable_reduction` (`Sanity/Integrable`): the means over the random oracle exist.

## The steps

| Paper | Lean | File |
|:-|:-|:-|
| Definition 5.1, Protocol 5.2 | `oracle`, `withHash`, `randomWorld`; `candidate` | `Candidates/Oracle`; `Candidates` |
| Lemma 5.3 | `candidate_hides`, `no_reduction_breaks` | `Candidates` |
| Theorem 6.1 | `attack` | `Attack` |
| Lemma 6.2 | `law_couple`, `stable_allOrdinary` | `Attack/Cells` |
| Section 6.2: the execution and the rules | `state`, `Heavy`; `Opened`, `announce` | `Conversation/Execution`; `Attack/Announcements` |
| Lemmas 6.5, 6.6, 6.7 | `product`, `regular`, `success` | `Conversation/Product`, `Regular`, `Success` |
| Lemmas 6.8, 6.9 | `opened_or_owner`, `run_simulate` | `Attack/Faithful` |
| Lemma 6.10 | `computes_history` | `Attack/Replay` |
| Section 6.5 | `independent_not_ot`, `not_ot` | `Conversation/Guessing`, `Conversation` |
| Section 7: choosing one oracle | `attack_often_succeeds` | `ChoosingTheOracle` |

## Where the Lean and the paper differ

- **Padding.** The parties alternate, Bob first. Both tapes have one length, and so have all messages. The candidates
  are padded to a common shape, on which the combiner and its reductions may depend. A call is given a whole view, and a
  malformed call may be answered in any way. The translation from the paper's conventions to these is not formalized.
- **Reductions** are polynomial-time oracle algorithms with advice, where the paper has circuits. That the two break the
  same candidates is proved for the model without a random oracle.
- **The candidates** have length κ + 2, so that both tapes have κ bits. The second bit of Bob's string is always 0.
- **The random oracle** H is kept apart from the injections. Lemma 5.3 takes it as the attacker's coins, and in Theorem 6.1 its domain is a finite set of strings.
- **Theorem 6.1** is proved for at most t messages of t queries each, and the adversaries make (m + 1)(3t)⁵¹ queries,
  where the paper has any number of messages and O(t⁹). Only polynomial bounds are used afterwards. The adversaries read
  the small lengths beforehand. The rules are applied to all public words at once, and a cell that is announced is not
  thereby published. A fixed time, chosen by averaging, replaces the abort.
- **Definition 6.3 and Lemmas 6.6, 6.7 and 6.10** use different polynomials in t from those in the paper. Lemma 6.6 is a single inequality, stated as it is used later: after the next move the state is almost always good, and the mover's secret and message are almost independent of the other secret.
- **Lemma 5.3** is proved by exchanging the secret with a decoy, and by bounding the chance of winning many games in a
  row. Lemma 5.4 is not needed.
- **Section 7** applies the reverse Fatou lemma to α + β + e itself, and not to the event that it is large.
- **The converse** runs the candidates on random inputs and then turns these into the paper's shares, so that a run can
  also be reversed.

Security is semi-honest throughout, and is defined by guessing, as in Section 4. Its equivalence with security by
simulation is not formalized. Neither is the paper's sketch for malicious parties (Remark 7.3), nor the quantum combiner
that it cites.

To check these proofs, run `python3 check.py no-black-box-ot-combiners` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
