# The Lean proof

This folder proves the results of *Resolution over Parities Has Quasipolynomial Interpolation*, with their running times on Turing machines. It uses Lean 4.34.1 and Mathlib. Nothing is assumed, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Theorem 1.1 reads:

```lean
def Interpolation : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ (n : ℕ) (A B : CNF ℕ) (lines : List (LinearClause ℕ)), Refutes n A B lines →
    ∀ x : Fin n → Bool, ∃ side : Bool,
      let input := encode (A, B, lines, List.ofFn x)
      M.Outputs input (encode side) (quasipoly c lines.length input.length) ∧
        ¬SatisfiableAt (if side then A else B) x
```

Here `quasipoly c S ℓ` is `2 ^ (c * S.log2 ^ 8) * (ℓ + 2) ^ c`.

## What to read in order to trust it

[`Definitions.lean`](ParityInterpolation/Definitions.lean) and [`Statements.lean`](ParityInterpolation/Statements.lean), under 200 lines together. They depend on Mathlib and on these short files of the shared library: `Complexity/Definitions/{TuringMachine, Encoding, Circuit}`, `ProofSystems/{CNF, Derivation, ParityResolution}`, `ProofSystems/Expansion` (only for `CNF.vars`), `Cryptography/Definitions/Protocols` and `Probability/Definitions` (only for `Law`, the type of the distributions in a protocol).

## Where the paper's statements are

The project's names are in the namespace `ParityInterpolation`.

| Paper | Lean | File |
|-|-|-|
| **Theorem 1.1**, and the same for variables with any names | `interpolation`, `interpolation_with_names` | `Interpolation`, `Sanity` |
| **Theorem 1.2**, and the same for names that are bit strings | `small_strategies`, `small_strategies_with_bits` | `SmallStrategies`, `Sanity` |
| Finding the winner | `names_the_loser` | `Sanity` |
| **Corollary 4.1** | `eavesdropper` | `KeyExchange` |
| The eavesdropper's circuit, and 2<sup>Ω(λ<sup>1/8</sup>)</sup> lines | `eavesdropper_circuit`, `long_proofs_of_agreement` | `KeyExchange` |
| The *A* and *B* of Section 4 can be refuted, and are short if they come from circuits | `exists_proof_of_agreement`, `exists_cnfs_of_circuits` | `Sanity` |
| The last sentence of the abstract, for parties that are circuits and an eavesdropper who reads the transcript bit for bit | `circuit_from_transcript` | `Sanity` |
| Interpolating circuits (end of Section 5) | `interpolants` | `Interpolants` |
| Definitions 5.1 and 5.3 | `Refutes` (with the library's `ParityResolution.Refutation`), `Game`, `Game.WinningStrategy` | `Definitions` |
| The rule of Definition 5.1 can be checked in polynomial time | `polyDecidable_follows` | `Sanity` |
| Lemma 5.2 | `exists_splitting_form`; time: `Dispute.ptime_node` | `Refutations/` |
| Lemma 5.4 | `Dispute.Valid.truthful_wins`, `Dispute.Valid.card_truthful` | `Refutations/Game` |
| Definitions 6.1 and 6.2 | `Instance`, `IsCover`, `Solves` | `Games/Instances` |
| What is used of (6.1), with κ₁ = 144 and κ₂ = 32 | `quotas_suffice`, `parameters_suffice` | `Games/Constants` |
| Lemma 6.4 | `quotas_multiply`, `Solves.doubleDepth`; time: `Callable.doubleDepth` | `Games/Doubling`, `Time/Steps` |
| Lemma 6.5 | `Solves.raiseQuotas`; time: `oTime_raiseQuotas` | `Games/Raising`, `Time/Steps` |
| Proposition 6.3 | `level_solves`; time: `ptime_level` | `Games/Levels`, `Time/Levels` |
| Section 6.4 | `Game.named_ne` | `Games/Exploring` |

`Games/` defines the paper's algorithm as an ordinary function and proves it correct, and is the part to read for the idea. `Time/` shows that a machine computes this function in the stated time. `Sanity` tests the definitions. Exactly one player of a game has a winning strategy. In the binary tree at the start of Section 3, Alice needs at most *n* + 1 positions for her strategy, and Bob needs at least 2<sup>*n*</sup> for his. A machine learns about its oracle only by querying it, and if the strategies are unbounded it needs 2<sup>*n*</sup> steps to name the loser in that tree. There is a refutation with parities in it, and none leaves both sides satisfiable at the same *x*. There are exchanges that meet all the hypotheses of the lower bound on proofs of agreement. Their parties are inefficient, and their *A* and *B* have exponential length. A family in which *A* and *B* had polynomial length would show that NP has no polynomial-size circuits.

## Where Lean and the paper differ

In the statements:

- Variables are numbered from 0, in unary, and *x* consists of the first *n*. By `interpolation_with_names`, binary numbers or any other names would do as well.
- The bounds on circuits depend on the number of variables of *A* and *B*, even if others occur in the lines. The lower bound on proofs of agreement requires this number, and not the length of *A* and *B*, to be polynomial.
- Lines are listed newest first. The empty clause may be any of them, and the input does not say which lines are the premises of an inference.
- The machine for games is chosen after the type of the names, and is not told ℓ. It is started afresh after each answer of the oracle, is charged for all its runs, and may ask only about positions.
- In a key exchange, *x* may be any function from transcripts to a fixed number of bits, and it is what the eavesdropper reads. *A* and *B* may be any CNFs: of the paper's "satisfiable exactly when", only "when" is required. "Never errs" is about all coins, whatever their probabilities.

In the proofs, only in details:

- The referee finds the form by trying those that occur in the lines, and may move to any earlier line that is then false.
- Grades are numbered by their number of factors, so the short grade is 0 and the long grade *t* is *t* + 1. Layers are not copied out, no label weighs more than 1, and a cover may have any size. Some bounds are rounded differently.
- At level 0 the short list has the labels of all children that are not won, whoever is to move. In a phase every position is a label, and all the phases are run even after an answer "won".
- Calls are timed, not counted. Only one of the running times in Proposition 6.3 is stated, the one that is used: the running time at the top level, for arenas of the size in a phase and weights of the form 1/*k*.

Section 3 is an informal account and is not formalized as such. This includes its remarks on the algorithm of Blum and Impagliazzo, on vertex cover, and on the cost of finding a strategy.

To check these proofs, run `python3 check.py res-parity-interpolation` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
