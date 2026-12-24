# The Lean proofs

This folder proves all the numbered results of the paper, with their running times, and the main consequences that the paper draws from them. It uses Lean 4.34.1 and Mathlib. The two results that Section 5 quotes are imported, with their proofs, from the project `aaronson-ambainis-proof`. Nothing is assumed beyond Lean's three standard axioms. Here is Theorem 1.1:

```lean
def MainTheorem : Prop :=
  ∃ C : ℝ, ∀ G : AlgebraicGates, ∃ B : UniformAlgorithm ℕ Bool, InQuantumPolyTime B ∧
    ∀ (n m S T : ℕ) (A : QuantumCircuit G n m S 1) (ε : ℝ), 1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 / 2 →
      let eve := B.given A ⌈1 / ε⌉₊
      (∀ a, (eve a).queries ≤ C * T ^ 6 * (S + Real.logb 2 (1 / ε)) ^ 3 / ε ^ 6) ∧
      ∀ game : Game n m S, |game.success A.run - game.success fun a => (eve a).run| ≤ ε
```

## What to read

For Theorem 1.1, read `Games`, `ClassicalQueries` and `Circuits` in the folder [`Definitions`](QuantumOracleQueries/Definitions), and then [`Statements/Introduction.lean`](QuantumOracleQueries/Statements/Introduction.lean). For everything else, read the rest of those two folders. They have about 600 lines in all.

They rest on Mathlib and on short files of definitions in the shared library: `Probability/Definitions`, `Quantum/Definitions/{States, Queries, Circuits, Efficient}`, `Complexity/Definitions/{Bits, TuringMachine, Encoding, PolyTime, Oracle, Classes, Promise}`, `Cryptography/Definitions/{Attackers, Algorithms, Queries, Levels}` and `LinearAlgebra/Definitions/Growth`. Polynomial time is that of a Turing machine, and a quantum algorithm is a circuit that such a machine writes. The new attacker runs in polynomial time if its queries are polynomial in number and length, and each step between them takes polynomial time. In Section 8, "with probability 1" means almost everywhere for Mathlib's `setBernoulli` measure on sets of strings.

[`Sanity`](QuantumOracleQueries/Sanity) tests the definitions. The new attacker is a randomized decision tree, while the old one can run Deutsch's algorithm. In all forms of the corollary about security, a pseudorandom generator fulfills the hypothesis, and a secret found by one query is insecure. The parity of the whole table is safe from circuits but not from advice about the oracle. One bit of advice about *P* + 1 positions cannot be presampled with *P* of them. Algebraic gates do not change PromiseBQP, and the general quantum query of Section 5 costs two of the usual kind.

## The proof

Eve's strategy is `IsEve`, in `Rare/Eve`, and [`Rare.lean`](QuantumOracleQueries/Rare.lean) formalizes the central part of the paper. The heavy positions run out (`heavy_positions_run_out`). From then on the attack behaves alike on nearly all fakes (`nearly_constant_of_light`), with the result that Eve fails on exponentially few oracles (`IsEve.rarely_fails`). The folder `Fakes` shows that she can run a circuit on a fake efficiently. `Simulation/QuantumEve` implements her strategy on a quantum computer, and [`Simulation.lean`](QuantumOracleQueries/Simulation.lean) takes the union bound over the inputs. `Background` proves textbook facts that the paper takes for granted: reversible circuits can be written in polynomial time, the standard gates approximate any algebraic gate, and PromiseBQP lies between PromiseBPP and PSPACE. It also has the forms of the Borel–Cantelli lemma and of Lebesgue's density theorem that Section 8 uses.

| Paper | Lean | File |
|-|-|-|
| Theorem 1.1 | `main_theorem`, with `short_descriptions` and `QuantumCircuit.lengths_le_qubits` for the time | `MainTheorem`, `MainTheorem/Descriptions`, `Sanity/Circuits` |
| Its corollary about security, which includes the claim about generators in Section 7 | `security_in_polynomial_time`, `security_against_circuits`, `security_with_advice`, `security_in_unlimited_time` | `Security` |
| Section 1: some loss is unavoidable | `loss_is_unavoidable` | `Remarks/Grover` |
| Theorem 5.1, Proposition 5.2 | `tree_on_unread`, `thin_tails_on_fakes`, from `AaronsonAmbainis.quantum_simulation` and `AaronsonAmbainis.thin_tails_from_squares` | `Quoted` |
| Theorem 6.1(a) | `simulation_in_unlimited_time` | `Simulation` |
| Theorem 6.1(b) | `simulation_in_quantum_time`, `simulation_in_probabilistic_time` | `Simulation` |
| Corollary 6.2 | `simulation_matches_success` | `Simulation/AllInputs` |
| Proposition 7.1, and the quadratic bound of Section 1 | `classical_game_bound`, `quadratic_bound` | `ClassicalGames` |
| Corollary 8.1, and its form in the abstract | `random_oracle_collapse`, `random_oracle_separation`, `random_oracle_equality` | `RandomOracle` |
| Section 8: the conjecture on query weights of Blanc, Docter, Strassle and Tan | `heavy_position` | `Remarks/HeavyPosition` |
| The end of Section 8 | `random_oracle_collapse_to_p`, `random_oracle_collapse_from_pspace` | `Remarks/Deterministic`, `Remarks/PolynomialSpace` |
| Theorem 9.1, and the conjecture of Guo, Li, Liu and Zhang | `presampling`, `presampling_conjecture` | `Presampling` |

## Where Lean and the paper differ

- Theorem 1.1 is stated for a single algorithm that works for all circuits and all games, and it bounds the difference in success in both directions. It also allows a circuit with no query gate, for which the time may depend on the lengths *n* and *m* of the oracle's positions and values. Theorem 6.1(b) states its constant, 2³³. Quantum registers have finite dimension.
- The corollary about security has four forms: for uniform circuits, for unlimited time, for non-uniform circuits, and for non-uniform circuits with advice about the oracle. In the last two, the advice is classical and of the same kind in the hypothesis as in the conclusion, and the lengths in the game must be computable in polynomial time.
- Eve never checks whether heavy positions remain, and remembers only her queries and their answers. On a quantum computer she finds a heavy position by sampling, as in Section 2. She uses the search through prefixes of Section 6 only on a classical computer. For a circuit with *t* gates, her fakes are 2*t*-wise independent. The files explain the smaller changes of approach.
- `quadratic_bound` includes the running time, and is stated for errors ε with 1/ε an integer. For other ε, the bound on queries is `classical_game_bound` with *R* = ⌈4*qT*²/ε²⌉.
- Not formalized are the example of the row of zeros, the remark in Section 4 that a long answer is fine if there is only one, and what the paper reports from other work: the puzzle of Yamakawa and Zhandry with the schemes rigged by it, their derivation of proofs of randomness from the simulation conjecture, the attack on every KEM in unlimited time, and the bounds that other authors' simulations give.

To check these proofs, run `python3 check.py quantum-oracle-polynomial-speedup` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
