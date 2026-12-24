# The Lean proof

Both theorems of the paper are proved here as printed, with the exponent 25 and the factor log² *s* log log *s*. Nothing is assumed: Bazzi's theorem, fast multiplication (Schönhage–Strassen, Cantor–Kaltofen) and the depth reduction of Filmus, Pitassi and Santhanam are proved too. The proof uses Lean 4.34.1 and Mathlib.

| Theorem | What it says |
|-|-|
| `frege_lower_bound` | Theorem 1.1, on bounded-depth Frege |
| `no_short_frege_proofs` | A lower bound of *n*<sup>*c*</sup> gates has no short proof of depth below *c*/25 |
| `no_short_proofs_of_superpolynomial_bounds` | A superpolynomial lower bound has no short proof of any constant depth |
| `removing_the_limit` | To remove the limit *c*/25, in any one complete system, would prove a superpolynomial lower bound for unrestricted Frege |
| `improving_the_exponent` | So would an exponent ω(1/*d*) in the place of 1/(25*d*) |
| `algebraic_lower_bound` | Theorem 1.2, on sum-of-squares, polynomial calculus over any field, and resolution |
| `no_short_algebraic_proofs` | A lower bound of *n* log³ *n* gates has no short proof in those three systems |
| `trying_every_circuit` | Each of the three proves every true lower bound of *s* gates in size (*n* + *s* + 2)<sup>26*s*</sup> |
| `split_frege_lower_bound`, `split_algebraic_lower_bound` | The two theorems for the 4-CNF of Remark 9.5 |

## What to read in order to trust it

[Statements.lean](CircuitBounds/Statements.lean) and [Definitions.lean](CircuitBounds/Definitions.lean), which writes down the formula, take about 200 lines. The proof systems are defined in seven short files of `Shared/ProofSystems`: `CNF`, `Derivation`, `Frege`, `FregeComplete`, `FregeDepth`, `Resolution` and `Algebraic`. `Superpolynomial` is one line of `Shared/LinearAlgebra/Definitions/Growth`. Everything else, such as polynomials and logarithms, is Mathlib's.

[Checks.lean](CircuitBounds/Checks.lean) and the files in [Checks](CircuitBounds/Checks) test the definitions. For *s* ≥ 1, the formula is satisfiable exactly if *f* has a circuit with at most *s* gates (`circuitFormula_satisfiable_iff`), and the same holds for the 4-CNF. If there are fewer circuits than functions, it is unsatisfiable for some *f* (`exists_unsatisfiable`), and then every complete Frege system with the constant 0, such as Shoenfield's, refutes it at a fixed depth in size O((*n* + *s* + 2)<sup>100*s*</sup>) (`frege_refutations_exist`). For large *n* it is unsatisfiable for some *f* up to 2<sup>⌊*n*/4⌋</sup> gates (`eventually_unsatisfiable`), and, regardless of *C* and the depth, the ranges of both theorems contain a size at which this happens (`ranges_contain_unsatisfiable`). A complete Frege system with the constant 0 proves every tautology in ¬, ∨ and 0 (`frege_proofs_exist`), so for such a system `removing_the_limit` and `improving_the_exponent` are statements about size alone.

## Reading the proof

Start with [Main.lean](CircuitBounds/Main.lean). Sections 6 and 9 to 13 each have a file that puts the steps together, and a folder of the same name.

| Paper | Where | Lean |
|-|-|-|
| The first two paragraphs of Section 6 | `Barrier` | `exists_small_unsatisfiable_part`, `depth_reduction`, `shallow_refutations` |
| The end of Section 8.3 | `Barrier` | `complete_simulates` |
| Definitions 8.1, 9.3, 10.1 | `Basics/` | `Constraints.Strategy`, `Projection.Reduces`, `Tree.WeaklyRepresents` |
| Definition 9.2, Lemma 9.4 | `Seeded` | `SeededCircuit.tau`, `circuitFormula_isEncoding` |
| Theorem 10.3, Lemma 10.4, the generator of Section 6 | `Lifting` | `lifting` with `stack_layers`, `lookup_table`, `hard_circuit_for_frege` |
| Lemma 10.2 | `Masking` | `switching_lemma` |
| The masked circuit with Lemmas 11.1 and 11.4; Lemma 11.5 | `Masking`, `Seeded` | `Layer.build_circuit` with `Builds.toDisguise`; `Strings.records_are_fresh` |
| Lemmas 12.1, 12.2, 12.4 | `Switching` | `simple_of_no_long_path`, `longPaths_ideal`, `FreshRecords.fools` with `Fools.longPaths_le` |
| Theorem 12.3 | `Shared/ProofSystems/Bazzi` | `bazzi`, used in the form `bazzi_two_pow` |
| Lemma 13.1 | `Generators/` | `exists_small_bias` |
| Lemmas 13.2, 13.3, 13.4 | `Algebraic` | `decoy_lemma`, `exists_good_key`, `exists_believer` |
| Proposition 13.5 | `Algebraic` | `exists_bluffing_circuit` with `needsAlgebraicSize_of_canBluff` |

## Where Lean and the paper differ

- A Frege system is any finite list of sound rules, complete or not, and its lines may also use ∧ and →. This only strengthens Theorem 1.1. `removing_the_limit` and `improving_the_exponent` assume the better bound only for one complete system with the constant 0, and only for lines written in its own connectives.
- Resolution may use weakening. This only strengthens Theorem 1.2. The upper bound uses it too. The standard fact that it can be removed without adding clauses is not formalized.
- The sum-of-squares identity is stated as an equality at every 0/1 assignment, which is equality modulo the Boolean axioms. As in the paper, the multipliers of these axioms are not counted, in the upper bound either.
- The paper lets each small condition of the formula be written as any CNF. The statements fix the usual one, and refutations use only its variables. The proofs hold for every CNF that satisfies Lemma 9.4, in any set of variables (`frege_lower_bound_of_encoding`, `algebraic_lower_bound_of_encoding`). That covers other CNFs for the conditions (`isEncoding_of_local`) and further variables (`IsEncoding.further_variables`).
- The small-bias generator sums a finite geometric series where the paper inverts a field element. Its bias is bounded on any *N* inputs, not on all inputs together.
- The constants inside the lemmas differ, as do some details of the masked circuit. The comments say where.
- In Lemma 10.2(a) and Theorem 10.3(a), masking preserves satisfiability in both directions. Lean has one of them: the formula of the masked circuit reduces to that of *U*, so it computes all that *U* does. The converse is not used, and need not hold for the circuit in Lean, which keeps its constants among the seed bits. What ties the masked circuit to *U* is that one projection both gives back the formula of *U* and makes the lines simple (`switching_lemma`, `stack_layers`). The statement of `lifting` alone does not say where the hardness comes from.
- Section 8.3 says that other definitions of depth translate into ours. Lean has this for lines with ∧ and → whose depth is the number of alternations (`complete_simulates`, `no_short_proofs_with_few_alternations`), and not for sequent calculi or connectives of unbounded arity.
- These side remarks are not formalized: that the generator of Section 6 is explicit (Lean says that one circuit serves for every *f*); the binary and equational encodings of Remark 9.5; and the bound 2<sup>*s*/*C*</sup> from the generator of Dinur and Ishai (Section 5 and the end of Section 13).

To check these proofs, run `python3 check.py circuit-bounds-hard-in-frege` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
