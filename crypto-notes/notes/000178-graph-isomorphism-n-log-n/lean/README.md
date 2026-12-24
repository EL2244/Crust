# Graph isomorphism in time *n*<sup>O(log *n*)</sup>, in Lean

This folder proves all the theorems and corollaries of the paper's introduction, with running times counted in steps of a Turing machine. It assumes three consequences of the classification of finite simple groups, drawn from published work, and nothing else. It uses Lean 4.34.1 and Mathlib. Here is Corollary 1.2 with the time bound written out:

```lean
theorem turing_machine_for_graphs (schreier : Schreier) (cameron : Cameron) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n, 2 ≤ n → ∀ X Y : SimpleGraph (Fin n), ∃ answer : Bool,
      M.Outputs (encode (⟨n, X, Y⟩ : GraphPair)) (encode answer) (n ^ (c * Nat.log 2 n)) ∧
        (answer ↔ Nonempty (X ≃g Y))
```

## What to read

[`Definitions`](GraphIsomorphism/Definitions.lean), [`Classification`](GraphIsomorphism/Classification.lean) and [`Statements`](GraphIsomorphism/Statements.lean) have about 200 lines together. Graphs, groups, primitivity and solvability are Mathlib's. Running time, reductions and linear codes come from the shared library's `Complexity/Definitions/{TuringMachine, Encoding, PolyTime, Oracle}` and `Algebra/Codes/Defs`. [`Sanity`](GraphIsomorphism/Sanity.lean) tests the wording of the hypotheses on primitive groups, gives examples that meet and fail the definitions, and writes out Corollary 1.4 in the same way as above. [`Groups/CompositionFactors`](GraphIsomorphism/Groups/CompositionFactors.lean) proves that our Γ<sub>*d*</sub> is the usual one.

## What is assumed

| Hypothesis | It says | Source | Used for |
|-|-|-|-|
| `Schreier` | The outer automorphism group of a finite nonabelian simple group is solvable. | Dixon and Mortimer, Appendix A | everything |
| `Cameron` | A primitive group of degree *m* is a Cameron group or has order *m*<sup>O(log *m*)</sup>. | Maróti, Theorem 1.1, without the constants (`cameron_of_maroti` derives it from the printed form) | the bound *n*<sup>O(log *n*)</sup> |
| `GroheNeuenSchweitzer` | In Γ<sub>*d*</sub> the same holds with *m*<sup>O(log *d*)</sup>. | Grohe, Neuen and Schweitzer, Theorem 3.4 and Lemmas 3.7 to 3.10 of the arXiv version | the bound *n*<sup>O(log *d*)</sup> |

The third follows the statement of Theorem 13.1 of the paper. That theorem gathers what its authors prove for each O'Nan–Scott type separately, and is not one theorem that they published. It implies the second.

## Where each result is proved

[`Main`](GraphIsomorphism/Main.lean) opens with an outline of the proof.

| Paper | Lean | File |
|-|-|-|
| Theorem 1.1 | `string_isomorphism` | `Main` |
| Corollary 1.2 | `isomorphism_of_graphs`, `automorphism_group`, `coset_intersection` | `Main` |
| Theorem 1.3, Corollary 1.4 | `restricted_string_isomorphism`, `bounded_degree` | `Main` |
| Problems that reduce to graph isomorphism | `reducible_problems`, `reducible_functions` | `Main` |
| Codes with trivial hull | `code_equivalence` | `Main` |
| Theorem 6.2: an orbit has few copies of *A*₅ to lose | `two_pow_copies_le` | `Groups/Chains` |
| Lemma 7.8: six more pins make progress | `Deduction.Admissible.exists_choice`, `GiantCase.round` | `Deduction/SixPins`, `Search` |
| Proposition 7.4: finding an asymmetry | `GiantCase.exists_pattern` | `Deduction/Search` |
| Theorem 8.1: when all 6-tuples look alike | `exists_base` | `Configurations/Base/Main` |
| Theorem 9.1: when no part has a structure | `Featureless.isArrays`, `.color_map_swap` | `Configurations/Parts/Main` |
| Proposition 10.1: matching the asymmetry | `matching` | `Matching/Main` |
| Theorem 10.2: a deduction | `deduction` | `Deduction/Main` |
| Theorem 11.2: Luks's recursion with an oracle | `Luks.strings`, `Luks.matrices` | `Luks/Main`, `Matrices` |
| Lemma 12.2, Proposition 12.3: large groups first | `exists_largeGroups`, `Halving.large_first` | `Halving/Large`, `LargeFirst` |
| Theorem 12.1: five guesses halve the thickness | `Halving.five_guesses` | `Halving/Guesses` |
| Corollary 12.4: the oracle is not needed | `answers` | `Halving/Recurrence` |

Inside the proof, every call to a subroutine has a price ([`Oracles/Definitions`](GraphIsomorphism/Oracles/Definitions.lean)). Guesses multiply the price, in `Luks.Running.branching` and `five_guesses`. Deductions only add to it, in `Luks.Running.at_giant` and `large_first`. One rule, `Computes.recursion`, turns prices into running time for both recursions.

## Where Lean and paper differ

- In Theorem 1.3 the machine receives *d* as a promise about the group and makes use of it: it takes Step 3 of Algorithm 11.6 whenever the primitive group has order at most *d*<sup>O(log *m*)</sup>, whereas the paper tests for a Cameron group. It is not proved here that the paper's algorithm, which does not receive *d*, is faster on Γ<sub>*d*</sub>. In Corollary 1.4 the machine reads *d* off the first graph.
- Less is assumed. The O'Nan–Scott theorem is replaced by one argument about a minimal normal subgroup, Theorem 13.2 is derived with a worse constant, and Hoeffding's inequality is avoided. The algorithms of Schreier–Sims and Weisfeiler–Leman are proved correct and efficient, the former in the shared library's `Complexity/PermGroups`.
- Prices replace the counts of Lemmas 7.9 and 11.8. Theorem 9.1 uses a growth argument in place of a random choice, Lemma 12.2 a closed formula in place of the structure forest, and Corollary 1.4 comes directly from Theorem 11.2.
- Some constants that do not affect the results are larger. Proposition 10.1 makes *s*² queries, not 2*s*, and Theorem 12.1 makes *m*¹² queries on ⌈*m*/2⌉ points, not *m*⁹ on *m*/2. The recursion of Section 12 needs at least 2⁶³³ points in place of 2¹⁹³, and the finitely many smaller queries are looked up in a table.
- Proposition 12.3 is proved for groups of thickness at most ⌈*m*/2⌉, the case that Theorem 12.1 uses, with *m*⁶ large queries in place of *m*³.
- Remarks 6.5 and 8.3, which the proof does not use, are left out.

To check these proofs, run `python3 check.py graph-isomorphism-n-log-n` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
