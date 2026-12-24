# Word equations with length constraints, in Lean

No algorithm decides whether a regular word equation, over two or more letters, has a solution that satisfies given length constraints:

```lean
def RegularEquationsAreUndecidable : Prop :=
  ∀ (α : Type) [Nontrivial α] [Primcodable α],
    ¬ComputablePredOn {I : ConstrainedEquation α | I.equation.IsRegular} fun I => ∃ σ, I.IsSolution σ
```

This and the paper's other results are proved end to end, in Lean 4.34.1 with Mathlib. **Nothing is assumed.** The computability of the reduction is part of the statement, the theorem of Davis, Putnam, Robinson and Matiyasevich is proved in the shared library (`IsEnumerable.isDiophantine`), and the undecidability of the halting problem is Mathlib's.

## What to read

[Definitions](WordEquations/Definitions.lean) and [Statements](WordEquations/Statements.lean), about 180 lines together. Computability, decidability, enumerability and polynomials are defined in Mathlib. The only other notion is deciding under a promise, `ComputablePredOn`, which `Shared.Complexity.Definitions.Partrec` defines in two lines.

| In the introduction | Statement |
|-|-|
| Theorem 1.1 | `RegularEquationsAreUndecidable` |
| The same when each variable occurs exactly once on each side | `StrictlyRegularEquationsAreUndecidable` |
| Theorem 1.2 | `LengthsCanBeTheZerosOfAnyPolynomial` |
| Every enumerable set is a set of lengths | `LengthsCanBeAnyEnumerableSet` |
| One fixed equation suffices | `OneFixedEquationIsUndecidable` |
| Systems whose constraints only equate two lengths | `EqualLengthSystemsAreUndecidable` |
| Over one letter the problem is decidable | `OneLetterIsDecidable` |

Three files test the definitions. [Examples](WordEquations/Examples.lean) works the paper's examples, [Enumerable](WordEquations/Enumerable.lean) shows that an algorithm can read an instance and search for its solutions, and [Sanity](WordEquations/Sanity.lean) restates Theorem 1.1 for two letters in Mathlib's terms alone and shows that it fails for one letter.

## The proof

[Main](WordEquations/Main.lean) derives each statement in a few lines. The lemmas have the paper's proofs and constants.

| Section | Module | Steps |
|-|-|-|
| 3 | [ThreeBorders](WordEquations/ThreeBorders.lean) | 3.1 `Realizes`, 3.2 `Admissible` with `Admissible.rotate` and `Admissible.reflect`, 3.3 `Admissible.largest` and `Admissible.subtract`, 3.4 `Nested`, 3.5 `ordered_of_nested_iterate`, `realized_of_nested_iterate` and `admissible_of_nested_iterate` |
| 4 | [Descent](WordEquations/Descent.lean) | 4.1 `descent`, 4.2 `horn` |
| 5 | [Squares](WordEquations/Squares.lean) | 5.3 `Bound.le_cube` and `bound_of_le_sq`, 5.4 `eq_sq_iff` |
| 5 | [Arithmetic](WordEquations/Arithmetic.lean) | 5.1 `Arithmetic`, 5.2 `Arithmetic.product` and `Arithmetic.zeros` |
| 6 | [Gadgets](WordEquations/Gadgets.lean) | joining regular systems into one equation |
| 6 | [Translation](WordEquations/Translation.lean) | 6.1 `divides_iff`, 6.2 `admissible_iff`, and so `definable_product` |
| 5, 6 | [Reduction](WordEquations/Reduction.lean) | `reduction_correct`, and `computable_reduction` in [Computable](WordEquations/Reduction/Computable.lean) |

## Where Lean and the paper differ

- The alphabet may be countably infinite, and the *d* variables of Theorem 1.2 are always the first *d*.
- Proposition 5.2 is proved without its algorithm. The algorithm of Theorem 1.2 makes copies of one fixed system of word equations, the translation of a single product.
- The paper's remarks on the number and the order of the equation's variables are not formalized.

The informal account in Section 2 is not formalized, apart from its examples. Nor are the algorithms that the paper cites for comparison, such as Makanin's, Day and Manea's, and Lin and Majumdar's. No proof uses them.

To check these proofs, run `python3 check.py word-equations-length-undecidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
