import DecodingToLWE.Preliminaries.Probability.InvertibleMatrices
import DecodingToLWE.Preliminaries.Programs.Elimination
import DecodingToLWE.Preliminaries.Reductions.Indistinguishable

/-! # What the paper uses without comment

Sections 7 to 11.1 are a long chain of reductions. This folder has the language in which they are written. It contains no step
of the paper's argument, and the statements do not depend on it.

* `Probability/`: experiments, independent samples, sparse vectors.
* `Advantage`, `Problems`: decoding, LPN, subset sum and LWE, with rows and columns indexed by any finite types.
* `Programs/`: straight-line programs with their costs. The tactic `wire` finds the program for a formula.
* `Reductions/`: black-box reductions (`Reduces`, `Tight`), hybrid arguments (`ReducesFrom`), hardness (`ProgramHard`) and
  indistinguishability (`Alike`).
* `PolynomialBounds`, `LargeNumbers`: the tactic `poly`, and inequalities for all large sizes. -/
