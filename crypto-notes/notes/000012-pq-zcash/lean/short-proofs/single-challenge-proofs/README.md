# Lean for the one-challenge proofs

These modules prove soundness results of [Three proofs with one challenge and an oracle-free check](../../../notes/short-proofs/single-challenge-proofs.md). The grid's soundness theorem is proved whole, for the scheme as the page defines it. For lanes and scalar folds, Lean proves the main lemmas as separate theorems, and the page joins them. Running time, random oracles, hardness assumptions and zero knowledge are not modeled.

## The grid

`GridSoundness.lean` defines the relation, the table, the test and the extractor of Section E, and is the file to read.

| On the page | Theorem | File |
|-|-|-|
| Theorem E, and its case of a false statement | `GridTest.Grid.soundness`, `soundness_false` | `GridSoundness.lean` |
| Lemma E1 | `GridTest.Grid.complete`, `complete_accept` | `GridSoundness.lean` |
| Lemma E3 | `GridTest.Grid.grid_lemma` | `GridSoundness.lean` |
| The Fact and Lemma E2 | `GridDivision.polishchuk_spielman`, `component` | `GridCountingCore.lean` |
| Lemma E5 | `GridLocatorCount.adder3` | `WeakMajorisation.lean` |

Theorem E holds for any solution of the recursion, which the structure `GridTest.Grid.Recursion` describes. `GridTest.shape` has the sizes of the page's first shape, with a relation of one gate. There `shape_true` is a statement with a witness, and `shape_false` is one without. `shape_recursion` solves the recursion coarsely, with a value below 0.51, which shows that its conditions can be met. In `ClosedInstances.lean`, `falseGrid_sound` applies the theorem to the false statement, and `trueGrid_honest` applies Lemma E1 to the true one. The values near $2^{-129}$ on the page are [computed](../../../code/short-proofs/single-challenge-proofs/counts/grid_bound.c) in floating point. The steps under Lemma E3 are in `UnconditionalGridPart.lean` and `SchemeEndToEnd.lean`.

## The lane scheme

| On the page | Theorem | File |
|-|-|-|
| Lemma B3, both ranges of $q$, the second for $e\le 227$ and $eH\le 2^{22}$ | `LaneReading.wire_half` | `WireHalf.lean` |
| The part of Lemma B9 that replaces Lemma B3 | `Eisenstein.wire_half` | `EisensteinWires.lean` |
| Lemma B5 at $\ell=163$, and the field $O/2O$ | `RingViewTails.ring_half`, `residue_field` | `RingHalf.lean` |
| Why the pieces need $`k'<k`$ | `RingViewUnique.needs_lt` | `SizeFunction.lean` |
| The readings and the quotients in Lemma B1 | `RingViewUnique.honest_read`, `quotient` | `ReadingPolynomial.lean` |
| The count of roots in Theorem B6(a) | `RingViewUnique.algebraic_assembly` | `ReadingPolynomial.lean` |
| In Theorem B6(b), the weights under a uniform key miss a defect with probability at most $1/\lvert F\rvert$ | `LaneReading.hidden_batch_uniform` | `UniformKeyWeights.lean` |
| The gap between the two bounds of Lemma C1 | `OneRewindBound.message_measure_bound` | `OnePassMeasurement.lean` |

The wire lemmas are stated for the page's challenges, and start from the congruence and the size bound of Lemma B2. In both files, `passes_of_small` shows that small phases pass at every point off the lanes. They rest on `ColumnDensity.lean`, `RademacherAntiConcentration.lean` and `ModularAntiConcentration.lean`.

`ring_half` concerns a set of challenges at which both ring responses are small, which is how Theorem B6 uses the lemma. It gives the $\chi_i$ their ideal distribution, and assumes no bound on Gaussian sums. Those of Lemma B4 are proved in `ResponseTailBound.lean` and `CosetGaussianTheta.lean`, from [the shared lemmas](../../shared/gaussian-sums/).

The gap of Lemma C1 is proved for projectors and isometries of a real inner-product space, and the page argues that a quantum attacker fits this description. `OneRewindBound.cell` bounds the overlap of a cell's uniform state with a sparse set of answers. `OneRewindBound.gap`, in `RewindWitness.lean`, applies the theorem to an attacker that copies one of 32 answers into its message, and gets a bound of 1/4.

## Scalar folds

`ExtractionTheorem.lean` defines `ScalarFoldExtractor.Sch`, which holds a scheme, a first message and a deterministic prover. The quadratic forms are any symmetric bilinear forms over a check ring, and the linear rows are checked on the joined fold, as in the two-field variant.

| On the page | Theorem | File |
|-|-|-|
| Theorem D5: the probability of success, and the expected number of runs | `ScalarFoldExtractor.Sch.accepted_pair_win`, `Sch.runs` | `ExtractionTheorem.lean` |
| Lemma D2, and the identities in Lemma D4 | `Sch.line_extract`, `Sch.lineL` | `ExtractionTheorem.lean` |
| The units and the common quotient in Lemma D2 | `ScalarFoldAlgebra.cyclotomic_unit`, `unit_divisibility` | `KernelDivisibility.lean` |
| In Lemma D1, the canceling of cross terms and the verifier's equations | `ScalarFoldAlgebra.garbage`, `Sch.complete` | `KernelDivisibility.lean`, `ExtractionTheorem.lean` |
| Lemma D3 | `ScalarFoldForms.polar_forms_vanish`, `polar_sum_squares`, `polar_zero` | `PolarFormRounding.lean` |
| The rounding and the factor 2 in Lemma D6 | `ScalarFoldForms.round_decode`, `power_basis_cs` | `PolarFormRounding.lean` |
| Units and packing in Lemma D8, at the page's two primes | `QuarticPacking.reg`, `pack` | `PrimeFieldFacts.lean` |
| The scheme at the page's parameters | `FoldParameters.scheme`, `forms_vanish`, `error` | `FoldParameters.lean` |

The extractor scans each line in cyclic order. It wins with openings whose numbers $E_{ij}$ all vanish in the check ring, or with a Module-SIS solution that is a named combination of the responses. `Sch.Win.exact` says that its openings are quotients of differences of responses, unless the kernel vector of Lemma D2 (`Sch.cross`) is already a solution on some line. `Sch.runs` counts calls of the prover, and takes $1/\varepsilon$ as the mean wait for an accepted challenge.

`FoldParameters.scheme` is the two-field variant with $p=1019$, $\ell=14$, $\mathsf{T}=84$ and both norms of the page, for any key, forms and prover. `scheme_spec` spells out its solutions, openings and witnesses. `honest`, in `ClosedInstances.lean`, is a toy instance with 74 columns, one row and one quadratic check that the row does not imply (`double_fails`). Its prover is accepted at every challenge, and the extractor wins (`honest_accepts`, `honest_meets`, `honest_wins`). `forms_vanish` takes integer quadratic forms packed in fours, under the bound of Lemma D8. It concludes that a witness meets the rows modulo $q_1$, and that every form vanishes on every integer combination of the columns, which is the hypothesis of Lemma D3. `round_decode_needs_message` and `power_basis_cs_factor` are small cases in which weaker conditions fail.
