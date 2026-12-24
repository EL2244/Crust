import DecodingToLWE.SmallErrors.ChoosingSizes
import DecodingToLWE.Translation.LPN
import DecodingToLWE.Translation.SubsetSum

/-! # From sparse errors to small errors (Sections 2, 3 and 11.1)

LPN and sparse subset sum give LWE with errors that are usually 0 and rarely more than 1. The idea is in `Lines.lean`: with an
unknown on every line of a grid of equations, one large error is explained equally well as many small ones. `Collisions.lean`
shows why this stops at the modulus √n.

The proof is a chain of problems, each as hard as the one before.

| problem             | modulus | matrix        | secret  | errors                            | file              |
|---------------------|---------|---------------|---------|-----------------------------------|-------------------|
| `sparseLPN`         | 2       | uniform       | uniform | a few                             | `Hardness`        |
| `withLargeErrors`   | Q       | uniform       | uniform | a few, as large as Q / 2          | `LargeErrors`     |
| `withLines`         | Q       | has the lines | uniform | small, on a few pencils of lines  | `DrawingTheLines` |
| `withUniformMatrix` | Q       | uniform       | regular | a few copies of these             | `HidingTheLines`  |
| `withBinaryErrors`  | Q       | uniform       | regular | ones, in a uniform set of places  | `BinaryErrors`    |
| `withManySamples`   | Q       | uniform       | regular | independent, and as many as asked | `ManySamples`     |

Last, `MoreLists` gives the secret the required length and weight. Proposition 11.1 is stated in `Statement`, and its parameters
are in `Sizes` and `ChoosingSizes`. -/

namespace DecodingToLWE
open Lines

/-- **Proposition 11.1.** -/
theorem small_errors {𝒜 : Attackers} (lpn : AllRatesLPN 𝒜) (lists : ShortLists 𝒜) : SmallErrorsAreHard 𝒜 :=
  letI := 𝒜.subroutines
  have sums : SubsetSumIsHard := subsetSum_hard lists.forPrograms
  have sparse : IsHard sparseLPN := sparseLPN_hard lpn.forPrograms
  have large : IsHard withLargeErrors := lift_modulus sparse
  have small : IsHard withLines := draw_lines large
  have hidden : IsHard withUniformMatrix := hide_lines small sums
  have binary : IsHard withBinaryErrors := fix_weight hidden
  choose_sizes (any_dimension (more_samples binary sums))

end DecodingToLWE
