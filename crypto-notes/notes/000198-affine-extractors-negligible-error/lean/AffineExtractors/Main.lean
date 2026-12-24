import AffineExtractors.Election
import AffineExtractors.Parameters

/-!
# Affine extractors with negligible error

Theorem 1.2 is Theorem 9.1 with bins that are nearly as large as the dimension allows.
-/

namespace AffineExtractors

open Complexity Real

/-- The extractor of Construction 9.5, for inputs of `n` bits and sources of dimension `k`. -/
noncomputable def mainExtractor (n k : ℕ) : BitString n → BitString (8 * binSize n k * chi n) :=
  electionExtractor n (binSize n k)

theorem explicit_mainExtractor : Explicit mainExtractor := by
  have explicit := explicit_electionExtractor
  unfold Explicit mainExtractor at *
  polytime

/-- **Theorem 1.2,** for this extractor. -/
theorem mainExtractor_extracts (n k : ℕ) (hn : 2 ^ 1000 ≤ n) (large : logb 2 n ^ 100 ≤ k) (le : k ≤ n) :
    (k : ℝ) ^ (1 / 40 : ℝ) / 2 ≤ (8 * binSize n k * chi n : ℕ) ∧
      IsAffineExtractor k (2 ^ (-(k : ℝ) ^ (1 / 60 : ℝ))) (mainExtractor n k) := by
  obtain ⟨chi_le, dimension, length, error⟩ := binSize_fits hn large
  exact ⟨length, (electionExtractor_extracts n (binSize n k) hn ⟨_, rfl⟩ chi_le (dimension.trans le)).mono dimension
    (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg error))⟩

theorem main_theorem : MainTheorem := ⟨_, mainExtractor, explicit_mainExtractor, mainExtractor_extracts⟩

end AffineExtractors
