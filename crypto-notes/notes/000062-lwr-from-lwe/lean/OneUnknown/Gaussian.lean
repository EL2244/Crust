import OneUnknown.SameDimension
import OneUnknown.Tests.Errors
import Shared.Probability.Gaussian.Modular

/-!
# Gaussian errors with their tails

Section 6 asks for errors in `[-η, η]`. A discrete Gaussian is statistically close to the same Gaussian with its tails
cut, so a solver for one kind of LWE is nearly as good on the other.
-/

namespace OneUnknown
open Cryptography

/-- Changing the law of the errors by `δ` changes an advantage by at most `m δ`. -/
theorem nearby_errors {n m q Q : ℕ} [NeZero q] {χ χ' : Law (ZMod q)} {δ : ℝ} (near : Close δ χ χ') :
    Reduces (versusUniform (lwe q n m χ).sample) (versusUniform (lwe q n m χ').sample) ⟨Q, 0, 1, 1⟩
      fun ε => ε + m * δ := by
  have instances : Close (Fintype.card (Fin m) * δ) (lwe q n m χ).sample (lwe q n m χ').sample :=
    .bind (unif _) fun A : Matrix (Fin m) (Fin n) (ZMod q) => .bind (unif _) fun s =>
      (near.iid (Fin m)).map fun e => (A, A.mulVec s + e)
  exact (Reduces.of_close (c := 0) (real := (lwe q n m χ).sample) (fun x => .pure x) (by program; cost) instances
    (.of_eq rfl le_rfl)).mono le_rfl fun ε => by rw [add_zero, Fintype.card_fin]

/-- Zero is the likeliest of the `2 η + 1` values. -/
theorem gaussian_mass_zero (q η : ℕ) (σ : ℝ) : 1 / (2 * η + 1) ≤ (modulo q (truncatedGaussian σ η)).mass 0 := by
  refine le_trans ?_ (mass_le_mass_map (truncatedGaussian σ η) Int.cast Int.cast_zero)
  have weight (x : ℝ) : gaussianWeight σ x ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [neg_div, neg_nonpos]; positivity)
  have total : ∑ x ∈ Finset.Icc (-η : ℤ) η, gaussianWeight σ x ≤ 2 * η + 1 :=
    (Finset.sum_le_sum fun (x : ℤ) _ => weight x).trans_eq <| by
      rw [Finset.sum_const, Int.card_Icc, show ((η : ℤ) + 1 - -η).toNat = 2 * η + 1 by omega]
      simp
  refine (one_div_le_one_div_of_le (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by simp⟩) total).trans_eq ?_
  rw [Law.mass, Law.pr_eq, ex_truncatedGaussian]
  simp [gaussianWeight]

theorem same_dimension_rounding_from_gaussian : SameDimensionRounding.FromGaussian := by
  intro n m q p η _ _ o σ two some positive coarse
  have cutTails (m : ℕ) :=
    nearby_errors (n := n) (m := m) (Q := max q p) (close_truncatedGaussian (NeZero.pos q) positive η)
  obtain ⟨a, b⟩ := same_dimension_rounding n m q p η o _ two some (narrow_gaussian σ η) (medianZero_gaussian σ η) coarse
  specialize a (2 * η + 1) (by positivity) ⟨0, gaussian_mass_zero q η σ⟩
  exact ⟨((cutTails _).trans a).mono (zero_add _).le fun ε => by push_cast; rfl,
    ((cutTails _).trans b).mono (zero_add _).le fun ε => le_rfl⟩

end OneUnknown
