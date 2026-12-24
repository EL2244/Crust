import Shared.Probability.Concentration.Binomial
import WorstCaseCodes.Converse.Gram

/-!
# The error that the decoder is given is sparse

For noise `z`, the vector `u = L⁻¹ z` of its differences is at most twice as heavy. If `u` and the columns of `N` have about
`t` ones each, then `N u` has about `t²`. It is at this step that the number of errors gets squared.
-/

noncomputable section
namespace WorstCaseCodes.Gram
open Complexity Cryptography Finset Matrix

variable {ℓ : ℕ} {τ : ℝ}

/-! ## Differences -/

/-- The vector `L⁻¹ z`, with the entries `z i - z (i - 1)`. -/
def differences (z : Str ℓ) : Str ℓ := z - Fin.init (vecCons 0 z)

theorem partialSums_differences (z : Str ℓ) : partialSums ℓ *ᵥ differences z = z := funext fun i => by
  simpa [mulVec, dotProduct, partialSums, differences, Fin.init, ← sum_filter, filter_ge_eq_Iic] using
    Fin.sum_Iic_sub i (vecCons 0 z)

theorem weight_differences (z : Str ℓ) : hammingNorm (differences z) ≤ 2 * hammingNorm z := by
  have shift : hammingNorm (Fin.init (vecCons 0 z)) ≤ hammingNorm z := by
    let weight (i : Fin (ℓ + 1)) : ℕ := if vecCons 0 z i = 0 then 0 else 1
    have total := (Fin.sum_univ_castSucc weight).symm.trans (Fin.sum_univ_succ weight)
    rw [show weight 0 = 0 from ite_eq_left rfl, zero_add] at total
    rw [hammingNorm_eq_sum, hammingNorm_eq_sum]
    exact Nat.le.intro total
  exact (hammingNorm_sub_le _ _).trans (by omega)

/-! ## Mean weights -/

private theorem ex_weight {Ω : Type} (μ : Law Ω) (x : Ω → Str ℓ) :
    (μ.ex fun a => hammingNorm (x a)) = ∑ i, μ.pr fun a => x a i ≠ 0 := μ.ex_card_filter univ fun i a => x a i ≠ 0

private theorem pr_ne_zero {ι : Type} [Finite ι] (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (i : ι) :
    ((bernoulliBits ι τ).pr fun z => z i ≠ 0) = τ :=
  (Law.pr_pi_apply (fun _ : ι => bernoulliBit τ) i (· ≠ 0)).trans (pr_bernoulliBit_ne_zero h0 h1)

theorem ex_weight_noise_mulVec (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (u : Str ℓ) :
    ((symmetricNoise ℓ τ).ex fun N => hammingNorm (N *ᵥ u)) ≤ ℓ * (hammingNorm u * (2 * τ)) := by
  have entry (i j : Fin ℓ) : ((symmetricNoise ℓ τ).pr fun N => N i j ≠ 0) ≤ 2 * τ := by
    have either : ∀ a b : F2, a + b ≠ 0 → a ≠ 0 ∨ b ≠ 0 := by decide
    refine ((bernoulliBits (Fin ℓ × Fin ℓ) τ).pr_le_add fun E => either (E (i, j)) (E (j, i))).trans ?_
    rw [pr_ne_zero h0 h1, pr_ne_zero h0 h1, two_mul]
  have row (i : Fin ℓ) : ((symmetricNoise ℓ τ).pr fun N => (N *ᵥ u) i ≠ 0) ≤ hammingNorm u * (2 * τ) := by
    refine le_trans (Law.pr_mono _ fun N nonzero => ?_) (Law.pr_exists_mem_le_card_mul _ {j | u j ≠ 0} fun j _ => entry i j)
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, N i j * u j ≠ 0 from nonzero)
    exact ⟨j, mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul hj⟩, left_ne_zero_of_mul hj⟩
  rw [ex_weight]
  exact (sum_le_sum fun i _ => row i).trans (by simp)

/-- The total weight of `u = L⁻¹ z` and `y = N u + z`. -/
def errorWeight (z : Str ℓ) (N : Square ℓ) : ℝ := hammingNorm (differences z) + hammingNorm (N *ᵥ differences z + z)

theorem errorWeight_nonneg (z : Str ℓ) (N : Square ℓ) : 0 ≤ errorWeight z N :=
  add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- From `ℓ τ` errors in `z` we get `O((ℓ τ)²)` errors for the decoder. -/
theorem ex_errorWeight_le (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ((bernoulliBits (Fin ℓ) τ).ex fun z => (symmetricNoise ℓ τ).ex (errorWeight z)) ≤ (3 + 4 * (ℓ * τ)) * (ℓ * τ) := by
  have given (z : Str ℓ) : (symmetricNoise ℓ τ).ex (errorWeight z) ≤ (3 + 4 * (ℓ * τ)) * hammingNorm z := by
    have twice : (hammingNorm (differences z) : ℝ) ≤ 2 * hammingNorm z := by exact_mod_cast weight_differences z
    have triangle (N : Square ℓ) : errorWeight z N ≤ 3 * hammingNorm z + hammingNorm (N *ᵥ differences z) := by
      have sum : (hammingNorm (N *ᵥ differences z + z) : ℝ) ≤ hammingNorm (N *ᵥ differences z) + hammingNorm z := by
        exact_mod_cast hammingNorm_add_le (N *ᵥ differences z) z
      rw [errorWeight]
      linarith
    refine (Law.ex_mono _ triangle).trans ?_
    rw [Law.ex_add, Law.ex_const]
    linarith [ex_weight_noise_mulVec h0 h1 (differences z), mul_le_mul_of_nonneg_left twice (mul_nonneg ℓ.cast_nonneg h0)]
  refine (Law.ex_mono _ given).trans ?_
  rw [Law.ex_const_mul, ex_weight _ fun z => z]
  simp only [pr_ne_zero h0 h1]
  simp

end WorstCaseCodes.Gram
