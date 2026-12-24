import Shared.Probability.Fourier.Binary

/-!
# Products over the rows of a uniform array

The rows are independent, so means and Fourier coefficients multiply, and degrees add. This is used for the rows of one table,
and again for the tables of many executions.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset Cube

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ex_prod_rows (f : ι → (κ → ZMod 2) → ℝ) :
    ((unif (ι × κ → ZMod 2)).ex fun b => ∏ i, f i fun c => b (i, c)) = ∏ i, (unif (κ → ZMod 2)).ex (f i) :=
  (ex_unif_equiv (Equiv.curry ι κ (ZMod 2)) fun b => ∏ i, f i (b i)).trans (ex_unif_prod f)

theorem coeffAt_prod_rows (f : ι → (κ → ZMod 2) → ℝ) (ξ : ι × κ → ZMod 2) :
    coeffAt (fun b => ∏ i, f i fun c => b (i, c)) ξ = ∏ i, coeffAt (f i) fun c => ξ (i, c) := by
  refine (Law.ex_congr _ fun b => ?_).trans (ex_prod_rows fun i x => f i x * bitSign ((fun c => ξ (i, c)) ⬝ᵥ x))
  rw [prod_mul_distrib, ← bitSign_sum, dotProduct, Fintype.sum_prod_type]
  rfl

theorem hammingNorm_eq_sum_rows (ξ : ι × κ → ZMod 2) : hammingNorm ξ = ∑ i, hammingNorm fun c => ξ (i, c) := by
  simp only [hammingNorm_eq_sum, Fintype.sum_prod_type]

/-- A parity that has degree `d` in each of the rows `s` has degree `#s * d`. -/
theorem le_hammingNorm_of_rows {ξ : ι × κ → ZMod 2} {s : Finset ι} {d : ℝ}
    (heavy : ∀ i ∈ s, d ≤ hammingNorm fun c => ξ (i, c)) : #s * d ≤ hammingNorm ξ :=
  calc #s * d = ∑ _i ∈ s, d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ((hammingNorm fun c => ξ (i, c) : ℕ) : ℝ) := sum_le_sum heavy
    _ ≤ ∑ i, ((hammingNorm fun c => ξ (i, c) : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => Nat.cast_nonneg _
    _ = hammingNorm ξ := by rw [hammingNorm_eq_sum_rows, Nat.cast_sum]

end UnconditionalEncryption
