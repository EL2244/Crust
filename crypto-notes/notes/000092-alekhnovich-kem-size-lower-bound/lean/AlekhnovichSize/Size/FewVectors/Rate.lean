import Shared.LinearAlgebra.MeanValue
import Shared.LinearAlgebra.Logb

/-!
# The best rate is one half

This is Step 2 in the proof of Theorem A.2(a). If the recipient's syndromes take a fraction `ρ` of the length, then the two parties
need `λ / lg (1/ρ)` and `λ / lg (1/(1-ρ))` errors. Nothing is gained by moving away from `ρ = 1/2`.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Real Set

/-- The paper's function `ψ` is increasing. -/
theorem monotoneOn_psi : MonotoneOn (fun ρ : ℝ => (ρ - 1) / log ρ - ρ / 2) (Ioo 0 1) := by
  refine monotoneOn_of_hasDerivAt_nonneg (f' := fun ρ => (ρ⁻¹ - (1 - log ρ + log ρ ^ 2 / 2)) / log ρ ^ 2)
    (fun ρ ⟨h0, h1⟩ => ?_) fun ρ ⟨h0, h1⟩ => div_nonneg ?_ (sq_nonneg _)
  · have := (log_neg h0 h1).ne
    differentiate
    field_simp
    ring
  · have := quadratic_le_exp_of_nonneg (neg_nonneg.2 (log_neg h0 h1).le)
    rw [exp_neg, exp_log h0] at this
    linarith

/-- The paper's function `g` is at most `g(1/2) = 2`. -/
theorem sq_logb_mul_logb_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : (logb 2 ρ * logb 2 (1 - ρ)) ^ 2 ≤ 4 * (ρ * (1 - ρ)) := by
  wlog half : ρ ≤ 1 / 2
  · have := this (ρ := 1 - ρ) (by linarith) (by linarith) (by linarith)
    rwa [sub_sub_cancel, mul_comm, mul_comm (1 - ρ)] at this
  let ψ (x : ℝ) := (x - 1) / log x - x / 2
  let g (x : ℝ) := (log x * log (1 - x)) ^ 2 / (x * (1 - x))
  have rises : g ρ ≤ g (1 / 2) := by
    refine le_of_hasDerivAt_nonneg (f' := fun x => 2 * (log x * log (1 - x) / (x * (1 - x))) ^ 2 * (ψ (1 - x) - ψ x)) half
      (fun x ⟨lo, hi⟩ => ?_) fun x ⟨lo, hi⟩ => mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    · have x0 : 0 < x := by linarith
      have x1 : 0 < 1 - x := by linarith
      have := (log_neg x0 (by linarith)).ne
      have := (log_neg x1 (by linarith)).ne
      simp only [g, ψ]
      differentiate
      norm_num
      field_simp
      ring
    · exact monotoneOn_psi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have top : g (1 / 2) = 4 * log 2 ^ 4 := by
    simp only [g, one_div, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, log_inv]
    ring
  rw [top, div_le_iff₀ (mul_pos h0 (sub_pos.2 h1))] at rises
  have := log_two_pos
  rw [logb, logb, div_mul_div_comm, div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Let the weights be `τA λ` and `τB λ`, and let the syndromes have `κA λ²` and `κB λ²` bits. If both parties resist Prange's
algorithm, then `κA κB` is at least its value `1 / 4θ²` in the count. -/
theorem rate_half_is_best {τA τB κA κB : ℝ} (A0 : 0 < κA) (B0 : 0 < κB) (hA : 1 ≤ τA * logb 2 ((κA + κB) / κA))
    (hB : 1 ≤ τB * logb 2 ((κA + κB) / κB)) : 1 ≤ 4 * (τA * τB / (κA + κB)) ^ 2 * (κA * κB) := by
  have g := sq_logb_mul_logb_le (ρ := κA / (κA + κB)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  rw [show 1 - κA / (κA + κB) = κB / (κA + κB) by field_simp; ring] at g
  rw [← inv_div, logb_inv] at hA hB
  calc 1 ≤ ((τA * -logb 2 (κA / (κA + κB))) * (τB * -logb 2 (κB / (κA + κB)))) ^ 2 :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA hB)
    _ = (τA * τB) ^ 2 * (logb 2 (κA / (κA + κB)) * logb 2 (κB / (κA + κB))) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans_eq (by field_simp)

end AlekhnovichSize.FewVectors
