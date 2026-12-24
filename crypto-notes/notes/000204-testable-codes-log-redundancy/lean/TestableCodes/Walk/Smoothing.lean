import TestableCodes.Walk.Influences
import TestableCodes.Walk.Noise

/-!
# Adding a little noise (Theorem 8.1, Step 1)

We replace `A` by `T_λ A` for some `λ` close to `1`. This keeps the mean, does not increase the influences, and hardly
changes the noise stability. By testability, it all but removes the high degrees. The paper leaves `λ` unspecified, and
we take `λ = ρ ^ (ε / 2)`.
-/

namespace TestableCodes.Walk
open Finset Module

variable {K n d : ℕ} {γ ρ ε : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)} {A : V → ℝ}

/-- **Noise does not increase the influences.** -/
theorem lowInfluence_smooth_le (distance : (2 * d : ℕ) < V.dual.minDist) (𝒟 : Law V) (A : V → ℝ) (z : Position n) :
    lowInfluence d (smooth 𝒟 A) z ≤ lowInfluence d A z := by
  simp only [lowInfluence_eq distance, influence, fourierWeight_eq, coeff_smooth, mul_pow]
  exact sum_le_sum fun w _ => mul_le_of_le_one_right (sq_nonneg _) (eigenvalue_sq_le_one _ w)

/-- The factor `t ^ ε` is much less than `1` only when `t` is small. -/
private theorem le_rpow_mul_add {t : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) : t ≤ t ^ ε * t + ε :=
  calc t ≤ ((1 - t⁻¹) * ε + 1) * t + ε := by
        rw [add_mul, mul_right_comm, sub_mul, inv_mul_cancel₀ ht.ne']
        linarith [mul_nonneg ht.le hε]
    _ ≤ t ^ ε * t + ε := by grw [Real.one_sub_inv_le_log_of_pos ht, Real.add_one_le_exp, Real.rpow_def_of_pos ht]

variable (h : CountsErrors V Φ d γ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (bounded : ∀ f, A f ∈ Set.Icc 0 1)
include h hρ₀ hρ₁ bounded

/-- **A little noise hardly lowers the noise stability.** -/
theorem stability_le_smooth (hε : 0 ≤ ε) :
    stability (noise V Φ ρ) A ≤ stability (noise V Φ ρ) (smooth (noise V Φ (ρ ^ (ε / 2))) A) + ε := by
  have pos : 0 < ρ ^ (ε / 2) := Real.rpow_pos_of_pos hρ₀ _
  have le_one : ρ ^ (ε / 2) ≤ 1 := Real.rpow_le_one hρ₀.le hρ₁ (by positivity)
  -- The Fourier weight on an eigenvalue t of T_ρ is damped by the factor t ^ ε.
  have factor (w : Dual F₂ V) : eigenvalue (noise V Φ (ρ ^ (ε / 2))) w ^ 2 = eigenvalue (noise V Φ ρ) w ^ ε := by
    rw [eigenvalue_noise h hρ₀ hρ₁, eigenvalue_noise h pos le_one]
    simp only [sq, ← Real.rpow_mul hρ₀.le, ← Real.rpow_add hρ₀]
    exact congrArg _ (by ring)
  calc stability (noise V Φ ρ) A
    _ ≤ ∑ w, coeff A w ^ 2 * (eigenvalue (noise V Φ ρ) w ^ ε * eigenvalue (noise V Φ ρ) w + ε) := by
      rw [stability_eq]
      gcongr with w
      exact le_rpow_mul_add (eigenvalue_noise h hρ₀ hρ₁ w ▸ Real.rpow_pos_of_pos hρ₀ _) hε
    _ = stability (noise V Φ ρ) (smooth (noise V Φ (ρ ^ (ε / 2))) A) + (∑ w, coeff A w ^ 2) * ε := by
      simp only [stability_eq, coeff_smooth, mul_pow, factor, mul_assoc, mul_add, sum_add_distrib, sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hε (sum_coeff_sq_le_one bounded))

/-- **Noise all but removes the high degrees.** -/
theorem highWeight_smooth_le (hγ : γ ≤ 1 / 2) : highWeight d (smooth (noise V Φ ρ) A) ≤ ρ ^ d :=
  calc highWeight d (smooth (noise V Φ ρ) A)
    _ ≤ ∑ w with d < degree w, coeff A w ^ 2 * ρ ^ d := by
      simp only [highWeight, fourierWeight_eq, coeff_smooth, mul_pow]
      exact sum_le_sum fun w hw => by grw [eigenvalue_noise_sq_le h hρ₀ hρ₁ hγ (mem_filter.1 hw).2]
    _ ≤ ∑ w, coeff A w ^ 2 * ρ ^ d := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ ≤ ρ ^ d := by grw [← sum_mul, sum_coeff_sq_le_one bounded, one_mul]

end TestableCodes.Walk
