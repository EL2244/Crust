import PlantedClique.Gaussians.Hermite
import PlantedClique.TensorPca.LowDegrees.Smoothing

/-!
# From some polynomial to the Taylor polynomial

`Smoothing` gives a polynomial of degree below `D` that approximates the mean of a test, as a function of the strength.
At extremely small strengths the Taylor polynomial approximates it too, with no assumption. So the two polynomials
nearly agree at `D` points close to 0, and by interpolation they nearly agree on all of `[-1, 1]`.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Finset Matrix MeasureTheory

/-- The values of a polynomial of degree below `D` at `D` points control its coefficients. -/
theorem coefficients_le_values (D : ℕ) : ∃ W : ℕ, ∀ b : ℕ → ℝ,
    ∑ d ∈ range D, |b d| ≤ W * ∑ i ∈ range D, |∑ d ∈ range D, (i : ℝ) ^ d * b d| := by
  let V := vandermonde fun i : Fin D => (i.val : ℝ)
  have inverse : V⁻¹ * V = 1 :=
    nonsing_inv_mul V (det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit
  obtain ⟨W, large⟩ := exists_nat_ge (√D * V⁻¹.opNorm)
  refine ⟨W, fun b => ?_⟩
  simp only [sum_range]
  calc _ ≤ √D * l2Norm (V⁻¹ *ᵥ V *ᵥ fun d => b d) := by
        simpa [mulVec_mulVec, inverse] using sum_norm_le_sqrt_card_mul_l2Norm univ fun d : Fin D => b d
    _ ≤ √D * V⁻¹.opNorm * l2Norm (V *ᵥ fun d => b d) := by grw [l2Norm_mulVec_le V⁻¹, mul_assoc]
    _ ≤ _ := mul_le_mul large (l2Norm_le_sum_norm _) (l2Norm_nonneg _) W.cast_nonneg

/-- A random polynomial of degree below `D` that is `O(ε ^ D)` at the points `0, ε, …, (D - 1) ε` is `O(ε)` on all of
`[-1, 1]`. -/
theorem meanLE_extrapolate (D : ℕ) : ∃ W : ℕ, ∀ (α : Type) [MeasurableSpace α] (μ : Random α) (e : ℕ → α → ℝ)
    (ε Q r : ℝ), (∀ d, Measurable (e d)) → 0 < ε → ε ≤ 1 → |r| ≤ 1 →
    (∀ i ∈ range D, μ.MeanLE (fun a => ∑ d ∈ range D, (i * ε) ^ d * e d a) (ε ^ D * Q)) →
      μ.MeanLE (fun a => ∑ d ∈ range D, r ^ d * e d a) (W * (ε * Q)) := by
  obtain ⟨W, controls⟩ := coefficients_le_values D
  refine ⟨W * D, fun α _ μ e ε Q r measurable pos small hr near => ?_⟩
  have term (a : α) (d) (mem : d ∈ range D) : |r ^ d * e d a| ≤ ε / ε ^ D * |ε ^ d * e d a| := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (pow_pos pos d), ← mul_assoc, div_mul_eq_mul_div, ← pow_succ']
    exact mul_le_mul_of_nonneg_right ((pow_le_one₀ (abs_nonneg r) hr).trans
      ((one_le_div (pow_pos pos D)).2 (pow_le_pow_of_le_one pos.le small (mem_range.1 mem)))) (abs_nonneg _)
  have whole (a : α) : |∑ d ∈ range D, r ^ d * e d a|
      ≤ ε / ε ^ D * (W * ∑ i ∈ range D, |∑ d ∈ range D, (i * ε) ^ d * e d a|) := by
    grw [abs_sum_le_sum_abs (fun d => r ^ d * e d a), sum_le_sum (term a), ← mul_sum, controls fun d => ε ^ d * e d a]
    simp only [mul_pow, mul_assoc, le_rfl]
  have values := (Random.MeanLE.sum _ fun i mem => (near i mem).abs).const_mul W.cast_nonneg
  exact ((values.const_mul (by positivity)).of_le (ae_of_all _ whole)).mono (le_of_eq (by simp; field_simp))

/-- Let the signal have length at most `B`. If a polynomial is nearly as good as Taylor's for strengths up to `D ε`,
then the two differ by `O(ε B ^ D)` for all strengths up to 1. -/
theorem near_taylor (D : ℕ) : ∃ W : ℕ, ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (F : (I → ℝ) → ℝ)
    (a : ℕ → (I → ℝ) → ℝ) (B ε : ℝ), Measurable F → (∀ y, |F y| ≤ 1) → (∀ d, Measurable (a d)) →
    (∀ᵐ S ∂μ.toMeasure, l2Norm S ≤ B) → 1 ≤ B → 0 < ε → ε ≤ 1 →
    (∀ r, 0 ≤ r → r ≤ D * ε → μ.MeanLE (polynomialError F D a r) ((B * r) ^ D + 2 * ε ^ D)) →
      ∀ r, |r| ≤ 1 → μ.MeanLE (fun S => taylorRemainder F D r S - polynomialError F D a r S) (W * (ε * B ^ D)) := by
  obtain ⟨W, extrapolate⟩ := meanLE_extrapolate D
  obtain ⟨c, taylor⟩ := abs_taylorRemainder_le D
  refine ⟨W * ((c + 1) * D ^ D + 2), fun I _ μ F a B ε hF bounded measurable short hB pos small close r hr => ?_⟩
  have posB := one_pos.trans_le hB
  -- The difference of the two errors is a polynomial of degree below `D`.
  have difference (r : ℝ) (S : I → ℝ) : taylorRemainder F D r S - polynomialError F D a r S
      = ∑ d ∈ range D, r ^ d * (a d S - taylorCoeff F d S) := by
    simp only [mul_sub, sum_sub_distrib, taylorRemainder, polynomialError, sub_sub_sub_cancel_left]
  simp only [difference]
  refine (extrapolate _ μ (fun d S => a d S - taylorCoeff F d S) ε (((c + 1) * D ^ D + 2) * B ^ D) r (by fun_prop) pos
    small hr fun i mem => ?_).mono (le_of_eq (by push_cast; ring))
  -- It is enough to bound it at the points `i ε`, and there both errors are `O((ε B) ^ D)`.
  have node : i * ε ≤ D * ε := by gcongr; exact (mem_range.1 mem).le
  have remainder : μ.MeanLE (taylorRemainder F D (i * ε)) (c * (D * ε * B) ^ D) :=
    .of_bounded (short.mono fun S hS => (taylor I F hF bounded S _ (by positivity)).trans (by gcongr _ * (?_ * ?_) ^ _))
  refine ((remainder.abs.add (close _ (by positivity) node).abs).of_le
    (ae_of_all _ fun S => difference _ S ▸ abs_sub _ _)).mono ?_
  calc _ ≤ c * (D * ε * B) ^ D + ((B * (D * ε)) ^ D + 2 * (ε * B) ^ D) := by
        gcongr _ + ((_ * ?_) ^ _ + _ * ?_ ^ _)
        exact le_mul_of_one_le_right pos.le hB
    _ = _ := by ring

/-- If the signal has polynomial length, then some `ε = 1 / n ^ e` is small enough for that comparison. -/
private theorem exists_scale (D W K C : ℕ) : ∃ e : ℕ, ∀ᶠ n : ℕ in atTop,
    D * (1 / n ^ e : ℝ) ≤ 1 / n ^ 4 ∧ 2 * (1 / n ^ e : ℝ) + W * (1 / n ^ e * n ^ K) ≤ 1 / n ^ C :=
  ⟨K + C + 5, by growth⟩

/-- **If some polynomial approximates the mean of a test precisely enough, then the Taylor polynomial does too.** -/
theorem taylor_approximates (j C : ℕ) {D : ℕ} (hD : 1 ≤ D) : ∃ E : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I]
    (μ : Random (I → ℝ)) (F : (I → ℝ) → ℝ) (a : ℕ → (I → ℝ) → ℝ), RealTest n C F →
    (∀ᵐ S ∂μ.toMeasure, l2Norm S ≤ n ^ (j + 2)) → Approximates n D (2 * (1 / n ^ E)) μ F a →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 / n ^ 4 → μ.MeanLE (taylorRemainder F D r) ((n ^ 2 * r) ^ D + 1 / n ^ C) := by
  obtain ⟨W, near⟩ := near_taylor D
  obtain ⟨e, scale⟩ := exists_scale D W ((j + 2) * D) C
  refine ⟨e * D, ?_⟩
  filter_upwards [scale, eventually_ge_atTop 1] with n ⟨nodes, errors⟩ hn I _ μ F a test short close r nonneg weak
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have small (d : ℕ) : (1 / n ^ d : ℝ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one) (by positivity)
  rw [pow_mul, ← one_div_pow _ D] at close
  rw [pow_mul] at errors
  -- The two polynomials nearly agree.
  have agree : μ.MeanLE (fun S => taylorRemainder F D r S - polynomialError F D a r S)
      (W * (1 / n ^ e * (n ^ (j + 2)) ^ D)) :=
    near I μ F a _ _ test.measurable test.bounded close.measurable short (one_le_pow₀ one) (by positivity) (small e)
      (fun r nonneg tiny => (close.error r nonneg (tiny.trans nodes)).mono (by gcongr; omega))
      r ((abs_of_nonneg nonneg).trans_le (weak.trans (small 4)))
  have total := agree.add (close.error r nonneg weak)
  simp only [sub_add_cancel] at total
  exact total.mono (by linarith [pow_le_of_le_one (by positivity) (small e) (by omega : D ≠ 0)])

end PlantedClique.Pca
