import PolynomialFactoring.Zeta.Theta

/-!
# The Gamma factor

It is the Mellin transform of the Gaussian on Minkowski space. All that we need of it is that it has no zeros or poles
in the right half-plane, and that on a fixed disc it falls at most exponentially in the size of the field.
-/

noncomputable section

namespace PolynomialFactoring

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Real
open Complex (Gammaℝ Gammaℂ)
open scoped Classical

variable (K : Type) [Field K] [NumberField K] {σ : ℝ} {s : ℂ}

/-- The factor that completes the zeta function. -/
def gammaFactor (s : ℂ) : ℂ :=
  (√|(discr K : ℝ)| : ℝ) ^ s * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

/-- The covolume of the integers in Minkowski space. -/
def integerCovolume : ℝ := √|(discr K : ℝ)| / 2 ^ nrComplexPlaces K

theorem sqrt_discr_pos : 0 < √|(discr K : ℝ)| := sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))

theorem integerCovolume_pos : 0 < integerCovolume K := div_pos (sqrt_discr_pos K) (by positivity)

theorem gammaFactor_ne_zero (hs : 0 < s.re) : gammaFactor K s ≠ 0 := by
  have real := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have next := Complex.Gammaℝ_ne_zero_of_re_pos (s := s + 1) (add_pos hs one_pos)
  simp [gammaFactor, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, real, next, discr_ne_zero]

theorem differentiable_gammaFactor_inv : Differentiable ℂ fun s => (gammaFactor K s)⁻¹ := by
  simp only [gammaFactor, mul_inv, ← inv_pow, ← Complex.cpow_neg]
  exact ((differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.2 (sqrt_discr_pos K).ne'))).mul
    (Complex.differentiable_Gammaℝ_inv.pow _)).mul (Complex.differentiable_Gammaℂ_inv.pow _)

/-- The Mellin transform at a real place. -/
theorem integral_real_place (hσ : 0 < σ) : (∫ x : ℝ, |x| ^ (σ - 1) * exp (-π * |x| ^ 2) : ℝ) = Gammaℝ σ := by
  have := integral_rpow_mul_exp_neg_mul_rpow (q := σ - 1) two_pos (by linarith) pi_pos
  simp only [rpow_two, sub_add_cancel] at this
  rw [integral_comp_abs (f := fun x => x ^ (σ - 1) * exp (-π * x ^ 2)), this, Complex.Gammaℝ_def]
  push_cast [Complex.ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal]
  ring

/-- The Mellin transform at a complex place. -/
theorem integral_complex_place (hσ : 0 < σ) :
    (∫ z : ℂ, (‖z‖ ^ 2) ^ (σ - 1) * exp (-π * ‖z‖ ^ 2) : ℝ) = ((2 : ℝ) ^ σ : ℝ) * (π / 2 * Gammaℂ σ) := by
  have := Complex.integral_rpow_mul_exp_neg_mul_rpow (q := 2 * (σ - 1)) one_le_two (by linarith) pi_pos
  simp only [rpow_mul (norm_nonneg _), rpow_two, neg_div, show (2 * (σ - 1) + 2) / 2 = σ by ring] at this
  have two : π ^ (-σ) = 2 ^ σ * (2 * π) ^ (-σ) := by
    rw [mul_rpow two_pos.le pi_pos.le, rpow_neg two_pos.le, mul_inv_cancel_left₀ (by positivity)]
  rw [this, two, Complex.Gammaℂ_def]
  push_cast [Complex.ofReal_cpow two_pi_pos.le, ← Complex.Gamma_ofReal]
  ring

/-- The Mellin transform of the Gaussian is the product of those at the places. -/
theorem integral_gaussian_mul_rpow (hσ : 0 < σ) :
    (integerCovolume K ^ σ * ∫ x : mixedSpace K, gaussian x * mixedEmbedding.norm x ^ (σ - 1) : ℝ) =
      (π / 2) ^ nrComplexPlaces K * gammaFactor K σ := by
  let f (x : ℝ) : ℝ := |x| ^ (σ - 1) * exp (-π * |x| ^ 2)
  let g (z : ℂ) : ℝ := (‖z‖ ^ 2) ^ (σ - 1) * exp (-π * ‖z‖ ^ 2)
  have product (x : mixedSpace K) :
      gaussian x * mixedEmbedding.norm x ^ (σ - 1) = (∏ w, f (x.1 w)) * ∏ w, g (x.2 w) := by
    rw [gaussian, Finset.mul_sum, exp_sum, mixedEmbedding.norm_apply, mul_comm,
      ← Real.finsetProd_rpow _ _ fun w _ => pow_nonneg (normAtPlace_nonneg w x) _, ← Finset.prod_mul_distrib,
      prod_eq_prod_mul_prod]
    congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_
    · rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, norm_eq_abs]
    · rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex]
  have fubini := integral_prod_mul (μ := volume) (ν := volume)
    (fun x : {w : InfinitePlace K // w.IsReal} → ℝ => ∏ w, f (x w))
    (fun x : {w : InfinitePlace K // w.IsComplex} → ℂ => ∏ w, g (x w))
  rw [integral_fintype_prod_volume_eq_pow, integral_fintype_prod_volume_eq_pow] at fubini
  rw [Measure.volume_eq_prod, (integral_congr_ae (.of_forall product)).trans fubini, integerCovolume,
    div_rpow (sqrt_nonneg _) (by positivity), ← rpow_pow_comm two_pos.le, gammaFactor,
    ← Complex.ofReal_cpow (sqrt_nonneg _)]
  have : (((2 : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, f, g, integral_real_place hσ,
    integral_complex_place hσ, mul_pow, nrRealPlaces, nrComplexPlaces]
  field_simp

theorem integral_gaussian_mul_rpow_ne_zero (hσ : 0 < σ) :
    ∫ x : mixedSpace K, gaussian x * mixedEmbedding.norm x ^ (σ - 1) ≠ 0 := fun zero => by
  simpa [zero, gammaFactor_ne_zero K (s := σ) hσ, pi_ne_zero] using (integral_gaussian_mul_rpow K hσ).symm

/-- On the disc, the Gamma factor is not much smaller than it is at `4`. -/
theorem exists_gammaFactor_div_le : ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    ∀ s ∈ Metric.closedBall (2 : ℂ) (3 / 2), 0 ≤ s.re →
      ‖gammaFactor K 4 / gammaFactor K s‖ ≤ exp (fieldSize K) ^ c := by
  have bounded {Γ : ℂ → ℂ} (h : Differentiable ℂ fun s => (Γ s)⁻¹) :
      ∃ c : ℕ, ∀ s ∈ Metric.closedBall (2 : ℂ) (3 / 2), ∀ (r : ℕ) (t : ℝ), r ≤ t → ‖Γ 4 / Γ s‖ ^ r ≤ exp t ^ c := by
    obtain ⟨C, le⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
      (h.const_mul (Γ 4)).continuous.continuousOn
    refine ⟨⌈C⌉₊, fun s hs r t hr => ?_⟩
    have : ‖Γ 4 / Γ s‖ ≤ exp ⌈C⌉₊ := (le s hs).trans (by linarith [Nat.le_ceil C, add_one_le_exp ⌈C⌉₊])
    calc _ ≤ exp ⌈C⌉₊ ^ r := by gcongr
      _ = exp r ^ ⌈C⌉₊ := by rw [← exp_nat_mul, ← exp_nat_mul, mul_comm]
      _ ≤ _ := by gcongr
  obtain ⟨a, real⟩ := bounded Complex.differentiable_Gammaℝ_inv
  obtain ⟨b, complex⟩ := bounded Complex.differentiable_Gammaℂ_inv
  refine ⟨2 + a + b, fun K _ _ s hs re => ?_⟩
  have places := card_add_two_mul_card_eq_rank K
  have few {r : ℕ} (h : r ≤ finrank ℚ K) : r ≤ fieldSize K := (Nat.cast_le.2 h).trans (finrank_le_fieldSize K)
  have conductor : √|(discr K : ℝ)| ^ (4 - s).re ≤ exp (fieldSize K) ^ 2 := by
    rw [rpow_def_of_pos (sqrt_discr_pos K), log_sqrt (abs_nonneg _), ← exp_nat_mul, exp_le_exp, fieldSize,
      Complex.sub_re, Complex.re_ofNat, Nat.cast_ofNat]
    linarith [mul_nonneg (log_discr_nonneg K) re, (finrank ℚ K).cast_nonneg (α := ℝ)]
  rw [gammaFactor, gammaFactor, mul_div_mul_comm, mul_div_mul_comm, ← div_pow, ← div_pow,
    ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 (sqrt_discr_pos K).ne'), norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (sqrt_discr_pos K), pow_add, pow_add]
  grw [conductor, real s hs (nrRealPlaces K) _ (few (by omega)), complex s hs (nrComplexPlaces K) _ (few (by omega))]

end PolynomialFactoring
