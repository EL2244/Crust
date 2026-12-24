import Froberg.Elementary.Comparison
/-!
# The round trip, for series

Let K = (1 + z)^n / (1 + z^d)^m, and let K⁺ be the prediction for one more variable and one more form. The product
rule for K involves 1 / (1 + z^d), whose negative coefficients spoil the average. But it can be read as a formula for
K⁺ in terms of K, and the product rule for K⁺ as a formula for K in terms of K⁺. If dm ≥ n, neither has a minus sign.
-/
noncomputable section
namespace Froberg
open PowerSeries

variable {n m d : ℕ} {H K : PowerSeries ℝ}

/-- Euler's operator z d/dz. -/
def euler : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ := .mulLeft ℝ z ∘ₗ (d⁄dz).toLinearMap

/-- The right side of Proposition 7.1, as the operator H ↦ (1 + z^d) H' + d (m + 1) z^(d-1) H. -/
def stepDown (m d : ℕ) : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ :=
  (d⁄dz).toLinearMap + .mulLeft ℝ (z ^ (d - 1)) ∘ₗ (euler + (d * (m + 1) : ℝ) • .id)

/-- The right side of Proposition 7.2, as the operator H ↦ z (1 + z) H' + (dm + (dm - n) z) H. -/
def stepUp (n m d : ℕ) : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ :=
  euler + (d * m : ℝ) • .id + .mulLeft ℝ z ∘ₗ (euler + (d * m - n : ℝ) • .id)

theorem stepDown_apply : stepDown m d H = d⁄dz H + z ^ (d - 1) * (z * d⁄dz H + (d * (m + 1) : ℝ) • H) := rfl

theorem stepUp_apply : stepUp n m d H = z * d⁄dz H + (d * m : ℝ) • H + z * (z * d⁄dz H + (d * m - n : ℝ) • H) := rfl

/-! ## The weights -/

theorem coeff_stepDown (hd : 1 ≤ d) (e : ℕ) : coeff e (stepDown m d H) =
    (e + 1) * coeff (e + 1) H + if d ≤ e + 1 then (d * m + (e + 1)) * coeff (e + 1 - d) H else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [stepDown_apply, map_add, coeff_derivative, coeff_X_pow_mul']
  simp only [Nat.add_sub_cancel, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  split_ifs with h
  · rw [map_add, coeff_z_mul_derivative, coeff_smul, smul_eq_mul, Nat.cast_sub h]
    push_cast
    ring
  · ring

theorem coeff_zero_stepUp : coeff 0 (stepUp n m d H) = d * m * coeff 0 H := by
  rw [stepUp_apply, map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul, coeff_smul, zero_add, add_zero, smul_eq_mul]

theorem coeff_succ_stepUp (e : ℕ) :
    coeff (e + 1) (stepUp n m d H) = (d * m + (e + 1)) * coeff (e + 1) H + (d * m - n + e) * coeff e H := by
  rw [stepUp_apply, map_add, map_add, coeff_z_mul_derivative, coeff_succ_X_mul, map_add, coeff_z_mul_derivative,
    coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem CoeffLE.stepDown (h : H ≼ K) (hd : 1 ≤ d) : stepDown m d H ≼ stepDown m d K := fun e => by
  rw [coeff_stepDown hd, coeff_stepDown hd]
  refine add_le_add (mul_le_mul_of_nonneg_left (h _) (by positivity)) ?_
  split_ifs
  exacts [mul_le_mul_of_nonneg_left (h _) (by positivity), le_rfl]

/-- If dm ≥ n, all the weights of the round trip are nonnegative. -/
theorem roundTrip_isAveraging (hd : 1 ≤ d) (enough : n ≤ d * m) : IsAveraging (stepDown m d ∘ₗ stepUp n m d) := by
  intro H e nonneg pos
  have surplus : (0 : ℝ) ≤ d * m - n := sub_nonneg.2 (by exact_mod_cast enough)
  have second (i : ℕ) (hi : i ≤ e) : 0 ≤ (d * m - n + i) * coeff i H :=
    mul_nonneg (add_nonneg surplus i.cast_nonneg) (nonneg i hi)
  have earlier : ∀ i ≤ e, 0 ≤ coeff i (stepUp n m d H) := by
    rintro (_ | i) hi
    · rw [coeff_zero_stepUp]
      exact mul_nonneg (by positivity) (nonneg _ hi)
    · rw [coeff_succ_stepUp]
      exact add_nonneg (mul_nonneg (by positivity) (nonneg _ hi)) (second i (by omega))
  have last : 0 < coeff (e + 1) (stepUp n m d H) := by
    rw [coeff_succ_stepUp]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) pos) (second e le_rfl)
  rw [LinearMap.comp_apply, coeff_stepDown hd]
  refine add_pos_of_pos_of_nonneg (mul_pos (by positivity) last) ?_
  split_ifs
  exacts [mul_nonneg (by positivity) (earlier _ (by omega)), le_rfl]

/-! ## The predictions -/

theorem coeff_zero_booleanSeries (hd : 1 ≤ d) : coeff 0 (booleanSeries n m d) = 1 := by
  simp [booleanSeries, Nat.one_le_iff_ne_zero.1 hd]

/-- The derivative of 1 / (1 + z^d)^m, for d = k + 1. -/
theorem derivative_inv_one_add_pow (k m : ℕ) : d⁄dz ((1 + z ^ (k + 1))⁻¹ ^ m) =
    -((k + 1) * m * z ^ k * (1 + z ^ (k + 1))⁻¹ ^ (m + 1)) := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [derivative_pow, derivative_inv', map_add, derivative_one, derivative_X, Nat.add_sub_cancel]
    push_cast
    ring

/-- The way up takes K to dm K⁺. -/
theorem stepUp_booleanSeries (hd : 1 ≤ d) :
    stepUp n m d (booleanSeries n m d) = (d * m : ℝ) • booleanSeries (n + 1) (m + 1) d := by
  have inverse := one_add_mul_inv hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have rule := mul_derivative_pow (1 + z) n
  rw [map_add, derivative_one, derivative_X] at rule
  simp only [stepUp_apply, booleanSeries, Derivation.leibniz, derivative_inv_one_add_pow, smul_eq_mul, smul_eq_C_mul,
    Nat.cast_succ, map_sub, map_mul, map_add, map_one, map_natCast]
  generalize (1 + z ^ (k + 1))⁻¹ = u at inverse ⊢
  linear_combination z * u ^ m * rule - (k + 1) * m * (1 + z) ^ (n + 1) * u ^ m * inverse

/-- The way down takes K⁺ to (n + 1) K. -/
theorem stepDown_booleanSeries (hd : 1 ≤ d) :
    stepDown m d (booleanSeries (n + 1) (m + 1) d) = (n + 1 : ℝ) • booleanSeries n m d := by
  have inverse := one_add_mul_inv hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [stepDown_apply, booleanSeries, Derivation.leibniz, derivative_inv_one_add_pow, derivative_pow (1 + z),
    derivative_one, derivative_X, Nat.add_sub_cancel, smul_eq_mul, smul_eq_C_mul, Nat.cast_succ, map_mul, map_add,
    map_one, map_natCast]
  generalize (1 + z ^ (k + 1))⁻¹ = u at inverse ⊢
  linear_combination (1 + z) ^ n * u ^ m * (n + 1 - (k + 1) * (m + 1) * z ^ k * (1 + z) * u) * inverse

/-- The round trip multiplies the prediction by dm (n + 1). -/
theorem roundTrip_booleanSeries (hd : 1 ≤ d) :
    (stepDown m d ∘ₗ stepUp n m d) (booleanSeries n m d) = (d * m * (n + 1) : ℝ) • booleanSeries n m d := by
  rw [LinearMap.comp_apply, stepUp_booleanSeries hd, map_smul, stepDown_booleanSeries hd, smul_smul]

end Froberg
