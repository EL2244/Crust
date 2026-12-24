import CollisionMemory.Moments.Energy
import CollisionMemory.Moments.Logarithm

/-!
# The first cell of a register lies between two norms (Lemma 10.6, Step 4)

A register is a sequence of weights `τ 0, …, τ P`. Its plain norm will be small on average, and its damped norm will be small
always. The first cell is bounded by their geometric mean, up to one logarithm.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Shared.Quantum
variable {Y L : Type} [Fintype L]

/-- A random cell of the register, scaled so that mean squares are sums of squares over the cells. -/
def register (P : ℕ) (τ : ℕ → Weight Y) : Law (Weight Y) :=
  (unif (Fin (P + 1))).map fun m => ((√((P + 1 : ℕ) : ℝ) : ℝ) : ℂ) • τ m

theorem ex_register (P : ℕ) (τ : ℕ → Weight Y) {q : Weight Y → ℝ} (quadratic : ∀ (c : ℂ) u, q (c • u) = ‖c‖ ^ 2 * q u) :
    (register P τ).ex q = ∑ m ∈ range (P + 1), q (τ m) := by
  simp only [register, Law.ex_map, quadratic, Law.ex_const_mul]
  rw [ex_unif, Fintype.card_fin, ← sum_range fun m => q (τ m), Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.succ_ne_zero)]

/-- The damped differences of a register. -/
def damped (r : ℝ) (τ : ℕ → Weight Y) : ℕ → Weight Y
  | 0 => ((√(1 - r ^ 2) : ℝ) : ℂ) • τ 0
  | m + 1 => τ (m + 1) - (r : ℂ) • τ m

theorem ex_register_damped {r : ℝ} (r_nonneg : 0 ≤ r) (r_le : r ≤ 1) (P : ℕ) (τ : ℕ → Weight Y) {q : Weight Y → ℝ}
    (quadratic : ∀ (c : ℂ) u, q (c • u) = ‖c‖ ^ 2 * q u) :
    (register P (damped r τ)).ex q = (1 - r ^ 2) * q (τ 0) + ∑ m ∈ range P, q (τ (m + 1) - (r : ℂ) • τ m) := by
  rw [ex_register P _ quadratic, sum_range_succ', add_comm, damped, quadratic, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ r_nonneg r_le))]
  rfl

/-- The first term is the mean of the Fourier coefficients, to which we apply the Cauchy–Schwarz inequality. -/
theorem first_le {r : ℝ} (r_nonneg : 0 ≤ r) (r_lt : r < 1) (P : ℕ) (x : ℕ → ℂ) :
    ‖x 0‖ ^ 2 ≤ loss r P * ((∑ ξ, gain r ξ * ‖wave P x ξ‖ ^ 2) / 2 / (2 * P + 1 : ℕ)) := by
  have pos (ξ : ZMod (2 * P + 1)) := (sub_pos.2 r_lt).trans_le (one_sub_le_gain r_nonneg ξ)
  have triangle := norm_sum_le univ (wave P x)
  rw [sum_wave, norm_mul, Complex.norm_natCast] at triangle
  have cauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun ξ => ‖wave P x ξ‖)
    (f := fun ξ => (gain r ξ)⁻¹) (g := fun ξ => gain r ξ * ‖wave P x ξ‖ ^ 2)
    (fun ξ _ => (inv_pos.2 (pos ξ)).le) (fun ξ _ => mul_nonneg (pos ξ).le (sq_nonneg _))
    fun ξ _ => (inv_mul_cancel_left₀ (pos ξ).ne' _).ge
  have both := (pow_le_pow_left₀ (by positivity) triangle 2).trans cauchy
  rw [loss, div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

theorem between_register {r : ℝ} (r_nonneg : 0 ≤ r) (r_lt : r < 1) (P : ℕ) (τ : ℕ → Weight Y) :
    Between (loss r P) (τ 0) (register P τ) (register P (damped r τ)) := by
  let mode (ξ : ZMod (2 * P + 1)) : ℂ × Weight Y := ((√(gain r ξ) : ℝ), ((√(1 / 2) : ℝ) : ℂ) • wave P τ ξ)
  have quadratic (ℓ : Weight Y →ₗ[ℂ] ℂ) (c : ℂ) (u : Weight Y) : ‖ℓ (c • u)‖ ^ 2 = ‖c‖ ^ 2 * ‖ℓ u‖ ^ 2 := by
    rw [map_smul, smul_eq_mul, norm_mul, mul_pow]
  have root_sq {a : ℝ} (h : 0 ≤ a) : ‖((√a : ℝ) : ℂ)‖ ^ 2 = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]
  have formula (ℓ : Weight Y →ₗ[ℂ] ℂ) (n : ℕ) :
      ((((unif (ZMod (2 * P + 1))).map mode).map (scaled n)).ex fun u => ‖ℓ u‖ ^ 2) =
        (∑ ξ, gain r ξ ^ n * ‖wave P (fun m => ℓ (τ m)) ξ‖ ^ 2) / 2 / (2 * P + 1 : ℕ) := by
    rw [Law.ex_map, Law.ex_map, ex_unif, ZMod.card, sum_div _ _ 2]
    refine congrArg (· / _) (sum_congr rfl fun ξ _ => ?_)
    simp only [scaled, mode, quadratic]
    rw [norm_pow, pow_right_comm, root_sq (a := gain r ξ) (norm_nonneg _), root_sq (by norm_num)]
    simp only [map_sum, map_smul, smul_eq_mul, wave, ZMod.dft_apply]
    ring
  refine ⟨(unif (ZMod (2 * P + 1))).map mode, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_⟩ <;> rw [formula]
  · simpa only [pow_one, Law.ex_pure] using first_le r_nonneg r_lt P fun m => ℓ (τ m)
  · rw [ex_register P τ (quadratic ℓ), div_le_iff₀ (by positivity)]
    simp only [pow_zero, one_mul]
    linarith [sum_wave_sq_le P fun m => ℓ (τ m)]
  · have bound := sum_gain_wave_sq_le P (fun m => ℓ (τ m)) r_nonneg r_lt.le
    rw [ex_register_damped r_nonneg r_lt.le P τ (quadratic ℓ), div_le_iff₀ (by positivity)]
    simp only [mul_pow, map_sub, map_smul, smul_eq_mul] at bound ⊢
    linarith

end CollisionMemory.Moments
