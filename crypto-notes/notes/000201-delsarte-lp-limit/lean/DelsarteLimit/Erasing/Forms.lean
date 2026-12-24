import DelsarteLimit.Excess.Uniformity
import DelsarteLimit.Program.Basic

/-! # Coefficients and values of a polynomial (Section 2.2)

Bounds on the coefficients give bounds on the values, and Cauchy's estimate gives the converse. -/

noncomputable section

open Finset Filter Real ComplexConjugate Code

namespace DelsarteLimit

variable {N : ℕ} (c : Fin (N + 1) → ℝ)

/-- The homogeneous polynomial with the coefficients `c`. -/
def binaryForm (x y : ℂ) : ℂ := ∑ j : Fin (N + 1), c j * (x ^ (N - j) * y ^ (j : ℕ))

theorem binaryForm_mul (t x y : ℂ) : binaryForm c (t * x) (t * y) = t ^ N * binaryForm c x y := by
  rw [binaryForm, binaryForm, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show t ^ N = t ^ (N - j) * t ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel j.is_le], mul_pow, mul_pow]
  ring

theorem binaryForm_conj (x y : ℂ) : binaryForm c (conj x) (conj y) = conj (binaryForm c x y) := by
  simp only [binaryForm, map_sum, map_mul, map_pow, Complex.conj_ofReal]

theorem norm_binaryForm_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ = r) (hy : ‖y‖ = r) :
    ‖binaryForm c x y‖ ≤ (∑ j, |c j|) * r ^ N := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hx, hy, ← pow_add, Nat.sub_add_cancel j.is_le, Complex.norm_real,
    norm_eq_abs]

/-- The change between the two bases. -/
theorem binaryForm_krawtchouk (x y : ℂ) :
    binaryForm (fun j : Fin (N + 1) => ∑ w, c w * krawtchouk N j w) x y = binaryForm c (x + y) (x - y) := by
  simp only [binaryForm, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_krawtchouk_mul w.is_le, sum_range, Finset.mul_sum]
  simp only [Complex.ofReal_mul, mul_assoc]

/-- Cauchy's estimate. -/
theorem abs_coeff_mul_pow_le {r M : ℝ} (hr : 0 < r) (h : ∀ q, ‖q‖ = r → ‖binaryForm c 1 q‖ ≤ M) (j : Fin (N + 1)) :
    |c j| * r ^ (j : ℕ) ≤ M := by
  have cauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := binaryForm c 1) (c := 0) j hr
    (Differentiable.diffContOnCl (by unfold binaryForm; fun_prop)) fun q hq => h q (mem_sphere_zero_iff_norm.1 hq)
  have coeff : iteratedDeriv j (binaryForm c 1) 0 = (j : ℕ).factorial * c j := by
    unfold binaryForm
    rw [iteratedDeriv_fun_sum fun _ _ => by fun_prop]
    simp only [one_pow, one_mul, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Fin.val_inj]
    simp [mul_comm]
  rwa [coeff, norm_mul, Complex.norm_natCast, Complex.norm_real, mul_div_assoc, mul_le_mul_iff_right₀ (by positivity),
    le_div_iff₀ (by positivity)] at cauchy

/-- A polynomial that is as small as `q^(x N)` on one circle inside the unit disc has exponentially little mass in lower
degrees. -/
theorem low_coefficients_le {r x y C : ℝ} (hr : r ∈ Set.Ioo 0 1) (hy : y < x) (hC : 0 < C) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ (c : Fin (N + 1) → ℝ) (K : ℝ), 0 ≤ K →
      (∀ q, ‖q‖ = r → ‖binaryForm c 1 q‖ ≤ C * K * exp (N * (x * log r))) →
      ∑ j : Fin (N + 1) with Fin.val j < y * N, |c j| ≤ exp (-κ * N) * K := by
  have neg := log_neg hr.1 hr.2
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > 0, κ = (x - y) * -log r / 2 :=
    ⟨_, half_pos (mul_pos (sub_pos.2 hy) (neg_pos.2 neg)), rfl⟩
  refine ⟨κ, κ0, ?_⟩
  filter_upwards [eventually_poly_le_exp C 1 κ0] with N poly c K K0 h
  have each (j : Fin (N + 1)) (hj : (j : ℕ) < y * N) : |c j| ≤ C * K / exp (κ * N) ^ 2 := by
    have cauchy := abs_coeff_mul_pow_le c hr.1 h j
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (le_trans ?_ cauchy) (exp_pos (N * (x * log r)))
    rw [mul_assoc, sq, ← exp_add, ← exp_add, ← exp_log (pow_pos hr.1 j), log_pow, hκ]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
    linarith [mul_le_mul_of_nonpos_right hj.le neg.le]
  calc _ ≤ ∑ _j : Fin (N + 1), C * K / exp (κ * N) ^ 2 :=
        (sum_le_sum fun j hj => each j (mem_filter.1 hj).2).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    _ = C * (N + 1) ^ 1 * (K / exp (κ * N) ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
        ring
    _ ≤ exp (κ * N) * (K / exp (κ * N) ^ 2) := mul_le_mul_of_nonneg_right poly (by positivity)
    _ = _ := by
        rw [neg_mul, exp_neg]
        field_simp

end DelsarteLimit
