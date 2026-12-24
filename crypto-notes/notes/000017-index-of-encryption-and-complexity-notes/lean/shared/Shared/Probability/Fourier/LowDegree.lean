import Shared.Probability.Fourier.Hypercontractivity
import Shared.Probability.Concentration.Chebyshev

/-! # Moments, tails and anticoncentration of polynomials of low degree -/

noncomputable section

open Finset

namespace Cube.DegreeLE

variable {ι : Type*} [Fintype ι] {B : Type} [BitType B] [Finite B] [Nonempty B] {f : (ι → B) → ℝ} {d : ℕ} {q : ℝ}

/-- `‖f‖_q ≤ (q - 1)^(d/2) ‖f‖₂` for `q ≥ 2`. -/
theorem ex_abs_rpow_le (h : DegreeLE f d) (q2 : 2 ≤ q) :
    ((unif (ι → B)).ex fun x => |f x| ^ q) ≤ ((q - 1) ^ d * (unif (ι → B)).ex fun x => f x ^ 2) ^ (q / 2) := by
  have q0 : 0 < q := by linarith
  have q1 : 0 < q - 1 := by linarith
  have main := hypercontractivity (p := 2) (ρ := (√(q - 1))⁻¹) one_le_two le_rfl q2
    (by rw [inv_pow, Real.sq_sqrt q1.le, inv_mul_cancel₀ q1.ne']; norm_num) (Cube.noiseOp (√(q - 1)) f)
  simp only [noiseOp_noiseOp, inv_mul_cancel₀ (Real.sqrt_pos.2 q1).ne', noiseOp_one, Real.rpow_two, sq_abs] at main
  have nonneg := Law.ex_nonneg (unif (ι → B)) _ fun x => Real.rpow_nonneg (abs_nonneg (f x)) q
  have nonneg' := Law.ex_nonneg (unif (ι → B)) _ fun x => sq_nonneg (Cube.noiseOp (√(q - 1)) f x)
  replace main := Real.rpow_le_rpow (Real.rpow_nonneg nonneg _) main q0.le
  rw [← Real.rpow_mul nonneg, inv_mul_cancel₀ q0.ne', Real.rpow_one, ← Real.rpow_mul nonneg', inv_mul_eq_div] at main
  refine main.trans (Real.rpow_le_rpow nonneg' ?_ (by positivity))
  rw [ex_noiseOp_sq, Real.sq_sqrt q1.le, ← parseval, mul_sum]
  exact sum_le_sum fun S _ => (le_or_gt S.card d).elim
    (fun le => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) le) (sq_nonneg _)) fun lt => by simp [h S lt]
theorem ex_pow_le (h : DegreeLE f d) (k : ℕ) :
    ((unif (ι → B)).ex fun x => f x ^ (2 * k)) ≤ ((2 * k - 1) ^ d * (unif (ι → B)).ex fun x => f x ^ 2) ^ k := by
  rcases k.eq_zero_or_pos with rfl | pos
  · simp
  have main := h.ex_abs_rpow_le (q := (2 * k : ℕ)) (by exact_mod_cast (by omega : 2 ≤ 2 * k))
  rw [show ((2 * k : ℕ) : ℝ) / 2 = k by push_cast; ring] at main
  simp only [Real.rpow_natCast, pow_mul, sq_abs] at main
  simpa only [pow_mul, Nat.cast_mul, Nat.cast_ofNat] using main
/-- Bonami's lemma. -/
theorem bonami (h : DegreeLE f d) :
    ((unif (ι → B)).ex fun x => f x ^ 4) ≤ 9 ^ d * ((unif (ι → B)).ex fun x => f x ^ 2) ^ 2 :=
  (h.ex_pow_le 2).trans_eq (by rw [mul_pow, pow_right_comm]; norm_num)
/-- `‖f‖₂ ≤ 3ᵈ ‖f‖₁`. -/
theorem ex_sq_le_ex_abs_sq (h : DegreeLE f d) :
    ((unif (ι → B)).ex fun x => f x ^ 2) ≤ 9 ^ d * ((unif (ι → B)).ex fun x => |f x|) ^ 2 := by
  have four := h.bonami
  generalize unif (ι → B) = μ at four ⊢
  have low := μ.ex_mul_sq_le (fun x => √|f x|) fun x => √|f x| * |f x|
  have high := μ.ex_mul_sq_le (fun x => |f x|) fun x => f x ^ 2
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, ← pow_mul] at low high
  rcases (μ.ex_nonneg _ fun x => sq_nonneg (f x)).eq_or_lt with zero | pos
  · rw [← zero]
    positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos pos 3)
  linarith [pow_le_pow_left₀ (sq_nonneg _) low 2,
    mul_le_mul_of_nonneg_left (high.trans (mul_le_mul_of_nonneg_left four pos.le)) (sq_nonneg (μ.ex fun x => |f x|))]
/-- A polynomial of degree `d` is about as large as its `L²` norm with probability `2^(-O(d))`. -/
theorem anticoncentration (h : DegreeLE f d) (pos : 0 < (unif (ι → B)).ex fun x => f x ^ 2) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) ^ 2 / 9 ^ d ≤ (unif (ι → B)).pr fun x => θ * ((unif (ι → B)).ex fun x => f x ^ 2) < f x ^ 2 := by
  refine le_trans ?_ (Law.paley_zygmund _ _ pos.le h0 h1)
  rw [div_le_div_iff₀ (by positivity) ((pow_pos pos 2).trans_le (Law.ex_sq_le _ _)), mul_assoc, mul_comm _ (9 ^ d)]
  simp only [← pow_mul]
  exact mul_le_mul_of_nonneg_left h.bonami (sq_nonneg _)
/-- The tail bound from the `q`-th moment. With `t² = (e q)ᵈ E[f²]` it is at most `exp (-d q / 2)`. -/
theorem pr_abs_ge_le (h : DegreeLE f d) (q2 : 2 ≤ q) {t : ℝ} (pos : 0 < t) : ((unif (ι → B)).pr fun x => t ≤ |f x|) ≤
    ((q - 1) ^ d * ((unif (ι → B)).ex fun x => f x ^ 2) / t ^ 2) ^ (q / 2) := by
  have power : (t ^ 2) ^ (q / 2) = t ^ q := by rw [← Real.rpow_two, ← Real.rpow_mul pos.le, mul_div_cancel₀ _ two_ne_zero]
  rw [Real.div_rpow (mul_nonneg (pow_nonneg (by linarith) d) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)) (sq_nonneg t), power]
  exact (Law.pr_mono _ fun x hx => Real.rpow_le_rpow pos.le hx (by linarith : 0 ≤ q)).trans
    ((Law.pr_ge_le _ (fun x => Real.rpow_nonneg (abs_nonneg (f x)) q) (Real.rpow_pos_of_pos pos q)).trans
      (div_le_div_of_nonneg_right (h.ex_abs_rpow_le q2) (Real.rpow_nonneg pos.le q)))

end Cube.DegreeLE
