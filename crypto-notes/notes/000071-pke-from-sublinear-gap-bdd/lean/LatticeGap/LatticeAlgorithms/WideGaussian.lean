import Shared.Probability.Gaussian.Modular
/-!
# A wide Gaussian on the integers

When the width is very large, the probability of an integer is hardly more than the density of the real Gaussian
anywhere in the unit interval that starts there.
-/
noncomputable section
namespace LatticeGap.LLL
open Real Finset

/-- The discrete Gaussian of width `w`, with its standard deviation rounded down, and cut off at `t` standard
deviations. -/
def wideGaussian (t : ℕ) (w : ℝ) : Law ℤ := truncatedGaussian ⌊w / √(2 * π)⌋₊ (t * ⌊w / √(2 * π)⌋₊)

/-- Little is lost by cutting off the tails. -/
theorem le_sum_gaussianWeight {σ : ℝ} (hσ : 0 < σ) (B : ℕ) :
    (1 - 2 * gaussianWeight σ B) * (σ * √(2 * π)) ≤ ∑ x ∈ Icc (-B : ℤ) B, gaussianWeight σ x := by
  have total := hasSum_discreteGaussianMass hσ
  have middle : HasSum (fun x : ℤ => if x ∈ Icc (-B : ℤ) B then discreteGaussianMass σ x else 0)
      (∑ x ∈ Icc (-B : ℤ) B, discreteGaussianMass σ x) :=
    (hasSum_sum_of_ne_finset_zero (s := Icc (-B : ℤ) B) fun _ h => ite_eq_right h).congr_value
      (sum_congr rfl fun _ h => ite_eq_left h)
  have split := (hasSum_le (fun x => by
    have pos := discreteGaussianMass_pos hσ x
    have cover : x ∈ Icc (-B : ℤ) B ∨ (B : ℝ) ≤ |(x : ℝ)| :=
      (le_total |x| B).imp (fun h => mem_Icc.2 (abs_le.1 h)) fun h => by exact_mod_cast h
    split_ifs <;> first | linarith | tauto)
    total (middle.add (total.summable.ite fun x => (B : ℝ) ≤ |(x : ℝ)|).hasSum)).trans
    (add_le_add le_rfl (discreteGaussianMass_tail hσ B.cast_nonneg))
  rw [← le_div_iff₀ (mul_pos hσ sqrt_two_pi_pos)]
  refine (sub_le_iff_le_add.2 split).trans ?_
  rw [sum_div]
  exact sum_le_sum fun x _ =>
    div_le_div_of_nonneg_left (gaussianWeight_pos σ x).le (mul_pos hσ sqrt_two_pi_pos) (le_tsum_gaussianWeight hσ)

/-- Within `t` standard deviations, rounding the argument and the deviation changes the Gaussian function little. -/
theorem gaussianWeight_floor_le {σ S t x : ℝ} (hσ : 1 ≤ σ) (le : σ ≤ S) (near : |(⌊x⌋ : ℝ)| ≤ t * S) :
    (1 - (t + 1) / S) * gaussianWeight σ ⌊x⌋ ≤ gaussianWeight S x := by
  have pos : 0 < σ := by linarith
  have hS : 0 < S := by linarith
  have square : x ^ 2 ≤ (⌊x⌋ : ℝ) ^ 2 + 2 * (t + 1) * S := by
    have h : x ^ 2 ≤ (|(⌊x⌋ : ℝ)| + 1) ^ 2 := sq_le_sq' (by linarith [neg_abs_le (⌊x⌋ : ℝ), Int.floor_le x])
      (by linarith [le_abs_self (⌊x⌋ : ℝ), Int.lt_floor_add_one x])
    linarith [sq_abs (⌊x⌋ : ℝ)]
  generalize (⌊x⌋ : ℝ) = r at *
  have exponent : x ^ 2 / (2 * S ^ 2) ≤ r ^ 2 / (2 * σ ^ 2) + (t + 1) / S :=
    calc x ^ 2 / (2 * S ^ 2) ≤ (r ^ 2 + 2 * (t + 1) * S) / (2 * S ^ 2) :=
          div_le_div_of_nonneg_right square (by positivity)
      _ = r ^ 2 / (2 * S ^ 2) + (t + 1) / S := by field_simp
      _ ≤ r ^ 2 / (2 * σ ^ 2) + (t + 1) / S := by gcongr
  refine (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _) (gaussianWeight_pos σ r).le).trans ?_
  rw [gaussianWeight, gaussianWeight, ← exp_add, exp_le_exp, neg_div, neg_div]
  linarith

theorem mass_wideGaussian_le (t : ℕ) {w M : ℝ} (hM : 1 ≤ M) (wide : M ≤ w / √(2 * π)) (x : ℝ) :
    (1 - ((t + 2) / M + 2 * exp (-t ^ 2 / 2))) * (wideGaussian t w).mass ⌊x⌋ ≤ exp (-π * (x ^ 2 / w ^ 2)) / w := by
  have root := sqrt_two_pi_pos
  obtain ⟨S, rfl⟩ : ∃ S, w = S * √(2 * π) := ⟨_, (div_mul_cancel₀ w root.ne').symm⟩
  rw [wideGaussian]
  rw [mul_div_cancel_right₀ _ root.ne'] at wide ⊢
  have hS : 0 < S := by linarith
  have one : (1 : ℝ) ≤ ⌊S⌋₊ := by exact_mod_cast Nat.le_floor (n := 1) (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ S)
  have le := Nat.floor_le hS.le
  have lt := Nat.lt_floor_add_one S
  generalize ⌊S⌋₊ = σ at *
  have hσ : (0 : ℝ) < σ := by linarith
  have target : exp (-π * (x ^ 2 / (S * √(2 * π)) ^ 2)) = gaussianWeight S x := by
    have := pi_pos
    rw [gaussianWeight, mul_pow, sq_sqrt (by positivity)]
    congr 1
    field_simp
  have tail : gaussianWeight σ (t * σ : ℕ) = exp (-t ^ 2 / 2) := by
    rw [gaussianWeight, Nat.cast_mul]
    congr 1
    field_simp
  have total := le_sum_gaussianWeight hσ (t * σ)
  have weight := gaussianWeight_pos S x
  have weight' := gaussianWeight_pos σ ⌊x⌋
  have sum_pos : 0 < ∑ y ∈ Icc (-(t * σ : ℕ) : ℤ) (t * σ : ℕ), gaussianWeight σ y :=
    sum_pos (fun _ _ => gaussianWeight_pos _ _) ⟨0, mem_Icc.2 (by omega)⟩
  rw [tail] at total
  rw [target, Law.mass, Law.pr_eq, ex_truncatedGaussian]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  generalize ∑ y ∈ Icc (-(t * σ : ℕ) : ℤ) (t * σ : ℕ), gaussianWeight σ y = Z at *
  split_ifs with near
  swap
  · rw [zero_div, mul_zero]
    positivity
  have pointwise := gaussianWeight_floor_le (t := t) (x := x) one le <|
    le_trans (by exact_mod_cast abs_le.2 (mem_Icc.1 near)) (mul_le_mul_of_nonneg_left le t.cast_nonneg)
  have losses : (t + 1) / S + 1 / S ≤ (t + 2) / M := by
    rw [← add_div, add_assoc, one_add_one_eq_two]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) wide
  have rounding : (1 - 1 / S) * S ≤ σ := by rw [sub_mul, div_mul_cancel₀ _ hS.ne']; linarith
  have ha : 0 ≤ (t + 1) / S := by positivity
  have hb : 0 ≤ 1 / S := by positivity
  have hc : 0 ≤ 2 * exp (-(t : ℝ) ^ 2 / 2) := by positivity
  generalize ((t : ℝ) + 1) / S = a, 1 / S = b, 2 * exp (-(t : ℝ) ^ 2 / 2) = c, ((t : ℝ) + 2) / M = d at *
  rcases le_total (1 - (d + c)) 0 with large | small
  · exact (mul_nonpos_of_nonpos_of_nonneg large (by positivity)).trans (by positivity)
  have product : 1 - (d + c) ≤ (1 - a) * ((1 - c) * (1 - b)) := by
    linarith [mul_nonneg ha (add_nonneg hb hc), mul_nonneg (mul_nonneg hb hc) (by linarith : 0 ≤ 1 - a)]
  have hb' : 0 ≤ 1 - b := by linarith
  have hc' : 0 ≤ 1 - c := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ sum_pos (mul_pos hS root)]
  calc (1 - (d + c)) * gaussianWeight σ ⌊x⌋ * (S * √(2 * π))
      ≤ (1 - a) * ((1 - c) * (1 - b)) * gaussianWeight σ ⌊x⌋ * (S * √(2 * π)) := by gcongr
    _ = (1 - a) * gaussianWeight σ ⌊x⌋ * ((1 - c) * ((1 - b) * S * √(2 * π))) := by ring
    _ ≤ gaussianWeight S x * Z := mul_le_mul pointwise (le_trans (by gcongr) total) (by positivity) weight.le

end LatticeGap.LLL
