import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # From a bound on power sums to a bound on the roots -/
namespace HashToGroup.Proof.Weil

/-- A number whose powers grow at most like `C r^j` is at most `r`. -/
theorem le_of_pow_le {a r C : ℝ} (hr : 0 < r) (h : ∀ j, 1 ≤ j → a ^ j ≤ C * r ^ j) : a ≤ r := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < a / r := (one_lt_div hr).2 hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt h1
  obtain ⟨j, hj⟩ := ((ht.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 1)).exists
  have h2 := h j hj.2
  have h3 := hj.1
  rw [div_pow, lt_div_iff₀ (pow_pos hr j)] at h3
  linarith

theorem norm_le_of_sums {a b : ℂ} {r C : ℝ} (hr : 0 < r)
    (h : ∀ j, 1 ≤ j → ‖a ^ j + b ^ j‖ ≤ C * r ^ j) : ‖a‖ ≤ r := by
  have hab : ‖a‖ * ‖b‖ ≤ r ^ 2 := by
    apply le_of_pow_le (C := C ^ 2 + |C|) (by positivity)
    intro j hj
    have e : (2 : ℂ) * (a * b) ^ j = (a ^ j + b ^ j) ^ 2 - (a ^ (2 * j) + b ^ (2 * j)) := by
      rw [mul_pow, mul_comm 2 j, pow_mul, pow_mul]; ring
    have h1 := h j hj
    have h2 := h (2 * j) (by omega)
    have h3 : ‖(2 : ℂ) * (a * b) ^ j‖ ≤ ‖a ^ j + b ^ j‖ ^ 2 + ‖a ^ (2 * j) + b ^ (2 * j)‖ := by
      rw [e]; refine (norm_sub_le _ _).trans ?_; rw [norm_pow]
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_two] at h3
    have h4 : ‖a ^ j + b ^ j‖ ^ 2 ≤ (C * r ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : (r ^ 2) ^ j = r ^ (2 * j) := (pow_mul r 2 j).symm
    have h6 : (C * r ^ j) ^ 2 = C ^ 2 * r ^ (2 * j) := by rw [mul_pow, ← pow_mul, mul_comm j 2]
    have h7 : C * r ^ (2 * j) ≤ |C| * r ^ (2 * j) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h8 : 0 ≤ (‖a‖ * ‖b‖) ^ j := by positivity
    rw [h5]
    nlinarith
  by_contra hlt
  push Not at hlt
  have hb : ‖b‖ ≤ r := by
    by_contra hb
    push Not at hb
    nlinarith
  refine absurd (le_of_pow_le (a := ‖a‖) (C := C + 1) hr ?_) (not_le.2 hlt)
  intro j hj
  have h1 : ‖a ^ j‖ ≤ ‖a ^ j + b ^ j‖ + ‖b ^ j‖ := by
    have := norm_sub_le (a ^ j + b ^ j) (b ^ j)
    simpa using this
  rw [norm_pow, norm_pow] at h1
  have h2 : ‖b‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hb j
  have := h j hj
  linarith

theorem bound_of_newton (A T : ℕ → ℂ) (h0 : A 0 = 1) (h3 : ∀ n, 3 ≤ n → A n = 0)
    (hN : ∀ n : ℕ, (n : ℂ) * A n = ∑ k ∈ Finset.range n, T (k + 1) * A (n - 1 - k))
    (r C : ℝ) (hr : 0 < r) (hb : ∀ j, 1 ≤ j → ‖T (2 * j)‖ ≤ C * (r ^ 2) ^ j) : ‖T 1‖ ≤ 2 * r := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A 1 ^ 2 - 4 * A 2) (n := 2) (by norm_num)
  set α := (-A 1 + s) / 2 with hα
  set β := (-A 1 - s) / 2 with hβ
  have hsum : α + β = -A 1 := by rw [hα, hβ]; ring
  have hprod : α * β = A 2 := by rw [hα, hβ]; linear_combination (-1 / 4 : ℂ) * hs
  have e1 : T 1 = A 1 := by
    have := hN 1
    simp [h0] at this
    exact this.symm
  have e2 : T 2 = 2 * A 2 - A 1 ^ 2 := by
    have := hN 2
    simp [Finset.sum_range_succ, h0, e1] at this
    linear_combination -this
  have e3 : ∀ k, T (k + 3) + T (k + 2) * A 1 + T (k + 1) * A 2 = 0 := by
    intro k
    have := hN (k + 3)
    rw [h3 _ (by omega), mul_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero] at this
    · have a1 : k + 3 - 1 - k = 2 := by omega
      have a2 : k + 3 - 1 - (k + 1) = 1 := by omega
      have a3 : k + 3 - 1 - (k + 2) = 0 := by omega
      rw [a1, a2, a3, h0] at this
      linear_combination -this
    · intro i hi
      rw [h3 _ (by have := Finset.mem_range.1 hi; omega), mul_zero]
  have key : ∀ k, T (k + 1) = -(α ^ (k + 1) + β ^ (k + 1)) ∧ T (k + 2) = -(α ^ (k + 2) + β ^ (k + 2)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [e1]; linear_combination hsum, ?_⟩
      rw [e2]
      linear_combination (α + β - A 1) * hsum - 2 * hprod
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have := e3 k
      rw [ih.1, ih.2, ← hprod, show A 1 = -(α + β) by rw [hsum]; ring] at this
      show T (k + 3) = -(α ^ (k + 3) + β ^ (k + 3))
      linear_combination this
  have hT : ∀ j, 1 ≤ j → ‖(α ^ 2) ^ j + (β ^ 2) ^ j‖ ≤ C * (r ^ 2) ^ j := by
    intro j hj
    have h := hb j hj
    obtain ⟨k, hk⟩ : ∃ k, 2 * j = k + 1 := ⟨2 * j - 1, by omega⟩
    rw [hk, (key k).1, norm_neg, ← hk] at h
    rwa [← pow_mul, ← pow_mul]
  have ha := norm_le_of_sums (by positivity) hT
  have hb' := norm_le_of_sums (a := β ^ 2) (b := α ^ 2) (r := r ^ 2) (C := C) (by positivity)
    (fun j hj => by rw [add_comm]; exact hT j hj)
  rw [norm_pow] at ha hb'
  have ha1 : ‖α‖ ≤ r := (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ha
  have hb1 : ‖β‖ ≤ r := (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 hb'
  have := (key 0).1
  simp only [zero_add, pow_one] at this
  rw [this, norm_neg]
  linarith [norm_add_le α β]

end HashToGroup.Proof.Weil
