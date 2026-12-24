import Froberg.GrowthOfQuotients.AdmissibleModules
/-!
# Finite differences in place of the derivative

The paper lets μ tend to 1 + εσ through points at which the convex function β is differentiable. Instead, we sum an
inequality with difference quotients over closely spaced points just above 1 + εσ, so that the differences telescope.
-/
namespace Froberg.Dual

/-- A nonincreasing Lipschitz function with B(μ) ≤ α - (1 + τ - μ) B'(μ), in the sense of finite differences, has
B(1 + τ) ≤ α. -/
theorem le_of_finite_differences (B : ℝ → ℝ) {L τ α : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (anti : ∀ μ μ', 0 ≤ μ → μ ≤ μ' → B μ' ≤ B μ) (lip : ∀ μ μ', 0 ≤ μ → μ ≤ μ' → B μ ≤ B μ' + (μ' - μ) * L)
    (ineq : ∀ μ h, 1 ≤ μ → 0 < h → h ≤ 1 → h * B μ ≤ h * α + (1 - μ) * (B μ - B (μ + h)) + τ * (B (μ - h) - B μ)) :
    B (1 + τ) ≤ α := by
  refine le_of_small ((τ + 1) * L) fun δ hδ => ?_
  -- Take J steps of length h = t², where t = 1/J is at most δ.
  obtain ⟨J, t, t_pos, t_le_one, small, inverse⟩ : ∃ (J : ℕ) (t : ℝ), 0 < t ∧ t ≤ 1 ∧ t ≤ δ ∧ J * t = 1 := by
    obtain ⟨J, pos, hJ⟩ := Real.exists_nat_pos_inv_lt hδ
    exact ⟨J, (J : ℝ)⁻¹, by positivity, J.cast_inv_le_one, hJ.le, by field_simp⟩
  obtain ⟨h, square, h_pos, h_le_one, length⟩ : ∃ h : ℝ, h = t * t ∧ 0 < h ∧ h ≤ 1 ∧ J * h = t :=
    ⟨_, rfl, mul_pos t_pos t_pos, (mul_le_of_le_one_left t_pos.le t_le_one).trans t_le_one,
      by rw [← mul_assoc, inverse, one_mul]⟩
  -- Let `drop x` be the amount by which B falls in the step that ends at 1 + τ + x.
  let drop (x : ℝ) := B (1 + τ + x - h) - B (1 + τ + x)
  have step (x : ℝ) (nonneg : 0 ≤ x) (le : x ≤ t) : h * (B (1 + τ) - t * L - α) ≤ τ * (drop x - drop (x + h)) := by
    have close : B (1 + τ) - t * L ≤ B (1 + τ + x) := by
      linarith [lip (1 + τ) (1 + τ + x) (by linarith) (by linarith), mul_le_mul_of_nonneg_right le hL]
    have falls := anti (1 + τ + x) (1 + τ + x + h) (by linarith) (by linarith)
    simp only [drop, ← add_assoc, add_sub_cancel_right]
    linarith [ineq (1 + τ + x) h (by linarith) h_pos h_le_one, mul_le_mul_of_nonneg_left close h_pos.le,
      mul_nonneg nonneg (sub_nonneg.2 falls)]
  have sum (j : ℕ) (hj : j ≤ J) : j * h * (B (1 + τ) - t * L - α) ≤ τ * (drop 0 - drop (j * h)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have le : j * h ≤ t := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h_pos.le).trans_eq length
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih (by omega), step (j * h) (mul_nonneg j.cast_nonneg h_pos.le) le]
  -- What is left on the right is of order t², against a total length t.
  have ends : drop 0 - drop t ≤ h * L := by
    simp only [drop, add_zero]
    linarith [anti (1 + τ + t - h) (1 + τ + t) (by linarith) (by linarith),
      lip (1 + τ - h) (1 + τ) (by linarith) (by linarith)]
  have total := calc
    t * (B (1 + τ) - t * L - α) ≤ τ * (drop 0 - drop t) := by simpa only [length] using sum J le_rfl
    _ ≤ τ * (h * L) := mul_le_mul_of_nonneg_left ends hτ
    _ = t * (τ * t * L) := by rw [square]; ring
  linarith [le_of_mul_le_mul_left total t_pos,
    mul_le_mul_of_nonneg_right small (mul_nonneg (add_nonneg hτ zero_le_one) hL)]

end Froberg.Dual
