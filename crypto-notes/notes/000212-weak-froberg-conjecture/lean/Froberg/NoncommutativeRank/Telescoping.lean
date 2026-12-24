import Mathlib
/-!
# From second differences to the diagonal

A function k(p, q) grows by at most b along a diagonal step, except for a multiple of its mixed second difference.
Summed over J neighbouring diagonals, these differences telescope to a bounded quantity. So on average k grows by at
most b + O(1/J) in each step.
-/
namespace Froberg.Dual

/-- Such a function, if it is monotone and has bounded increments, satisfies k(ρ, ρ) ≤ ρ (b + ε) for some ρ. -/
theorem square_bound_of_differences (k : ℕ → ℕ → ℝ) {t b ε : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hε : 0 < ε)
    (start : ∀ q, k 0 q ≤ 0) (rows : ∀ p q, k p (q + 1) ≤ k p q) (columns : ∀ p q, k p q ≤ k (p + 1) q)
    (increment : ∀ p q, k (p + 1) q ≤ k p q + t)
    (diagonal : ∀ p q, k (p + 1) (q + 1) ≤ k p q + b + t * (k (p + 1) q + k p (q + 1) - k p q - k (p + 1) (q + 1))) :
    ∃ ρ : ℕ, 0 < ρ ∧ k ρ ρ ≤ ρ * (b + ε) := by
  -- One step along J neighbouring diagonals, and then p steps.
  have step (p J : ℕ) : ∑ j ∈ Finset.range J, k (p + 1) (p + 1 + j) ≤
      ∑ j ∈ Finset.range J, k p (p + j) + J * b + t * (t - k (p + 1) (p + J) + k p (p + J)) := by
    induction J with
    | zero => simpa using mul_nonneg ht (by linarith [increment p p] : 0 ≤ t - k (p + 1) p + k p p)
    | succ J ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, Nat.add_right_comm p 1 J, ← Nat.add_assoc p J 1]
      linarith [diagonal p (p + J)]
  have steps (J p : ℕ) : ∑ j ∈ Finset.range J, k p (p + j) ≤ p * (J * b + t * t) := by
    induction p with
    | zero => simpa using Finset.sum_nonpos fun j _ => start j
    | succ p ih =>
      rw [Nat.cast_succ]
      linarith [step p J, mul_le_mul_of_nonneg_left (columns p (p + J)) ht]
  -- The last of these diagonals has the smallest value, and is close to the main diagonal.
  have last (p J : ℕ) : J * k p (p + J) ≤ ∑ j ∈ Finset.range J, k p (p + j) := by
    simpa using (Finset.range J).card_nsmul_le_sum (fun j => k p (p + j)) (k p (p + J)) fun j hj =>
      antitone_nat_of_succ_le (rows p) (by grind)
  have close (p q J : ℕ) : k (p + J) q ≤ k p q + J * t := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc p J 1]
      linarith [increment (p + J) q]
  obtain ⟨J, hJ⟩ := exists_nat_gt ((t * t + t) / ε)
  have hJ0 : (0 : ℝ) < J := (div_nonneg (add_nonneg (mul_nonneg ht ht) ht) hε.le).trans_lt hJ
  rw [div_lt_iff₀ hε] at hJ
  refine ⟨J * J + J, Nat.add_pos_right _ (Nat.cast_pos.1 hJ0), ?_⟩
  have far : k (J * J) (J * J + J) ≤ J * (J * b + t * t) := le_of_mul_le_mul_left
    ((last (J * J) J).trans ((steps J (J * J)).trans_eq (by rw [Nat.cast_mul, mul_assoc]))) hJ0
  rw [Nat.cast_add, Nat.cast_mul]
  linarith [close (J * J) (J * J + J) J, mul_le_mul_of_nonneg_left hJ.le hJ0.le,
    mul_nonneg hJ0.le (add_nonneg hb hε.le)]

end Froberg.Dual
