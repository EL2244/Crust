import DegreeFalls.Guessing.Asymptotic.Range
import DegreeFalls.Guessing.Recursion

/-!
# The sufficient condition in the range of Theorem 9.3

As in the paper, the variables `x` come in `p` groups of `d = 6b`, and each unit of degree gets `A + 1` variables `y`.
Then `pb` is at least about `5K / 36`, and `A` is about `3M / K`. Each group takes about `5bA / 2` forms, which makes
`25M / 24` in all. We keep `M / 50` of the surplus as spare forms.
-/

namespace DegreeFalls.MinRank

/-- A bound for the last factor of `R`. -/
theorem add_one_pow_le_two_pow (n : ℕ) {b : ℕ} (pos : 0 < b) : (n + 1) ^ b ≤ 2 ^ (b ^ 2 + n) :=
  calc (n + 1) ^ b ≤ (b * (n / b + 1)) ^ b := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) b
    _ ≤ (2 ^ b * 2 ^ (n / b)) ^ b := Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self) b
    _ = 2 ^ (b ^ 2 + n / b * b) := by ring
    _ ≤ 2 ^ (b ^ 2 + n) := Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (Nat.div_mul_le_self n b) _)

namespace InRange
variable {M K r a b : ℕ} (h : InRange M K r)
include h

/-- Since `ab` is at most about `K / 36`, setting `a` groups aside leaves `p` groups with `pb ≳ 5K / 36`. -/
theorem exists_groups (pos : 0 < b) (sum : 1000 * (a + b) ≤ 1001 * topDegree M K r) :
    ∃ p, (p + a) * (6 * b) ≤ K - costExponent M K r ∧ 138 * K ≤ 1000 * (p * b) := by
  have few := h.costExponent_le
  have product : 359 * (a * b) ≤ 10 * K := by
    linarith [four_mul_le_sq_add a b, Nat.pow_le_pow_left sum 2, h.sq_topDegree_le, Nat.zero_le (a * b)]
  have small : 10 ^ 6 * b ≤ K := by
    linarith [Nat.mul_le_mul_right (topDegree M K r) h.large_topDegree, h.sq_topDegree_le, a.zero_le]
  obtain ⟨g, fit, full⟩ : ∃ g, 6 * (g * b) ≤ K - costExponent M K r ∧ K - costExponent M K r < 6 * (g * b) + 6 * b :=
    ⟨(K - costExponent M K r) / (6 * b), by linarith [Nat.div_mul_le_self (K - costExponent M K r) (6 * b)],
      by linarith [Nat.lt_mul_div_succ (K - costExponent M K r) (show 0 < 6 * b by omega)]⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_right (show a * b ≤ g * b by omega) pos)
  refine ⟨p, by linarith, ?_⟩
  rw [add_mul] at full
  omega

/-- Each unit of degree gets about `3M / K` variables `y`. -/
theorem exists_share (pos : 0 < b) (sum : 1000 * (a + b) ≤ 1001 * topDegree M K r) :
    ∃ A, (A + 1) * (a + b) ≤ r - costExponent M K r ∧ 299 * M ≤ 100 * (K * A) := by
  have few := h.costExponent_le
  obtain ⟨g, fit, full⟩ : ∃ g, g * (a + b) ≤ r - costExponent M K r ∧ r - costExponent M K r < (a + b) * (g + 1) :=
    ⟨_, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  have share : 2997 * M ≤ 1001 * (K * (g + 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < topDegree M K r by omega)
    calc topDegree M K r * (2997 * M) = 999 * (topDegree M K r * (3 * M)) := by ring
      _ ≤ 999 * (K * r) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = K * (999 * r) := by ring
      _ ≤ K * (1000 * ((a + b) * (g + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by linarith [Nat.mul_le_mul_right (K * (g + 1)) sum]
  have := h.few_matrices
  have := h.pos
  cases g with
  | zero => omega
  | succ A => exact ⟨A, fit, by linarith⟩

/-- The condition (10.2) holds, with spare forms, a little beyond the total degree `Kr / (3M)`. The excess goes to `b`,
so that `a` is at most a constant times `b`. -/
theorem sufficient (ha : a ≤ topDegree M K r) (sum : a + b = topDegree M K r + topDegree M K r / 1000) :
    Sufficient (M + M / 50) (K - costExponent M K r) (K - costExponent M K r) (r - costExponent M K r)
      (r - costExponent M K r) a a b b := by
  have large := h.large_topDegree
  have few := h.few_matrices
  obtain ⟨p, hm, groups⟩ := h.exists_groups (a := a) (b := b) (by omega) (by omega)
  obtain ⟨A, hn, share⟩ := h.exists_share (a := a) (b := b) (by omega) (by omega)
  have : 10 ^ 7 ≤ A := Nat.le_of_mul_le_mul_left (by omega) h.sizes_pos.1
  -- Each group takes `b B` forms, where `B` is a little below `5A / 2`.
  obtain ⟨B, below, near⟩ : ∃ B, 2 * B + 2002 ≤ 5 * A ∧ 249 * A ≤ 100 * B := ⟨249 * A / 100 + 1, by omega, by omega⟩
  refine sufficient_of_le (6 * b) p (b * B) A ?_ ((Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans hm) hn ?_
  · linarith [Nat.mul_le_mul_right B groups, Nat.mul_le_mul_left K near, Nat.div_mul_le_self M 50, M.zero_le]
  · rw [show 6 * b - b = 5 * b by omega]
    linarith [Nat.mul_le_mul_left b below, show a ≤ 1001 * b by omega]

end InRange
end DegreeFalls.MinRank
