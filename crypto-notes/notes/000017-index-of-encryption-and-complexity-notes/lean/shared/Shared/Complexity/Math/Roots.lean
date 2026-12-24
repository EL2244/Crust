import Shared.Complexity.Math.Sizes

/-! # Large numbers: integer roots, powers and logarithms -/

noncomputable section

namespace Complexity

/-- Some power of `b` lies between `x` and `b x`. -/
theorem exists_le_pow_le_mul {b x : ℕ} (hb : 1 < b) (hx : 1 ≤ x) : ∃ k, x ≤ b ^ k ∧ b ^ k ≤ b * x :=
  ⟨Nat.log b x + 1, (Nat.lt_pow_succ_log_self hb x).le,
    (pow_succ' _ _).trans_le (Nat.mul_le_mul_left b (Nat.pow_log_le_self b (by omega)))⟩

/-- If `u ≥ B ≥ 2`, then `u` is bounded by the square of the largest power of `B` not exceeding `u`. -/
theorem le_pow_two_mul_log {B u : ℕ} (hB : 1 < B) (hu : B ≤ u) : u ≤ B ^ (2 * Nat.log B u) :=
  (Nat.lt_pow_succ_log_self hB u).le.trans (Nat.pow_le_pow_right hB.le (by have := Nat.log_pos hB hu; omega))

theorem le_nthRoot_pow_two_mul {k t : ℕ} (hk : 0 < k) (two : 2 ≤ k.nthRoot t) : t ≤ k.nthRoot t ^ (2 * k) :=
  (Nat.lt_pow_nthRoot_add_one hk.ne' t).le.trans (pow_le_pow_mul (by nlinarith) k)

/-- If `t` is large, then so is its integer `k`-th root `u`, and `u ^ k ≤ t ≤ u ^ (2 * k)` holds. -/
theorem nthRoot_bounds {k u₀ t : ℕ} (hk : 0 < k) (ht : (u₀ + 2) ^ k ≤ t) :
    u₀ ≤ k.nthRoot t ∧ k.nthRoot t ^ k ≤ t ∧ t ≤ k.nthRoot t ^ (2 * k) :=
  have large := (Nat.le_nthRoot_iff hk.ne').2 ht
  ⟨by omega, Nat.pow_nthRoot_le (.inl hk.ne'), le_nthRoot_pow_two_mul hk (by omega)⟩

/-- For large `t` there is a large `u` such that `u ^ k ≤ t ≤ u ^ (2 * k)`. -/
theorem exists_root {k : ℕ} (hk : 0 < k) (u₀ : ℕ) :
    ∃ t₀, ∀ t ≥ t₀, ∃ u ≥ u₀, u ^ k ≤ t ∧ t ≤ u ^ (2 * k) :=
  ⟨_, fun _ ht => ⟨_, nthRoot_bounds hk ht⟩⟩

end Complexity
