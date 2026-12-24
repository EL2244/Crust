import Foundations.Math.Growth

/-! # Large numbers: integer roots, powers and logarithms -/

noncomputable section

namespace Pke

open Filter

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

/-- For large `t` there is a large prime `u` such that `u ^ k ≤ t ≤ u ^ (2 * k)`, by Bertrand's postulate. -/
theorem exists_prime_root {k : ℕ} (hk : 0 < k) (u₀ : ℕ) :
    ∃ t₀, ∀ t ≥ t₀, ∃ u ≥ u₀, u.Prime ∧ u ^ k ≤ t ∧ t ≤ u ^ (2 * k) := by
  refine ⟨(u₀ ^ 2 + 400) ^ k, fun t ht => ?_⟩
  have hv := (Nat.le_nthRoot_iff hk.ne').2 ht
  have h₁ : k.nthRoot t ^ k ≤ t := Nat.pow_nthRoot_le (.inl hk.ne')
  have h₂ := Nat.lt_pow_nthRoot_add_one hk.ne' t
  generalize k.nthRoot t = v at hv h₁ h₂
  obtain ⟨p, hp, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (v / 2) (by omega)
  have h₃ : p ≤ v := by omega
  have h₄ : 2 * p ≤ p ^ 2 := sq p ▸ Nat.mul_le_mul_right p hp.two_le
  exact ⟨p, Nat.le_of_not_lt fun lt => by have := Nat.pow_le_pow_left lt.le 2; omega, hp,
    (Nat.pow_le_pow_left h₃ k).trans h₁, h₂.le.trans (pow_le_pow_mul (by omega) k)⟩

/-- For large `t`, a fixed power of the logarithm of a fixed power of `t` does not exceed `t`. -/
theorem log_pow_pow_le (d A : ℕ) : ∃ t₀, ∀ t ≥ t₀, (Nat.log 2 (t ^ A) + 2) ^ d ≤ t :=
  eventually_atTop.1 (by growth)

end Pke
