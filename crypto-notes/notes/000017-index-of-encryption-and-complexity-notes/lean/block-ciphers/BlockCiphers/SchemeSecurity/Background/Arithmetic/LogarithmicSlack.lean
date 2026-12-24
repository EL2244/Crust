import Mathlib
import Foundations.Math.Growth

/-! For all large n, every fixed power of the logarithm is at most n, so any decrease of a rational exponent absorbs an
additive logarithmic term (`slack`). Also, if δ exceeds max(1/2, β/2) for rational δ and β, then some rational lies
strictly between the two (`between`). -/

namespace SizeModel.Implications
open Filter

theorem log_small (C b : ℕ) : ∀ᶠ n : ℕ in atTop, (C * (n.log2 + 1)) ^ b ≤ n := by
  simp only [Nat.log2_eq_log_two]; growth

/-- Any decrease of the exponent absorbs a logarithmic slack. -/
theorem slack (C : Nat) {a b a' b' : Nat} (hb' : 0 < b') (h : a' * b < a * b') :
    ∀ᶠ n : ℕ in atTop, ∀ m, m ^ b' ≤ n ^ a' → (m + C * (n.log2 + 1)) ^ b ≤ n ^ a := by
  have a0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at h
  filter_upwards [log_small (2 * C) b, eventually_gt_atTop (2 ^ (b * b'))] with n h1 h2 m hm
  have n1 : 1 ≤ n := by have := Nat.two_pow_pos (b * b'); omega
  by_cases c : m ≤ C * (n.log2 + 1)
  · have e : m + C * (n.log2 + 1) ≤ 2 * C * (n.log2 + 1) := by rw [Nat.mul_assoc]; omega
    exact Nat.le_trans (Nat.pow_le_pow_left e b) (Nat.le_trans h1 (Nat.le_self_pow (by omega) n))
  · have e : m + C * (n.log2 + 1) ≤ 2 * m := by omega
    refine Nat.le_trans (Nat.pow_le_pow_left e b) ?_
    refine (Nat.pow_le_pow_iff_left (n := b') (by omega)).1 ?_
    have s1 : ((2 * m) ^ b) ^ b' = 2 ^ (b * b') * (m ^ b') ^ b := by
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b' b]
    have s2 : (m ^ b') ^ b ≤ n ^ (a' * b) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hm b
    have s3 : 2 ^ (b * b') * (m ^ b') ^ b ≤ n * n ^ (a' * b) := Nat.mul_le_mul (by omega) s2
    have s4 : n * n ^ (a' * b) ≤ (n ^ a) ^ b' := by
      rw [← Nat.pow_mul, Nat.mul_comm n, ← Nat.pow_succ]; exact Nat.pow_le_pow_right n1 h
    omega

theorem pow_le_log (n c : Nat) : n ^ c ≤ 2 ^ (c * (n.log2 + 1)) := by
  rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_log2_self.le c

/-- There is a rational number lying strictly between max(1/2, β/2) and δ. -/
theorem between {a b a' b' : Nat} (hb : 0 < b) (h2 : b < 2 * a) (h : a' * b < 2 * a * b') :
    ∃ x y, 0 < y ∧ y < 2 * x ∧ x * b < a * y ∧ a' * y < 2 * x * b' := by
  obtain ⟨a, rfl⟩ : ∃ z, a = z + 1 := ⟨a - 1, by omega⟩
  refine ⟨a * (2 * b' + 3) + (2 * b' + 2), b * (2 * b' + 3), Nat.mul_pos hb (by omega), ?_, ?_, ?_⟩
  · have : (b + 1) * (2 * b' + 3) ≤ 2 * (a + 1) * (2 * b' + 3) := Nat.mul_le_mul_right _ h2
    grind
  · grind
  · have : (a' * b + 1) * (2 * b' + 3) ≤ 2 * (a + 1) * b' * (2 * b' + 3) := Nat.mul_le_mul_right _ h
    grind

end SizeModel.Implications
