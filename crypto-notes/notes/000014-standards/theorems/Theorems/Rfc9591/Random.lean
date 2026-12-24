import Theorems.Rfc9591.Protocol
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! RFC 9591, Appendix D. -/
set_option exponentiation.threshold 1000

namespace Standards.Rfc9591

theorem closeToPower_iff (p b : ℕ) : CloseToPower p b ↔ |(p : ℝ) - 2 ^ b| < 2 ^ (b / 2 : ℝ) := by
  rw [← abs_of_pos (Real.rpow_pos_of_pos two_pos _), ← sq_lt_sq, ← Real.rpow_natCast (2 ^ (b / 2 : ℝ)),
    ← Real.rpow_mul zero_le_two, show (b / 2 : ℝ) * (2 : ℕ) = b by push_cast; ring, Real.rpow_natCast]
  rw [CloseToPower, ← Int.cast_lt (R := ℝ)]; push_cast; rfl

private theorem near {p b : ℕ} (h : CloseToPower p b) (hp : 4 ≤ p) : b = p.log2 ∨ b = p.log2 + 1 := by
  obtain _ | _ | b := b
  · rw [CloseToPower, pow_zero] at h; nlinarith [show (4 : ℤ) ≤ p by exact_mod_cast hp]
  · rw [CloseToPower, zero_add, pow_one] at h; nlinarith [show (4 : ℤ) ≤ p by exact_mod_cast hp]
  have one : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have := abs_lt_of_sq_lt_sq' (h.trans_le (show _ ≤ ((2 : ℤ) ^ (b + 1)) ^ 2 by
    rw [pow_succ, pow_succ, pow_succ]; nlinarith)) (by positivity)
  have lo : 2 ^ (b + 1) ≤ p := by zify; ring_nf at *; omega
  have hi : p < 2 ^ (b + 3) := by zify; ring_nf at *; omega
  have := (Nat.le_log2 (by omega)).2 lo; have := (Nat.log2_lt (by omega)).2 hi
  omega

/-- The test can be omitted for the order in 6.1 and 6.2, where no reduction takes place, and for no other. -/
theorem closeToPower_orders (b : ℕ) : (CloseToPower Ed25519.Order b ↔ b = 252) ∧ 2 ^ 252 < Ed25519.Order ∧
    ristretto255.Order = Ed25519.Order ∧ ∀ p ∈ [Ed448.Order, P256.Order, secp256k1.Order], ¬CloseToPower p b := by
  refine ⟨⟨fun h => ?_, by rintro rfl; decide +kernel⟩, by decide +kernel, rfl, fun p hp h => ?_⟩
  · obtain rfl | rfl := near h (by decide +kernel) <;> revert h <;> decide +kernel
  · have : ∀ p ∈ [Ed448.Order, P256.Order, secp256k1.Order],
        4 ≤ p ∧ ¬CloseToPower p p.log2 ∧ ¬CloseToPower p (p.log2 + 1) := by decide +kernel
    obtain ⟨four, a, b⟩ := this p hp
    obtain rfl | rfl := near h four
    exacts [a h, b h]

theorem l_eq (G : Ciphersuite) (h : 1 < G.Order) : l G = ⌈(3 * ⌈Real.logb 2 G.Order⌉₊ / 2 / 8 : ℝ)⌉₊ := by
  have : ⌈Real.logb 2 G.Order⌉₊ = Rfc9380.ceilLog2 G.Order := by
    rw [show Real.logb 2 G.Order = Real.logb (2 : ℕ) G.Order by norm_num, Real.natCeil_logb_natCast,
      Rfc9380.ceilLog2, Nat.log2_eq_log_two]
    refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 ?_) (Nat.succ_le_of_lt ?_)
    · have := Nat.lt_pow_succ_log_self one_lt_two (G.Order - 1); omega
    · have := Nat.le_pow_clog one_lt_two G.Order
      exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  refine eq_of_forall_ge_iff fun c => ?_
  rw [this, Nat.ceil_le, div_div, div_le_iff₀ (by norm_num)]
  norm_cast
  unfold l ceilDiv; omega

/-- The lengths, which are the same if the inner division rounds down. -/
theorem l_suites : let suites := [Ed25519.suite, ristretto255.suite, Ed448.suite, P256.suite, secp256k1.suite]
    suites.map l = [48, 48, 84, 48, 48] ∧
      ∀ G ∈ suites, l G = ceilDiv (3 * Rfc9380.ceilLog2 G.Order / 2) 8 := by decide +kernel

end Standards.Rfc9591
