import LogDepthKeys.Security.Hidden

/-!
# Theorem 1.1 from Theorem 6.1

The protocol for the size `n` is that of the universal function for `u = ⌊log n⌋`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

theorem inv_two_pow_natLog_sq_le {n : ℕ} (hn : 3 ≤ Nat.log 2 n) :
    1 / 2 ^ Nat.log 2 n ^ 2 ≤ (n : ℝ) ^ (-logb 2 n / 2) := by
  have positive : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  have three : (3 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hn
  calc _ = (2 : ℝ) ^ (-((Nat.log 2 n ^ 2 : ℕ) : ℝ)) := by rw [rpow_neg two_pos.le, rpow_natCast, one_div]
    _ ≤ 2 ^ (logb 2 n * (-logb 2 n / 2)) := rpow_le_rpow_of_exponent_le one_le_two (by
      push_cast
      nlinarith [natLog_two_le_logb n, logb_lt_natLog_two_add_one n])
    _ = _ := by rw [rpow_mul two_pos.le, two_rpow_logb positive]

/-- The protocols of Theorem 1.1. They disguise every function that is slightly too deep for `NC¹`. -/
theorem Reduction.exists_protocols (reduction : Reduction) :
    ∃ c > (0 : ℝ), ∃ P : ℕ → Protocol, IsLogDepthKeyAgreement P ∧ DisguisesAll c fun n => (P n).session := by
  obtain ⟨c, hc, C, protocols⟩ := reduction
  have each : ∀ᶠ n : ℕ in atTop, ∃ P : Protocol,
      (P.size ≤ n ^ (C + 7) ∧ P.DepthAtMost ((C + 7 : ℕ) * logb 2 n) ∧
        P.messages ≤ (C + 7 : ℕ) * logb 2 n ^ (0.01 : ℝ) ∧ P.error ≤ (n : ℝ) ^ (-logb 2 n / 2)) ∧
      (∃ (m : ℕ) (f : Str m → F2), IsUniversal c (Nat.log 2 n) f ∧ Disguises P.session f (1 / 2 ^ Nat.log 2 n ^ 2)) ∧
      ∃ E, HasCircuit E (n ^ C) (C * logb 2 n ^ (1.01 : ℝ)) ∧
        1 / 2 - (n : ℝ) ^ (-logb 2 n / 2) ≤ advantage P.session E := by
    have log := Nat.tendsto_log_atTop one_lt_two
    filter_upwards [log.eventually protocols, log.eventually (exists_universal hc), log.eventually_ge_atTop 3,
      eventually_ge_atTop 1] with n protocols ⟨ℓ, f, circuit, universal⟩ hu hn
    obtain ⟨P, ⟨size, depth, messages, error⟩, disguises, E, attack, wins⟩ := protocols ℓ f circuit
    have floor := natLog_two_le_logb n
    have small := inv_two_pow_natLog_sq_le hu
    refine ⟨P, ⟨?_, depth.mono ?_, ?_, error.trans small⟩, ⟨ℓ, f, universal, disguises⟩,
      E, attack.mono (two_pow_natLog_le_pow hn C) (by gcongr), by linarith⟩
    · exact (size.trans (two_pow_natLog_le_pow hn C)).trans (Nat.pow_le_pow_right hn (by omega))
    · exact mul_le_mul (Nat.cast_le.2 (by omega)) floor (by positivity) (by positivity)
    · have one : 1 ≤ (Nat.log 2 n : ℝ) ^ (0.01 : ℝ) := one_le_rpow (Nat.one_le_cast.2 (by omega)) (by norm_num)
      calc _ ≤ (7 : ℕ) * (Nat.log 2 n : ℝ) ^ (0.01 : ℝ) := by push_cast; linarith
        _ ≤ _ := by gcongr; omega
  obtain ⟨P, hP⟩ := each.choice
  have disguises : DisguisesAll c fun n => (P n).session := hP.mono fun _ h => h.2.1
  exact ⟨c, hc, P, ⟨⟨_, hP.mono fun _ h => h.1⟩, disguises.hidden hc, ⟨_, hP.mono fun _ h => h.2.2⟩⟩, disguises⟩

theorem Reduction.keyAgreement (reduction : Reduction) : KeyAgreement :=
  let ⟨_, _, P, hP, _⟩ := reduction.exists_protocols
  ⟨P, hP⟩

end LogDepthKeys
