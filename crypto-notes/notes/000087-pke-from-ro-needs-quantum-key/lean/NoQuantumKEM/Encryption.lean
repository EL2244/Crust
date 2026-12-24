import NoQuantumKEM.Encryption.Adversary
import NoQuantumKEM.Encryption.Classical
import Shared.LinearAlgebra.Growth

/-!
# No encryption from a random oracle

Corollary 11.2(a). The folder `Encryption` has the adversaries for one scheme. What is left is to see that their numbers
of queries are polynomials in the security parameter.
-/

namespace NoQuantumKEM
open Shared Shared.Quantum

/-- **Corollary 11.2(a).** -/
theorem no_encryption_from_random_oracle : NoEncryptionFromRandomOracle := by
  rintro X Y _ scheme P ⟨s, s_poly, size⟩ P_poly
  obtain ⟨C, adversary⟩ := exists_adversary
  choose Φ costs guesses using fun κ => adversary _ _ (scheme κ) (s κ) (P κ + 1) (size κ) (Nat.succ_pos _)
  choose A queries run using costs
  refine ⟨A, PolyBounded.mono (by fun_prop) queries, fun κ pos => ?_⟩
  have loss : 1 / ((P κ + 1 : ℕ) : ℝ) ≤ 1 / P κ := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (by simp)
  simp only [fun H => funext (run κ H)]
  linarith [guesses κ]

/-- **Corollary 11.2(a), for classical ciphertexts.** -/
theorem classical_attack_on_classical_ciphertexts : ClassicalAttackOnClassicalCiphertexts := by
  rintro X Y _ scheme P length ⟨s, s_poly, size⟩ P_poly diagonal length_poly short
  obtain ⟨C, adversary⟩ := exists_adversary
  choose Φ costs guesses using fun κ => adversary _ _ (scheme κ) (s κ) (3 * P κ + 1) (size κ) (Nat.succ_pos _)
  choose T depth close using fun κ => (scheme κ).exists_classical_adversary (P := 3 * P κ + 1) (diagonal κ) (short κ)
    ((costs κ).mono (Nat.le_add_right _ 1)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  refine ⟨T, _, ?_, depth, fun κ pos => ?_⟩
  · fun_prop
  have P_pos : (0 : ℝ) < P κ := Nat.cast_pos.2 pos
  have loss : 1 / ((3 * P κ + 1 : ℕ) : ℝ) ≤ 1 / (3 * P κ) := one_div_le_one_div_of_le (by positivity) (by simp)
  have thirds : 1 / (P κ : ℝ) = 3 * (1 / (3 * P κ)) := by field_simp
  linarith [guesses κ, close κ]

end NoQuantumKEM
