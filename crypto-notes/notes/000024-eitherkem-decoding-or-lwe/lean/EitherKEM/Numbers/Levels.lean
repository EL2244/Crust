import EitherKEM.Definitions.Usage
import OneInstance.Scheme.Loss
/-!
# What Section 12 needs to know about the parameter sets

Here the numbers of the three sets are substituted. The last theorem says where the assumed costs of LWE come from.
-/
noncomputable section
namespace EitherKEM.Numbers
open ShannonKEM.KEM OneInstance
set_option exponentiation.threshold 600
variable {L : Level} {W : AssumedCosts} {J : ℕ}

theorem d_eq : ∀ L ∈ levels, L.d = 2 ^ 39 ∨ L.d = 2 ^ 40 ∨ L.d = 2 ^ 41 := by decide +kernel

/-- ShannonKEM's quantum theorem charges far less than `d` for a ciphertext. -/
theorem shannon_d_eq : ∀ L ∈ levels, L.shannon.d = L.d / 256 := by decide +kernel

/-- Keys and messages are much longer than the security level. -/
theorem lengths : ∀ L ∈ levels, L.shannon.lam ≤ 272 ∧ L.shannon.lam + 48 ≤ L.κ ∧ L.shannon.lam + 105 ≤ L.lwe.m := by
  decide +kernel

/-- The costs of Grover's search, against that of classical key search. -/
theorem grover : ∀ L ∈ levels, L.shannon.η ≤ L.shannon.lam + 14 ∧ L.shannon.twoβ ≤ L.shannon.lam + 25 ∧
    143 ≤ L.shannon.lam := by decide +kernel

theorem assumed_le : ∀ L ∈ levels, ∀ W ∈ L.assumed,
    W.ciphertexts ≤ 2 ^ 20 ∧ 2 ^ W.lwe ≤ L.lwe.Wmax ∧ 2 ^ W.quantumLWE ≤ L.lwe.Wmax := by decide +kernel

private theorem cases (listed : L ∈ levels) : L = level1 ∨ L = level3 ∨ L = level5 := by
  simpa only [levels, List.mem_cons, List.not_mem_nil, or_false] using listed

theorem δ₁_le (listed : L ∈ levels) : 2 ^ L.shannon.lam * L.δ₁ ≤ 2 ^ 9 := by
  rcases cases listed with rfl | rfl | rfl <;>
    norm_num [level1, level3, level5, quantumLevel1, quantumLevel3, quantumLevel5]

theorem δ₂_le (listed : L ∈ levels) : 2 ^ L.shannon.lam * L.δ₂ ≤ (1 / 32) ^ 2 := by
  rcases cases listed with rfl | rfl | rfl <;> numerical

theorem ρ_pow_le (listed : L ∈ levels) : L.lwe.ρ ^ L.lwe.ℓ ≤ 8 := by
  rcases cases listed with rfl | rfl | rfl
  exacts [ρ₁_pow_le.trans (by numerical), ρ₂_pow_le.trans (by numerical), ρ₃_pow_le.trans (by numerical)]

theorem Φ_nonneg (listed : L ∈ levels) : 0 ≤ L.Φ J := by
  refine mul_nonneg (mul_nonneg (pow_nonneg L.lwe.ρ_nonneg _) (sq_nonneg _)) ?_
  rcases cases listed with rfl | rfl | rfl <;> exact Real.rpow_nonneg zero_le_two _

private theorem Φ_le {a b : ℝ} (ties : L.lwe.ρ ^ L.lwe.ℓ ≤ 2 ^ a) (loss : L.lwe.Λ = 2 ^ b) {c : ℝ}
    (both : (2 : ℝ) ^ (a + b) ≤ c) (root : ℕ) (few : J ≤ root ^ 2) : L.Φ J ≤ c * (L.ℓA + ℓB * root) ^ 2 := by
  have : √J ≤ root := Real.sqrt_le_iff.2 ⟨root.cast_nonneg, by exact_mod_cast few⟩
  have product : L.lwe.ρ ^ L.lwe.ℓ * 2 ^ b ≤ c := le_trans
    (mul_le_mul_of_nonneg_right ties (Real.rpow_nonneg zero_le_two _)) ((Real.rpow_add two_pos a b).ge.trans both)
  rw [Level.Φ, loss, mul_right_comm]
  exact mul_le_mul product (by gcongr) (sq_nonneg _) ((Real.rpow_nonneg zero_le_two _).trans both)

/-- A bound on the query depth of a quantum attacker who cannot afford key search. -/
def maxRounds (L : Level) : ℝ := 2 ^ (L.shannon.lam / 2 - 5)

theorem le_maxRounds (listed : L ∈ levels) : 2 ^ 66 ≤ maxRounds L :=
  pow_le_pow_right₀ one_le_two (by have := grover L listed; omega)

/-- **The assumed costs of LWE.** The classical cost covers key search, the loss Φ and ten more bits. The quantum cost
also covers the query depth. -/
theorem assumed_costs (listed : L ∈ levels) (assumed : W ∈ L.assumed) (few : J ≤ W.ciphertexts) :
    1070 * (2 ^ L.shannon.lam * L.Φ J) ≤ 2 ^ W.lwe ∧
      5500 * maxRounds L * (2 ^ L.shannon.lam * L.Φ J) ≤ 2 ^ W.quantumLWE := by
  have enough {Φ : ℝ} (le : L.Φ J ≤ Φ) (h : 1070 * (2 ^ L.shannon.lam * Φ) ≤ 2 ^ W.lwe ∧
      5500 * 2 ^ (L.shannon.lam / 2 - 5) * (2 ^ L.shannon.lam * Φ) ≤ 2 ^ W.quantumLWE) :=
    And.intro (le_trans (by gcongr : 1070 * (2 ^ L.shannon.lam * L.Φ J) ≤ _) h.1)
      (le_trans (by gcongr : 5500 * 2 ^ (L.shannon.lam / 2 - 5) * (2 ^ L.shannon.lam * L.Φ J) ≤ _) h.2)
  have Φ₁ := Φ_le (L := level1) (J := J) ρ₁_pow_le (b := 24.04) rfl (c := 1.816 * 2 ^ 24) (by numerical)
  have Φ₃ := Φ_le (L := level3) (J := J) ρ₂_pow_le (b := 20.30) rfl (c := 1.906 * 2 ^ 21) (by numerical)
  have Φ₅ := Φ_le (L := level5) (J := J) ρ₃_pow_le (b := 20.65) rfl (c := 1.454 * 2 ^ 23) (by numerical)
  rcases cases listed with rfl | rfl | rfl <;> rcases List.mem_pair.1 assumed with rfl | rfl
  · exact enough (Φ₁ 1 few) (by norm_num [Level.ℓA, level1, quantumLevel1, set₁])
  · exact enough (Φ₁ 1024 few) (by norm_num [Level.ℓA, level1, quantumLevel1, set₁])
  · exact enough (Φ₃ 1 few) (by norm_num [Level.ℓA, level3, quantumLevel3, set₂])
  · exact enough (Φ₃ 1024 few) (by norm_num [Level.ℓA, level3, quantumLevel3, set₂])
  · exact enough (Φ₅ 1 few) (by norm_num [Level.ℓA, level5, quantumLevel5, set₃])
  · exact enough (Φ₅ 1024 few) (by norm_num [Level.ℓA, level5, quantumLevel5, set₃])

end EitherKEM.Numbers
