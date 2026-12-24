import Mod2Mod3.Cubes.Reconstruction
import Mod2Mod3.Labels.Instance
import Mod2Mod3.Labels.OneCorner

/-! # How large a cube?

For a function with d² terms and a cube with J corners, the reconstruction asks 2^O(d²/J) questions, and each bit of a label
costs 2^O(J) examples. The two costs balance at J ≈ d. -/

namespace Mod2Mod3
open Complexity Cryptography

/-- **Lemma 9.4.** Let F have at most d² terms and be mildly unpredictable. Then the answers of the chosen-input attack,
encrypted under themselves, are a mildly hard instance of the hint problem. All costs are polynomial in a bound T ≥ 2^d. -/
theorem mildly_hard_instances : ∃ c, ∀ {K : Type} [Finite K] [Nonempty K] {n d T Z : ℕ} {F : K → Str n → F3}
    (J : Type) [Fintype J], (∀ k, Sparse (d ^ 2) (F k)) → 0 < d → 2 ^ d ≤ T → n ≤ T → Fintype.card J ≤ T →
    MildlyUnpredictable F uniformInputs (Z + T ^ c) (1 / T) →
    ∃ N ≤ T ^ c, HardInstances N J (T ^ c) Z (1 - 1 / (2 * T)) := by
  obtain ⟨c₁, reconstruct⟩ := reconstruction
  obtain ⟨c₂, disclose⟩ := one_corner_is_enough
  refine ⟨(3 * c₁ + 20) * (c₂ + 1) * 10, fun {K _ _ n d T Z F} J _ sparse d_pos large short labels hard => ?_⟩
  have two : 2 ≤ T := (Nat.le_self_pow d_pos.ne' 2).trans large
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have pow {i j : ℕ} (le : i ≤ j) : T ^ i ≤ T ^ j := Nat.pow_le_pow_right (by omega) le
  have d_le : d ≤ T := Nat.lt_two_pow_self.le.trans large
  -- The cube has 2^(a + 1) corners, where d ≤ 2^a ≤ 2d.
  obtain ⟨a, lower, upper⟩ : ∃ a, d ≤ 2 ^ a ∧ 2 ^ a ≤ 2 * d :=
    ⟨d.log2 + 1, Nat.lt_log2_self.le, by have := Nat.log2_self_le d_pos.ne'; omega⟩
  have gap : 18 ^ 2 ^ (a + 1) ≤ T ^ 20 := calc
    _ ≤ (2 ^ 5) ^ 2 ^ (a + 1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ (2 ^ d) ^ 20 := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ T ^ 20 := Nat.pow_le_pow_left large 20
  -- The hidden bits are the answers for the directions z, and each of their values has a disclosure.
  obtain ⟨N, M, z, R, questions, few, size, reconstructs⟩ := reconstruct n (d ^ 2) a d (T ^ 3)
    (by rw [pow_two]; exact Nat.mul_le_mul_right d lower) (by monomial_bound two) (by monomial_bound two)
    (upper.trans (by monomial_bound two)) (large.trans (Nat.le_self_pow (by decide) T))
  rw [← pow_mul] at questions few size
  have D (i b) := (disclose (T := T ^ (3 * c₁ + 20)) F (z i) b sparse (Nat.pow_pos d_pos) a.succ_pos
    (short.trans (Nat.le_self_pow (by omega) T)) ((Nat.pow_le_pow_left d_le 2).trans (pow (by omega)))
    (gap.trans (pow (by omega)))).some
  -- The reconstruction and the disclosures each lose at most 1/4T.
  have loss₁ : 1 / ((T ^ 3 : ℕ) : ℝ) ≤ 1 / (4 * T) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by monomial_bound two : 4 * T ≤ T ^ 3))
  have loss₂ : ((N * (2 * Fintype.card J) : ℕ) : ℝ) * (2 / (T ^ (3 * c₁ + 20) : ℕ)) ≤ 1 / (4 * T) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pow_pos (by omega))) (by positivity)]
    have : N * (2 * Fintype.card J) * 2 * (4 * T) ≤ 1 * T ^ (3 * c₁ + 20) := by
      rw [one_mul, pow_add, mul_assoc, mul_assoc]
      exact Nat.mul_le_mul questions (by monomial_bound two)
    exact_mod_cast this
  have total : 1 - 1 / (T : ℝ) + 1 / (4 * T) + 1 / (4 * T) = 1 - 1 / (2 * T) := by field_simp; ring
  -- All sizes are at most B, and the costs are polynomials in them.
  have bound {i : ℕ} (le : i ≤ 3 * c₁ + 20) : T ^ i ≤ T ^ ((3 * c₁ + 20) * (c₂ + 1)) :=
    pow (le.trans (Nat.le_mul_of_pos_right _ c₂.succ_pos))
  have more : T ≤ T ^ ((3 * c₁ + 20) * (c₂ + 1)) := (pow_one T).ge.trans (bound (by omega))
  have cost₁ := bound (Nat.le_add_right (3 * c₁) 20)
  have cost₂ : (T ^ (3 * c₁ + 20)) ^ c₂ ≤ T ^ ((3 * c₁ + 20) * (c₂ + 1)) :=
    (pow_mul ..).ge.trans (pow (Nat.mul_le_mul_left _ c₂.le_succ))
  rw [pow_mul _ _ 10] at hard ⊢
  generalize T ^ ((3 * c₁ + 20) * (c₂ + 1)) = B at hard more cost₁ cost₂ ⊢
  generalize T ^ (3 * c₁) = S₁ at questions few size cost₁
  generalize (T ^ (3 * c₁ + 20)) ^ c₂ = S₂ at D cost₂
  replace two := two.trans more
  replace short := short.trans more
  replace labels := labels.trans more
  replace questions := questions.trans cost₁
  replace few := few.trans cost₁
  have reduction : S₁ + (M + N * (2 * Fintype.card J) * S₂) ≤ B ^ 10 := by monomial_bound two
  refine ⟨N, by monomial_bound two, (hardInstances_of_disclosures (hidden := fun k i => answer (F k) (z i)) J size
    (fun k => reconstructs _ (sparse k)) D (by positivity) (Z := Z) (hard.mono (by omega) le_rfl)).mono ?_ le_rfl
    (by linarith)⟩
  simp only [len_fun, len_F2, len_F3, Fintype.card_fin]
  monomial_bound two

end Mod2Mod3
