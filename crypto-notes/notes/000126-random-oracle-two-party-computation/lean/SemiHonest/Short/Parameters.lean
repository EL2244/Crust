import SemiHonest.Short.Weights

/-!
# The choice of Eve's thresholds

All of them are powers of one number `Λ`, which is about `100kRL / ε`. Eve then asks at most `Λ¹⁷` queries.
-/

namespace SemiHonest.Short

theorem exists_params {k R L : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hR : 1 ≤ R) (hL : 1 ≤ L) (pos : 0 < ε) (le : ε ≤ 1) :
    ∃ (c : Params) (γ : ℝ), c.Suit k L γ ∧ 2 * R * γ ≤ 1 ∧ 16 * R * k ^ 3 * c.q ≤ γ * c.p ∧ 2 * (R * c.quota) < c.steps ∧
      L ^ 2 * ((7 * R + 3) * γ) ≤ ε ∧ (R * c.steps : ℕ) ≤ (101 * (k * R * L / ε)) ^ 17 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have kR1 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le k1 R1
  have kR : (k * R : ℝ) ≤ k * R * L := le_mul_of_one_le_right (by positivity) L1
  have size : (k * R * L : ℝ) ≤ k * R * L / ε := le_div_self (by positivity) pos le
  obtain ⟨Λ, low, high⟩ : ∃ Λ : ℕ, 100 * (k * R * L / ε) ≤ Λ ∧ Λ ≤ 101 * (k * R * L / ε) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have kΛ : (k : ℝ) ≤ Λ := by linarith [le_mul_of_one_le_right (Nat.cast_nonneg k) R1]
  have RΛ : (2 * R : ℝ) < Λ := by linarith [le_mul_of_one_le_left (Nat.cast_nonneg R) k1]
  have LΛ : (L : ℝ) ≤ Λ := by linarith [le_mul_of_one_le_left (Nat.cast_nonneg L) kR1]
  have Λ1 : (1 : ℝ) ≤ Λ := k1.trans kΛ
  have Λ0 : (0 : ℝ) < Λ := by linarith
  have anti {a b : ℕ} (h : a ≤ b) : 1 / (Λ : ℝ) ^ b ≤ 1 / Λ ^ a := one_div_pow_le_one_div_pow_of_le Λ1 h
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 100 * k ^ 2 * R / Λ ^ 2 := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have error : L ^ 2 * (10 * R * γ) ≤ ε := by
    have ratio : 100 * (k * R * L) / (Λ : ℝ) ≤ ε := by rwa [div_le_comm₀ Λ0 pos, mul_div_assoc]
    calc L ^ 2 * (10 * R * γ) = (100 * (k * R * L) / Λ) ^ 2 / 10 := by rw [hγ]; field_simp; ring
      _ ≤ ε ^ 2 / 10 := by gcongr
      _ ≤ ε := by linarith [mul_le_of_le_one_right pos.le le]
  have rounds : 10 * R * γ ≤ 1 := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ L1)).trans (error.trans le)
  have γR : γ ≤ R * γ := le_mul_of_one_le_left γ0 R1
  refine ⟨⟨1 / Λ ^ 13, 1 / Λ ^ 10, 1 / Λ ^ 4, 1 / (4 * k), Λ ^ 15, Λ ^ 16⟩, γ,
    ⟨hk, by linarith, rfl, by dsimp only; positivity, anti (by omega), anti (by omega), ?_, ?_, ?_, ?_⟩, by linarith, ?_, ?_,
    le_trans (by gcongr; linarith) error, ?_⟩ <;> dsimp only
  · calc 100 * (k : ℝ) ^ 4 * (1 / Λ ^ 4) = 100 * k ^ 2 * 1 * (k * k) / Λ ^ 4 := by ring
      _ ≤ 100 * (k : ℝ) ^ 2 * R * (Λ * Λ) / Λ ^ 4 := by gcongr
      _ = γ := by rw [hγ]; field_simp
  · calc (L : ℝ) * (1 / Λ ^ 4) = 1 * 1 ^ 2 * 1 * (1 * L) / Λ ^ 4 := by ring
      _ ≤ 100 * (k : ℝ) ^ 2 * R * (Λ * Λ) / Λ ^ 4 := by gcongr; norm_num
      _ = γ := by rw [hγ]; field_simp
  · calc 100 * (k : ℝ) ^ 2 * (1 / Λ ^ 10) = 100 * k ^ 2 * 1 / Λ ^ 10 := by ring
      _ ≤ 100 * (k : ℝ) ^ 2 * R / Λ ^ 10 := by gcongr
      _ = _ := by rw [hγ]; field_simp
  · calc 100 * (k : ℝ) = 100 * k * 1 * 1 := by ring
      _ ≤ 100 * k * k * R := by gcongr
      _ = _ := by rw [hγ]; push_cast; field_simp
  · calc 16 * R * (k : ℝ) ^ 3 * (1 / Λ ^ 13) = 16 * R * k ^ 2 * k / Λ ^ 13 := by ring
      _ ≤ 100 * R * (k : ℝ) ^ 2 * Λ / Λ ^ 13 := by gcongr; norm_num
      _ = _ := by rw [hγ]; field_simp
  · rw [← mul_assoc, pow_succ' Λ 15]
    rify
    gcongr
  · calc ((R * Λ ^ 16 : ℕ) : ℝ) ≤ Λ * Λ ^ 16 := by push_cast; gcongr ?_ * _; linarith
      _ = Λ ^ 17 := by ring
      _ ≤ _ := by gcongr

end SemiHonest.Short
