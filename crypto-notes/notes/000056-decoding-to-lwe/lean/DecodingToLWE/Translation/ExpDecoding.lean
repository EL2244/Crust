import DecodingToLWE.LongLists.FromExpDecoding.TinyProblems
import DecodingToLWE.Translation.Decoding

/-! # Exp-Decoding in its working form

The statement of Exp-Decoding speaks of circuits and of the length of the code. The proof speaks of programs and of the number of
errors. -/

noncomputable section
namespace DecodingToLWE
open Filter Cryptography

/-- Exp-Decoding with the exponent `b` gives its form for programs with β = 1 / b. -/
theorem ExpDecoding.forPrograms {𝒜 : Attackers} (h : ExpDecoding 𝒜) : ∃ β > 1, @ExpDecodingForPrograms 𝒜.subroutines β := by
  obtain ⟨b, ⟨b0, b1⟩, c, c0, hard⟩ := h
  have hβ : 1 < b⁻¹ := (one_lt_inv₀ b0).2 b1
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 hard
  obtain ⟨C, hC⟩ := exists_nat_gt (2000 / c)
  have C0 : 0 < C := Nat.cast_pos.1 ((div_pos (by norm_num) c0).trans hC)
  rw [div_lt_iff₀ c0] at hC
  refine ⟨b⁻¹, hβ, C, C0, ?_⟩
  filter_upwards [errors_at_halfLength hβ, halfLength_subexponential b⁻¹ C0, halfLength_superlinear hβ 1,
    eventually_ge_atTop (N₀ + 2)] with t errors size long large
  generalize halfLength b⁻¹ t = n at errors size long ⊢
  rw [inv_inv] at errors
  replace hard := hard (2 * n) (by omega)
  simp only [errors] at hard
  refine decoding_for_programs (by omega) (by omega) (Nat.le_floor ?_) hard
  -- It remains to compare the exponents: 1000 t / C ≤ c N ^ b, since t ≤ 2 N ^ b.
  have near : (t : ℝ) < ((2 * n : ℕ) : ℝ) ^ b + 1 := errors ▸ Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) b)
  have two : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have part : ((t / C : ℕ) : ℝ) * C ≤ t := by exact_mod_cast Nat.div_mul_le_self t C
  rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [Nat.cast_mul (t / C), Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hC.le (Nat.cast_nonneg (t / C)), mul_le_mul_of_nonneg_left part c0.le,
    mul_le_mul_of_nonneg_left near.le c0.le, mul_le_mul_of_nonneg_left two c0.le]

end DecodingToLWE
