import EKEM.Security.Prices

/-! # Theorem 4.2 from the general bound (Section 11.2) -/

noncomputable section
namespace EKEM
set_option exponentiation.threshold 512

variable {A : Program Query} {U T : ℕ}

theorem Program.CostsAtMost.counts (h : A.CostsAtMost attackerSteps T) : A.CostsAtMost (fun _ => 1) T ∧
    A.CostsAtMost queries (T / 1024) ∧ A.CostsAtMost superposedQueries (T / 1024) := by
  refine ⟨Nat.div_one T ▸ h.scale 1 one_pos fun l => ?_, h.scale _ (by omega) fun l => ?_,
    h.scale _ (by omega) fun l => ?_⟩ <;> rcases (A.instr l).operation with _ | ⟨_ | _, a, b⟩ <;>
    simp [attackerSteps, queries, superposedQueries]

theorem sizes_of_attack (hU : U ≤ 2 ^ 32) (low : 2 ^ 10 ≤ T) (high : T ≤ 2 ^ 128) :
    (U : ℝ) ≤ 2 ^ 32 ∧ (2 ^ 10 : ℝ) ≤ T ∧
    (T : ℝ) ≤ 2 ^ 128 ∧ ((T / 1024 : ℕ) : ℝ) ≤ T / 1024 ∧ ((T / 1024 : ℕ) : ℝ) ^ 2 ≤ 2 ^ 108 * T := by
  have le : ((T / 1024 : ℕ) : ℝ) ≤ T / 1024 := Nat.cast_div_le
  have high : (T : ℝ) ≤ 2 ^ 128 := by exact_mod_cast high
  exact ⟨by exact_mod_cast hU, by exact_mod_cast low, high, le, by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) le 2, mul_le_mul_of_nonneg_left high T.cast_nonneg]⟩

/-- Against a quantum attacker the reduction makes 2¹⁰⁵ runs on each set of keys. -/
theorem quantum_bound (bound : GeneralBound) (hard : Assumption .quantum 350) (fits : A.QueriesFit maxQuery)
    (hU : U ≤ 2 ^ 32) (cost : A.CostsAtMost attackerSteps T) (low : 2 ^ 10 ≤ T) (high : T ≤ 2 ^ 128) :
    eKEM.advantage A U ≤ T / 2 ^ 128 := by
  obtain ⟨steps, all, superposed⟩ := cost.counts
  obtain ⟨keys, low, high, few, fewSq⟩ := sizes_of_attack hU low high
  obtain ⟨δ, pos, sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 = 0.96 * T / 2 ^ 175 :=
    ⟨√_, Real.sqrt_pos.2 (show 0 < 0.96 * (T : ℝ) / 2 ^ 175 by linarith), Real.sq_sqrt (by positivity)⟩
  have main : 2 * δ * √((T / 1024 : ℕ) * U / (2 ^ 105 : ℕ)) ≤ 0.98 * T / 2 ^ 128 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ (2 ^ 2 * (0.96 * T / 2 ^ 175) * (T / 1024 * 2 ^ 32 / 2 ^ 105) : ℝ) := by gcongr
      _ = 0.96 * (T / 2 ^ 128) ^ 2 := by ring
      _ ≤ 0.98 ^ 2 * (T / 2 ^ 128) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, mul_div_assoc]
  refine (bound _ _ (by omega) hard A U _ _ _ nofun fits hU steps all superposed (2 ^ 105) δ (by omega) pos
    (le_of_sq_le_sq (by linarith) (by positivity)) (by linarith) ?_ ?_).trans ?_
  · push_cast; linarith
  · push_cast [N₀, T₀]; linarith
  · linarith [mul_le_mul_of_nonneg_right keys (sq_nonneg δ)]

/-- If a query counts as a single step, the exponent is 370 and the reduction makes 2¹¹⁵ runs. -/
theorem quantum_bound_unit (bound : GeneralBound) (hard : Assumption .quantum 370) (fits : A.QueriesFit maxQuery)
    (hU : U ≤ 2 ^ 32) (cost : A.CostsAtMost (fun _ => 1) T) : eKEM.advantage A U ≤ T / 2 ^ 128 := by
  obtain rfl | low := T.eq_zero_or_pos
  · have none : A.CostsAtMost attackerSteps 0 := by
      simpa using (cost.add_mul cost 1023).scale 1 one_pos fun l => by
        cases (A.instr l).operation <;> simp [attackerSteps]
    simp [advantage_eq_zero eKEM none]
  obtain high | many := le_total T (2 ^ 128)
  swap
  · exact (eKEM.advantage_le_one A U).trans ((one_le_div (by positivity)).2 (by exact_mod_cast many))
  have all : A.CostsAtMost queries T := Nat.div_one T ▸ cost.scale 1 one_pos fun l => by
    cases (A.instr l).operation <;> simp [queries]
  have superposed : A.CostsAtMost superposedQueries T := Nat.div_one T ▸ cost.scale 1 one_pos fun l => by
    rcases (A.instr l).operation with _ | ⟨_ | _, a, b⟩ <;> simp [superposedQueries]
  have keys : (U : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hU
  have low : (1 : ℝ) ≤ T := by exact_mod_cast low
  have high : (T : ℝ) ≤ 2 ^ 128 := by exact_mod_cast high
  have fewSq : (T : ℝ) ^ 2 ≤ 2 ^ 128 * T := by nlinarith
  obtain ⟨δ, pos, sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 = 0.96 * T / 2 ^ 175 :=
    ⟨√_, Real.sqrt_pos.2 (show 0 < 0.96 * (T : ℝ) / 2 ^ 175 by linarith), Real.sq_sqrt (by positivity)⟩
  have main : 2 * δ * √(T * U / (2 ^ 115 : ℕ)) ≤ 0.98 * T / 2 ^ 128 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ (2 ^ 2 * (0.96 * T / 2 ^ 175) * (T * 2 ^ 32 / 2 ^ 115) : ℝ) := by gcongr
      _ = 0.96 * (T / 2 ^ 128) ^ 2 := by ring
      _ ≤ 0.98 ^ 2 * (T / 2 ^ 128) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, mul_div_assoc]
  refine (bound _ _ (by omega) hard A U _ _ _ nofun fits hU cost all superposed (2 ^ 115) δ (by omega) pos
    (le_of_sq_le_sq (by linarith) (by positivity)) (by linarith) ?_ ?_).trans ?_
  · push_cast; linarith
  · push_cast [N₀, T₀]; linarith
  · linarith [mul_le_mul_of_nonneg_right keys (sq_nonneg δ)]

/-- Without queries in superposition there is no square root, and one run is enough. -/
theorem classical_bound (bound : GeneralBound) (hard : Assumption .classical 262) (hA : A.IsClassical)
    (fits : A.QueriesFit maxQuery) (hU : U ≤ 2 ^ 32) (cost : A.CostsAtMost attackerSteps T) (low : 2 ^ 10 ≤ T)
    (high : T ≤ 2 ^ 128) : eKEM.advantage A U ≤ T / 2 ^ 128 := by
  obtain ⟨B, hB, fits, cost, superposed, same⟩ := exists_classical eKEM hA fits cost
  obtain ⟨steps, all, -⟩ := cost.counts
  obtain ⟨keys, low, high, few, fewSq⟩ := sizes_of_attack hU low high
  obtain ⟨δ, pos, sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 = 0.96 * T / 2 ^ 160 :=
    ⟨√_, Real.sqrt_pos.2 (show 0 < 0.96 * (T : ℝ) / 2 ^ 160 by linarith), Real.sq_sqrt (by positivity)⟩
  rw [← same]
  refine (bound _ _ (by omega) hard B U _ _ _ (fun _ => hB) fits hU steps all superposed 1 δ le_rfl pos
    (le_of_sq_le_sq (by linarith) (by positivity)) (by linarith) ?_ ?_).trans ?_
  · push_cast; linarith
  · push_cast [N₀, T₀]; linarith
  · simp only [Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero]
    linarith [mul_le_mul_of_nonneg_right keys (sq_nonneg δ)]

end EKEM
