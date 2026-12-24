import QuantumOracleQueries.ClassicalGames
import QuantumOracleQueries.Rare
import QuantumOracleQueries.Statements.Remarks
import Shared.LinearAlgebra.Logb

/-! # An algorithm that both accepts and rejects has a heavy position -/

noncomputable section
namespace QuantumOracleQueries

/-- Otherwise the acceptance probability would be within `1/8` of one number on all but a fraction `δ / 2` of the oracles. -/
theorem heavy_position : HeavyPosition := by
  intro X Y _ _ _ _ T A δ hT queries hδ accepts rejects
  have : NeZero T := ⟨by omega⟩
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have le_one : δ ≤ 1 := accepts.trans (Law.pr_le_one _ _)
  have enough : 4 / δ ≤ 2 ^ ⌈Real.logb 2 (4 / δ)⌉₊ := Real.le_pow_natCeil_logb one_lt_two _
  have hk : 1 ≤ ⌈Real.logb 2 (4 / δ)⌉₊ := Nat.ceil_pos.2 (Real.logb_pos one_lt_two ((one_lt_div hδ).2 (by linarith)))
  generalize ⌈Real.logb 2 (4 / δ)⌉₊ = k at enough hk
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  by_contra! light
  obtain ⟨μ, rare⟩ := (A.attack T queries).nearly_constant_of_light (E := 2) (ρ := []) one_le_two hk (by
    rintro ⟨i, heavy⟩
    have weight := light i
    simp only [A.queryWeight_eq T queries _ (· = i), Law.ex_const_mul] at weight
    rw [Attack.weight, ite_eq_right (by simp)] at heavy
    refine (mul_lt_mul_of_pos_left heavy T_pos).not_ge (weight.trans_eq ?_)
    change _ = (T : ℝ) * (1 / inverseThreshold T 2 k)
    rw [inverseThreshold]
    push_cast
    field_simp
    norm_num) (· = true)
  have small : (2 / 2 ^ k : ℝ) < δ := by
    rw [div_le_iff₀ hδ] at enough
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine (rare.trans_lt small).not_ge ?_
  obtain high | low := le_total (1 / 2) μ
  · exact rejects.trans (Law.pr_mono _ fun H (h : ((A.attack T queries).run H).pr (· = true) ≤ 1 / 3) =>
      lt_abs.2 (.inr (by push_cast; linarith)))
  · exact accepts.trans (Law.pr_mono _ fun H (h : 2 / 3 ≤ ((A.attack T queries).run H).pr (· = true)) =>
      lt_abs.2 (.inl (by push_cast; linarith)))

end QuantumOracleQueries
