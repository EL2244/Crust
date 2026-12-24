import RowLevels.TopLevelRows
import ProjectedQuotients.CheckerSoundness
/-! The last levels, by the proximity checker. -/
set_option maxRecDepth 100000
namespace BlockRowFolds.BlockRowProofs
noncomputable def tcheck (x : TRow) : Bool := x.ρ.check &&
  (match x.ρ.law with | .one p w a => decide (p = x.p ∧ w = x.w ∧ a = 2 ^ 128 - 2 ^ 65) | _ => false) &&
  decide (x.ρ.L = 32 ∧ x.ρ.s = 1 ∧ x.ρ.c = 4 ∧ x.ρ.c' = 4 ∧ x.ρ.r₀ = 3 ∧ x.ρ.d + 1 = 2 ^ x.ν * x.H ∧
    x.ρ.d + 1 + 26 ≤ x.ρ.A ∧ 0 < x.w ∧ x.w ≤ 2 ^ 6 ∧ 133 ≤ x.lam ∧ x.ρ.n ≤ 2 ^ 31) &&
  decide (ProjQuotientTest.dy x.ρ.t₁ ≤ 2 ^ 10 / 2 ^ x.lam) &&
  decide (((x.H + 2 : ℕ) / (2 ^ 128 - 2 ^ 64) : ℚ) ≤ 2 ^ x.gz / 2 ^ x.lam) &&
  decide (ProjQuotientTest.dy x.ρ.tγ + 2 * x.ρ.n ^ 14 / 2 ^ 448 ≤ 2 ^ 10 / 2 ^ x.lam) &&
  decide (((x.ρ.A - 1 : ℕ) * (1 / x.ρ.n + 1 / 2 ^ 64) : ℚ) ^ x.t ≤ 2 ^ x.gq / 2 ^ x.lam)

lemma tsound {x : TRow} (h : tcheck x) : x.Holds := by
  simp only [tcheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  refine ⟨ProjQuotientTest.Row.sound a, ?_, c, d, e, le_trans (add_le_add le_rfl ?_)
    (show (ProjQuotientTest.dy x.ρ.tγ + 2 * x.ρ.n ^ 14 / 2 ^ 448 : ℝ) ≤ _ by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).2 f), g⟩
  · revert b
    cases x.ρ.law <;> simp
  · have hn : x.ρ.n ≤ 2 ^ 31 := c.2.2.2.2.2.2.2.2.2.2
    have w : ProjQuotientTest.w0 (2 ^ 32) x.ρ.n 1 ≤ 2 := (ProjQuotientTest.w0_le (by omega)).trans (by
      rw [div_le_iff₀ (by exact_mod_cast by omega)]; exact_mod_cast by omega)
    have w0 : 0 < ProjQuotientTest.w0 (2 ^ 32) x.ρ.n 1 := Real.exp_pos _
    rw [ProjQuotientTest.wt, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ((div_le_self (by positivity) (by norm_num [Nat.factorial])).trans ?_)
      (by positivity)
    gcongr

lemma okl0 : last0.all tcheck := by decide +kernel
lemma okl1 : last1.all tcheck := by decide +kernel
lemma okl2 : last2.all tcheck := by decide +kernel
lemma okl3 : last3.all tcheck := by decide +kernel
lemma okl4 : last4.all tcheck := by decide +kernel
theorem last_levels_hold : ∀ x ∈ lastLevels, x.Holds := fun x hx => tsound (List.all_eq_true.1 (by
  simp only [lastLevels, List.all_append, Bool.and_self, okl0, okl1, okl2, okl3, okl4]) x hx)
end BlockRowFolds.BlockRowProofs
