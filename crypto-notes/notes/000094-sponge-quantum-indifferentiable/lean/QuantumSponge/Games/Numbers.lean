import QuantumSponge.Statements

/-! # The numbers in Table 1, and the bound for search games -/

noncomputable section
namespace QuantumSponge

theorem theta_sq (c q : ℕ) : theta c q ^ 2 = q ^ 2 * (q + 4) / 2 ^ c := by
  rw [theta, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]

/-- Up to a cost of 2^((c - 9.9) / 3), the advantage is at most one half. -/
theorem advantage_le_half {c q : ℕ} {e : ℝ} (large : 40 ≤ c) (he : 3 * e + 9.9 ≤ c) (hq : q ≤ (2 : ℝ) ^ e) :
    15 * theta c q ≤ 1 / 2 := by
  have bound : 900 * ((q : ℝ) ^ 2 * (q + 4)) ≤ 2 ^ c := by
    rcases le_total (q : ℝ) 100 with small | big
    · calc _ ≤ 900 * ((100 : ℝ) ^ 2 * (100 + 4)) := by gcongr
        _ ≤ 2 ^ 40 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ one_le_two large
    · have constant : 950 ≤ (2 : ℝ) ^ (9.9 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) ?_
        rw [← Real.rpow_mul_natCast zero_le_two]
        norm_num
      calc _ ≤ (q : ℝ) ^ 3 * 950 := by linarith [mul_le_mul_of_nonneg_left big (sq_nonneg (q : ℝ)), sq_nonneg (q : ℝ)]
        _ ≤ ((2 : ℝ) ^ e) ^ 3 * (2 : ℝ) ^ (9.9 : ℝ) := by gcongr
        _ = (2 : ℝ) ^ (e * (3 : ℕ) + 9.9) := by rw [Real.rpow_add two_pos, Real.rpow_mul_natCast zero_le_two]
        _ ≤ (2 : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
        _ = _ := Real.rpow_natCast 2 c
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  rw [mul_pow, theta_sq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem table_of_sponge (sponge : SpongeIsIndifferentiable) : Table := by
  intro r c bits row iv pad d compliant C
  obtain ⟨rate, capacity, margin⟩ : 8 ≤ r ∧ 40 ≤ c ∧ 3 * bits + 9.9 ≤ c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
    rcases row with row | row | row | row | row | row <;> obtain ⟨rfl, rfl, rfl⟩ := row <;> norm_num
  obtain ⟨S, queries, bounds⟩ := sponge r c iv pad d rate compliant
  exact ⟨S, fun t => (queries t).1, fun D cost => (bounds _ D le_rfl).2.trans (advantage_le_half capacity margin cost)⟩

theorem search_games : SearchGames := by
  intro c q p p' hp' h
  have nonneg : 0 ≤ theta c q := by unfold theta; positivity
  have root : p ≤ (√p' + 12 * theta c q) ^ 2 := (Real.sqrt_le_left (by positivity)).1 (by linarith [(abs_le.1 h.1).2])
  rw [mul_assoc 288, mul_div_assoc, ← theta_sq]
  linarith [Real.sq_sqrt hp', sq_nonneg (√p' - 12 * theta c q)]

end QuantumSponge
