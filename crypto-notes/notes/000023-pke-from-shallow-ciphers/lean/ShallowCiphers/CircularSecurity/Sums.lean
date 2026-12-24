import ShallowCiphers.CircularSecurity.UniversalHints
import ShallowCiphers.Imported.Sums

/-! # From hard sums to the hint problem (Corollary 9.20)

This is where the square comes from. By Theorem 9.18, a solver of size 2^(u^γ) for 2^u hidden bits computes sums over
v = u^b bits, for any b < 2, in size 2^O(u^γ). That is less than 2^(v^σ) if γ < bσ, and such a b exists if γ < 2σ. -/

namespace ShallowCiphers
open Filter

theorem universal_hints_from_sums : Statements.UniversalHintsFromSums := by
  rintro generators σ half_lt ⟨d, hard⟩ γ₀ γ₀_lt
  obtain ⟨C, reduction⟩ := solvers_compute_sums
  have σ_pos : 0 < σ := by linarith
  obtain ⟨γ, above, γ_lt⟩ := exists_between (max_lt γ₀_lt (show 1 < 2 * σ by linarith))
  obtain ⟨γ₀_le, one_lt⟩ := max_lt_iff.1 above
  refine UniversalHintProblemIsHard.mono ?_ γ₀_le.le
  obtain ⟨b, above, b_lt⟩ := exists_between (max_lt ((div_lt_iff₀ σ_pos).2 γ_lt) one_lt_two)
  obtain ⟨enough, one_lt_b⟩ := max_lt_iff.1 above
  rw [div_lt_iff₀ σ_pos] at enough
  -- The program and the generator have size 2^Δ, where Δ = u^η is so small that vΔ³ is below u².
  obtain ⟨η, η_pos, η_lt⟩ := exists_between (show 0 < (2 - b) / 3 by linarith)
  obtain ⟨c, c_gt⟩ := exists_nat_gt γ
  have parameters : ∀ᶠ u : ℕ in atTop, let L := ⌊(u : ℝ) ^ γ⌋₊; let v := ⌊(u : ℝ) ^ b⌋₊; let Δ := ⌊(u : ℝ) ^ η⌋₊
      1 ≤ u ∧ u ≤ L ∧ 1 ≤ Δ ∧ C * (u + v) * Δ ^ 3 ≤ u ^ 2 ∧ 2 * C * L ≤ u ^ c ∧ v ^ d ≤ 2 ^ Δ ∧
        C * L ≤ ⌊(v : ℝ) ^ σ⌋₊ := by
    dsimp only
    growth
  filter_upwards [parameters, generators η η_pos c (Nat.cast_pos.1 (show (0 : ℝ) < c by linarith)),
    Tendsto.eventually (f := fun u : ℕ => ⌊(u : ℝ) ^ b⌋₊) (l₁ := atTop) (by growth) hard]
    with u ⟨u_pos, u_le, Δ_pos, square, level, small, harder⟩ ⟨l, t, long, l_le, t_le, ⟨G⟩⟩ ⟨p, p_le, M, program, hard⟩
  have level' : C * ⌊(u : ℝ) ^ γ⌋₊ ≤ u ^ c := le_trans (Nat.mul_le_mul_right _ (by omega)) level
  exact reduction u _ _ _ l p M u_pos u_le Δ_pos square
    ⟨G.weaken (Nat.pow_le_pow_right two_pos level') t_le t_le level'⟩ (level.trans long) (l_le.trans t_le)
    (p_le.trans small) (program.mono small) fun easy => hard (easy.mono (Nat.pow_le_pow_right two_pos harder))

end ShallowCiphers
