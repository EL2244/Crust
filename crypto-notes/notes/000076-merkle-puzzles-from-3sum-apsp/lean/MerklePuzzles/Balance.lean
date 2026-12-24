import MerklePuzzles.Statements

/-!
# Choosing the size of the pieces (Sections 3.5 and 4)

Large pieces make good use of a fast eavesdropper, but they slow down the count. The thresholds and the security
exponents of the theorems say exactly that there is a size for which both the count and the listing are faster than the
assumed hardness.
-/

namespace MerklePuzzles

/-- The listing is still fast enough if the parties' exponent `a` is rounded up a little. -/
private theorem exists_cost {a pieces τ E : ℝ} (one : 1 ≤ E) (listing : pieces + a * E < τ) :
    ∃ μ, a < μ ∧ pieces + μ * E < τ :=
  have pos : 0 < E := one_pos.trans_le one
  let ⟨μ, lower, upper⟩ := exists_between ((lt_div_iff₀ pos).2 (lt_sub_iff_add_lt'.2 listing))
  ⟨μ, lower, lt_sub_iff_add_lt'.1 ((lt_div_iff₀ pos).1 upper)⟩

/-- **Where 7/4 comes from.** With pieces of length `N ^ σ`, the count takes `N ^ (1 + 3 σ)`. There are
`N ^ (2 - 2 σ)` pieces, on each of which Eve spends `N ^ (μ E)`, for some `μ` just above `σ`. -/
theorem balance_sums {τ E : ℝ} (hard : 7 / 4 < τ) (below : τ < 2) (one : 1 ≤ E) (secure : E < sumExponent τ) :
    ∃ σ : ℚ, 0 ≤ (σ : ℝ) ∧ (σ : ℝ) ≤ 1 ∧ 1 + 3 * σ < τ ∧ ∃ μ : ℝ, σ < μ ∧ 2 * (1 - σ) + μ * E < τ := by
  rw [sumExponent, lt_div_iff₀ (by linarith)] at secure
  have saving : 0 < 2 - E := by nlinarith
  obtain ⟨σ, low, high⟩ := exists_rat_btwn (x := (2 - τ) / (2 - E)) (y := (τ - 1) / 3)
    (by rw [div_lt_iff₀ saving]; linarith)
  refine ⟨σ, (div_nonneg (by linarith) saving.le).trans low.le, by linarith, by linarith, exists_cost one ?_⟩
  rw [div_lt_iff₀ saving] at low
  linarith

/-- The same for `k` parts of `n ^ ρ` vertices, in groups of `b = n ^ σ`. The parties' cost is just above `b ^ u`. -/
theorem balance_graphs {k ρ u γ E : ℝ} (parts : 0 < k) (vertices : 0 < ρ) (hard : ω < 3 * γ) (below : γ < 1)
    (one : 1 ≤ E) (secure : k * (1 - γ) * (6 - ω) < (k - u * E) * (3 * γ - ω)) :
    ∃ σ : ℚ, 0 ≤ (σ : ℝ) ∧ σ < ρ ∧ 2 * (k * σ) + ω * (k / 3 * (ρ - σ)) < γ * k * ρ ∧
      ∃ μ, u * σ < μ ∧ k * (ρ - σ) + μ * E < γ * k * ρ := by
  have six : 0 < 6 - ω := by linarith
  have slack : 0 < k * (1 - γ) := mul_pos parts (by linarith)
  have saving : 0 < k - u * E := by nlinarith [mul_pos slack six]
  obtain ⟨σ, low, high⟩ := exists_rat_btwn (x := ρ * (k * (1 - γ)) / (k - u * E)) (y := ρ * (3 * γ - ω) / (6 - ω))
    (by rw [div_lt_div_iff₀ saving six]; linarith [mul_lt_mul_of_pos_left secure vertices])
  have nonneg : 0 ≤ (σ : ℝ) := le_trans (by positivity) low.le
  rw [div_lt_iff₀ saving] at low
  rw [lt_div_iff₀ six] at high
  exact ⟨σ, nonneg, by nlinarith, by linarith [mul_lt_mul_of_pos_left high parts], exists_cost one (by linarith)⟩

/-- For triangles the parties' cost is the size `b²` of a table. -/
theorem balance_triangles {τ E : ℝ} (cubic : ω ≤ 3) (hard : (18 - 2 * ω) / (7 - ω) < τ) (below : τ < 3) (one : 1 ≤ E)
    (secure : E < triangleExponent τ) :
    ∃ σ : ℚ, 0 ≤ (σ : ℝ) ∧ (σ : ℝ) < 1 ∧ 6 * σ + ω * (1 - σ) < τ ∧ ∃ μ : ℝ, 2 * σ < μ ∧ 3 * (1 - σ) + μ * E < τ := by
  rw [div_lt_iff₀ (by linarith)] at hard
  have above : ω < τ := by nlinarith
  rw [triangleExponent, lt_sub_comm, div_lt_iff₀ (by linarith)] at secure
  obtain ⟨σ, nonneg, lt, counting, μ, cost, listing⟩ :=
    balance_graphs (k := 3) (u := 2) (γ := τ / 3) three_pos one_pos (by linarith) (by linarith) one (by linarith)
  exact ⟨σ, nonneg, lt, by linarith, μ, cost, by linarith⟩

/-- For larger cliques it is the length `b ^ (k / 2)` of a list. -/
theorem balance_cliques {k ρ γ E : ℝ} (cubic : ω ≤ 3) (parts : 0 < k) (vertices : 0 < ρ)
    (hard : (12 - ω) / (15 - 2 * ω) < γ) (below : γ < 1) (one : 1 ≤ E) (secure : E < cliqueExponent γ) :
    ∃ σ : ℚ, 0 ≤ (σ : ℝ) ∧ σ < ρ ∧ 2 * (k * σ) + ω * (k / 3 * (ρ - σ)) < γ * k * ρ ∧
      ∃ μ, k / 2 * σ < μ ∧ k * (ρ - σ) + μ * E < γ * k * ρ := by
  rw [div_lt_iff₀ (by linarith)] at hard
  have above : ω < 3 * γ := by nlinarith
  rw [cliqueExponent, lt_sub_comm, div_lt_iff₀ (by linarith)] at secure
  exact balance_graphs parts vertices above below one (by linarith [mul_lt_mul_of_pos_left secure parts])

end MerklePuzzles
