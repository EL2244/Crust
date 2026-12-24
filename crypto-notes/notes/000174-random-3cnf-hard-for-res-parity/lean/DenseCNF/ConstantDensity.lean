import DenseCNF.Statements
import DenseCNF.Lines
import DenseCNF.ConstantDensity.Multiplier
import DenseCNF.ConstantDensity.Dispensable
import Shared.ProofSystems.RandomCNF.Expansion
/-!
# Constant density: a polynomial in place of a restriction (Section 12)

Given enough sets of `d` variables, a short refutation becomes a polynomial calculus refutation of low degree once one
of these sets is deleted (`exists_low_degree`). But an expanding formula has very many sets (`le_card_dispensableSets`)
whose deletion leaves it without such a refutation (`Dispensable.high_degree`).

We use nothing about a random formula except that it expands.
-/
namespace DenseCNF
open ProofSystems Finset Filter

namespace Sparse
variable {n d : ℕ} {Φ : CNF (Fin n)} {lines : List (LinearClause (Fin n))}

/-- The lines of a refutation impose at least as many conditions on the multiplier as it has coefficients. A line is
wide if its codimension is above `23 d`. -/
theorem coefficients_le_conditions (width : Φ.WidthAtMost 3) (expands : Φ.Expands (1000 * d) (7 / 4)) (hd : 0 < d)
    (refutes : ParityResolution.Refutation Φ.toLinear lines) :
    (n - 21 * d) ^ d ≤ lines.length * (n - 23 * d + d) ^ d := by
  replace expands : Φ.Expands (2 * (500 * d : ℕ)) (7 / 4) := expands.mono (by push_cast; linarith) le_rfl
  have few : #(dispensableSets Φ (500 * d) d) ≤ lines.length * (n - 23 * d + d).choose d := by
    by_contra! many
    obtain ⟨T, hT, low_degree⟩ :=
      exists_low_degree width (by omega) refutes (fun T hT => (mem_dispensableSets.1 hT).1) many
    obtain ⟨size, dispensable⟩ := mem_dispensableSets.1 hT
    exact dispensable.high_degree 𝔽₂ width expands (by omega) (by omega) (by omega) low_degree
  calc _ ≤ #(dispensableSets Φ (500 * d) d) * d.factorial := le_card_dispensableSets expands (by omega)
    _ ≤ lines.length * (n - 23 * d + d).choose d * d.factorial := by gcongr
    _ = lines.length * (n - 23 * d + d).descFactorial d := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- If any `j ≤ 1000 d` clauses of a 3-CNF in `n` variables contain `7 j / 4` variables, then it needs size
`(1 + d / n) ^ d`. -/
theorem needsSize_of_expands (width : Φ.WidthAtMost 3) (expands : Φ.Expands (1000 * d) (7 / 4)) (hd : 0 < d)
    (hn : 23 * d ≤ n) : NeedsSize Φ.toLinear ((1 + d / n) ^ d) := by
  intro lines refutes
  have count := coefficients_le_conditions width expands hd refutes
  obtain ⟨N, hN, pos, le⟩ : ∃ N, n - 23 * d + d = N ∧ 0 < N ∧ N ≤ n := ⟨_, rfl, by omega, by omega⟩
  rw [show n - 21 * d = N + d by omega, hN] at count
  calc (1 + d / n : ℝ) ^ d ≤ (1 + d / N) ^ d := by gcongr
    _ = (N + d) ^ d / N ^ d := by rw [one_add_div (by positivity), div_pow]
    _ ≤ lines.length := (div_le_iff₀ (by positivity)).2 (mod_cast count)

end Sparse

open Sparse in
/-- **Theorem 12.3.** Every 3-CNF that expands on sets of up to `α n` clauses needs size `2 ^ Ω(n)`. -/
theorem expanding_on_linear_sets : ExpandingOnLinearSets := by
  intro α hα
  obtain ⟨ε, hε, small⟩ : ∃ ε > 0, 2000 * ε ≤ min α 1 := ⟨min α 1 / 2000, by positivity, by linarith⟩
  refine ⟨Real.logb 2 (1 + ε) * ε, mul_pos (Real.logb_pos one_lt_two (by linarith)) hε, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n large pos Φ width expands
  let d := ⌈ε * n⌉₊
  have lower : ε * n ≤ d := Nat.le_ceil _
  have upper : d < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have fits : 1000 * d ≤ α * n := by linarith [mul_le_mul_of_nonneg_right (le_min_iff.1 small).1 n.cast_nonneg]
  have room : (23 * d : ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right (le_min_iff.1 small).2 n.cast_nonneg]
  refine (needsSize_of_expands width (expands.mono fits le_rfl) (Nat.ceil_pos.2 (by linarith)) (mod_cast room)).mono ?_
  calc (2 : ℝ) ^ (Real.logb 2 (1 + ε) * ε * n) = (1 + ε) ^ (ε * n) := by
        rw [mul_assoc, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) (by positivity)]
    _ ≤ (1 + ε) ^ d := (Real.rpow_le_rpow_of_exponent_le (by linarith) lower).trans_eq (Real.rpow_natCast _ _)
    _ ≤ (1 + d / n) ^ d := by gcongr; exact (le_div_iff₀ (by positivity)).2 lower

/-- **Theorem 6.1.** A random 3-CNF of constant density expands on sets of linear size, so Theorem 12.3 applies. -/
theorem constant_density : ConstantDensity := by
  intro Δ hΔ
  obtain ⟨α, hα, expands⟩ := RandomCNF.exists_tendsto_expands (k := 3) (c := 7 / 4) (by norm_num) (by norm_num) hΔ
  obtain ⟨c, hc, hard⟩ := expanding_on_linear_sets α hα
  exact ⟨c, hc, RandomCNF.tendsto_one_mono (k := fun _ => 3)
    (expands _ (.of_forall fun n => Nat.floor_le (by positivity))) (hard.mono fun n h ω => h _ ω.widthAtMost)⟩

end DenseCNF
