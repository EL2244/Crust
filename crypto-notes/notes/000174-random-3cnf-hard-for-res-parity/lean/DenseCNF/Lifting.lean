import DenseCNF.Statements
import DenseCNF.Lifting.Pigeons
import DenseCNF.Lifting.Nullstellensatz
import Shared.ProofSystems.Tseitin.Width
import Shared.Algebra.Graphs.CubicExpanders
/-!
# Lifting and its consequences (Sections 11.1 and 11.2)

Everything here comes from Proposition 11.1, `Blocks.Strategy.needsSize`: if the adversary can answer for `L` blocks of
`b` bits, with balance `κ` and without control over one bit of each, then the size is `2 ^ Ω((L κ / b²) ^ (1/10))`.
-/
namespace DenseCNF
open ProofSystems Blocks

/-- A constant factor under the root becomes a constant in the exponent. -/
private theorem NeedsSize.pull_constant {V : Type} {Φ : List (LinearClause V)} {a A B : ℝ}
    (h : NeedsSize Φ (2 ^ (A ^ (1 / 10 : ℝ) / 5))) (ha : 0 ≤ a) (hB : 0 ≤ B) (le : a * B ≤ A) :
    NeedsSize Φ (2 ^ (a ^ (1 / 10 : ℝ) / 5 * B ^ (1 / 10 : ℝ))) := by
  refine h.mono (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [div_mul_eq_mul_div, ← Real.mul_rpow ha hB]
  gcongr

/-- **Theorem 11.2.** -/
theorem pigeonhole : Pigeonhole := by
  refine ⟨(1 / 48) ^ (1 / 10 : ℝ) / 5, by positivity, fun m ℓ hℓ more => ⟨not_satisfiable_binaryPigeonhole more, ?_⟩⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hard := (strategy_binaryPigeonhole (m := m) hℓ).needsSize (by norm_num) (by norm_num)
  refine hard.pull_constant (by norm_num) (by positivity) ?_
  have room : (2 ^ ℓ : ℝ) ≤ 16 * (2 ^ ℓ / 16 + 1 : ℕ) := mod_cast (Nat.lt_mul_div_succ _ (by omega)).le
  rw [Fintype.card_fin, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Theorem 5.1.** Large width gives an extendible family, the majority is stifling, and Theorem 11.5 applies. -/
theorem lifting : Lifting := by
  refine ⟨(1 / 125) ^ (1 / 10 : ℝ) / 5, by positivity, fun n L F Φ isLift wide => ?_⟩
  obtain ⟨H, family, safe⟩ := exists_extendible wide
  have hard := family.needsSize (fun _ => stifling_majority) (by norm_num) (by norm_num) fun T x member =>
    holds_of_isLift isLift (safe T _ member)
  exact hard.pull_constant (by norm_num) L.cast_nonneg (by norm_num; linarith)

/-- A clause of width `k` lifts to `16 ^ k` clauses of width `5 k`. -/
theorem small_lifts : SmallLifts := fun _ _ F narrow =>
  ⟨lift F, isLift_lift F, widthAtMost_lift narrow, length_lift_le narrow⟩

/-- The Tseitin formula of a cubic expander with `O(n)` vertices needs width `n`. -/
theorem exists_wide_tseitin : ∃ k > 0, ∀ n ≥ 1, ∃ (G : Multigraph (Fin (2 * (k * n))) (Fin (3 * (k * n))))
    (charge : _ → 𝔽₂), (∀ u, G.degree u ≤ 3) ∧ ∑ u, charge u = 1 ∧
    ¬∃ lines, Resolution.Refutation (Tseitin.formula G charge) lines ∧ lines.WidthAtMost n := by
  obtain ⟨s, s_pos, γ, γ_pos, expanders⟩ := Multigraph.exists_cubic_expanders
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / γ)
  have k_pos : 0 < k := Nat.cast_pos.1 ((div_pos four_pos γ_pos).trans hk)
  refine ⟨s * k, Nat.mul_pos s_pos k_pos, fun n n_pos => ?_⟩
  rw [mul_assoc]
  obtain ⟨G, -, cubic, -, expands⟩ := expanders (k * n)
  have size_pos : 0 < s * (k * n) := Nat.mul_pos s_pos (Nat.mul_pos k_pos n_pos)
  refine ⟨G, Pi.single ⟨0, by omega⟩ 1, fun u => (cubic u).le, by simp,
    Tseitin.not_narrow (half_pos γ_pos) expands (by simp only [Fintype.card_fin]; omega) ?_⟩
  have := mul_le_mul ((div_lt_iff₀ γ_pos).1 hk).le (mod_cast Nat.le_mul_of_pos_left n s_pos : (n : ℝ) ≤ s * n)
    n.cast_nonneg (by positivity)
  rw [Fintype.card_fin]; push_cast; linarith

/-- **Corollary 11.6.** Lift these formulas. -/
theorem nullstellensatz_separation : NullstellensatzSeparation := by
  obtain ⟨c, c_pos, lifts⟩ := lifting
  obtain ⟨k, k_pos, formulas⟩ := exists_wide_tseitin
  refine ⟨2 ^ 16 * k, c, c_pos, fun n n_pos => ?_⟩
  obtain ⟨G, charge, degree, odd, wide⟩ := formulas n n_pos
  have narrow := Tseitin.widthAtMost_formula (charge := charge) degree
  refine ⟨_, inferInstance, lift (Tseitin.formula G charge), ?_, ?_, ?_, lifts _ n _ _ (isLift_lift _) wide⟩
  · have few := Tseitin.length_formula_le (charge := charge) degree
    rw [Fintype.card_fin] at few
    linarith [length_lift_le narrow]
  · exact fun C hC => (widthAtMost_lift narrow C hC).trans (by omega)
  · exact refutableInDegree_tseitin (fun u => by have := degree u; omega) odd

end DenseCNF
