import LovaszSchrijver.Explicit.Formulas
import LovaszSchrijver.Explicit.Function
import LovaszSchrijver.StrongerRules.ShortProofs
import LovaszSchrijver.Proofs.Model
import LovaszSchrijver.Proofs.LinearLines
import LovaszSchrijver.Proofs.SplitCuts
import LovaszSchrijver.Circuits.Model
import LovaszSchrijver.Circuits.Small
import LovaszSchrijver.Circuits.Wires
import Shared.Complexity.Machines.StackEquivalence

/-!
# Lovász–Schrijver proofs need exponential length

Every statement of `Statements`, with its proof.
-/

namespace LSLowerBound

example : ExponentialLength := exponential_length
example : LiftedTseitinIsHard := lifted_tseitin_is_hard
example : ManyLinearLines := many_linear_lines
example : ExponentialLengthSuffices := exponential_length_suffices
example : StrongerRulesGiveShortProofs := stronger_rules_give_short_proofs
example : ExponentialCircuitSize := exponential_circuit_size
example : UnsolvabilityIsHard := unsolvability_is_hard

open BranchAndCut in
/-- One family of constant width is both hard for the three systems and easy with any of the stronger rules. Its `m`th
graph has `4m²` edges. -/
theorem hard_and_easy : ∃ t m₀ c : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    let Φ := liftedTseitin (Margulis.graph m) originCharge t
    Φ.WidthAtMost (8 * (t + 2)) ∧ NeedsMoreLines Φ (2 ^ (4 * m ^ 2)) ∧
      ∀ rule ∈ [RoundAny, MultiplyAny, BranchAny],
        ∃ lines, RefutationWith rule Φ lines ∧ lines.length ≤ c * (4 * m ^ 2) ^ 2 ∧
          ∀ l ∈ lines, HasCubeDegreeLE l.f (4 * (8 * (t + 2))) ∧ {v | l.context v ≠ none}.Subsingleton := by
  obtain ⟨t, m₀, setting⟩ := exists_setting_margulis
  obtain ⟨c, easy⟩ := stronger_rules_give_short_proofs 8 t (by decide)
  refine ⟨t, m₀, c, fun m _ large => ?_⟩
  replace setting := setting m large
  have odd : ∑ u : ZMod m × ZMod m, originCharge u = 1 := by simp [originCharge]
  rw [show 4 * m ^ 2 = Fintype.card (Fin 4 × ZMod m × ZMod m) by simp [sq]]
  exact ⟨widthAtMost_liftedTseitin fun u => (setting.regular u).le, (lifted_tseitin_is_hard _ _ _ _ _ _ setting _ odd).2,
    easy _ _ _ setting.regular _ odd⟩

end LSLowerBound
