import Bisection.Statements
import Bisection.Rule.Truncation
import Bisection.Run

/-! # The min-sum rule is good (Proposition 7.1)

The computation gives only lower bounds, but it gives them for both colors. An edge is cut unless both ends are red or
both are blue, and a vertex is red unless it is blue.

The rule is in `Rule/Definition`, and it is local (`Rule/Local`). The law of the labels obeys an integral recursion
(`Rule/Densities`), whose integrals are at least sums over a grid (`Rule/Sums`). Since the messages are monotone, these
sums give lower bounds round by round (`Rule/Rounds`, `Rule/Segments`, `Rule/LastStep`). A program computes them
(`Certificate/Program`), `Certificate/Soundness` says what its checks prove, and `Run` runs them. `Rule/Truncation`
passes from the whole series for the field to its first terms. -/

open MeasureTheory

namespace Bisection

/-- An edge is cut unless both ends are red or both are blue. -/
theorem cutProbability_eq {col : Rule} (measurable : Measurable col) :
    cutProbability col = 1 - (gaussians Site).real {Z | col Z root = true ∧ col Z root' = true} -
      (gaussians Site).real {Z | col Z root = false ∧ col Z root' = false} := by
  have both (c : Bool) : MeasurableSet {Z | col Z root = c ∧ col Z root' = c} :=
    measurable (t := {f | f root = c ∧ f root' = c}) (by measurable_set)
  rw [sub_sub, ← measureReal_union (Set.disjoint_left.2 fun Z red blue => by simp_all) (both false),
    ← probReal_compl_eq_one_sub ((both true).union (both false)), cutProbability]
  congr 1
  ext Z
  cases h : col Z root <;> simp [h]

/-- Lower bounds for the two colors bound the bias. -/
theorem bias_le {col : Rule} (measurable : Measurable col) {ε : ℝ}
    (often : ∀ c, 1 / 2 - ε ≤ (gaussians Site).real {Z | col Z root = c}) : bias col ≤ ε := by
  have blue : (gaussians Site).real {Z | col Z root = false} = 1 - redProbability col := by
    have red : MeasurableSet {Z | col Z root = true} := measurable (t := {f | f root = true}) (by measurable_set)
    rw [redProbability, ← probReal_compl_eq_one_sub red]
    congr 1
    ext Z
    simp
  have red : 1 / 2 - ε ≤ redProbability col := often true
  exact abs_le.2 ⟨by linarith, by linarith [often false]⟩

/-- **Proposition 7.1,** for the rule of Section 7.1. -/
theorem isGoodRule_minSumRule : IsGoodRule (minSumRule (2 ^ 18) 241) := by
  have rule := isLocalRule_minSumRule (2 ^ 18) 241
  have truncate (F : Bool → Bool → Prop) := ideal_le_minSumRule (P := fun f => F (f root) (f root')) (v := root)
    (r := 1) (k := 241) (fun f g same => by
      simp only [same root (by simp), same root' (by simp [root'_eq])]) (by norm_num)
  refine ⟨rule, ?_, bias_le rule.measurable fun c => ?_⟩
  · have red := (Certificate.both_ends true).trans (truncate fun a b => a = true ∧ b = true)
    have blue := (Certificate.both_ends false).trans (truncate fun a b => a = false ∧ b = false)
    rw [cutProbability_eq rule.measurable]
    simp only [ite_true, Bool.false_eq_true, ite_false] at red blue
    linarith
  · have often := (Certificate.one_end c).trans (truncate fun a _ => a = c)
    split_ifs at often <;> linarith

end Bisection
