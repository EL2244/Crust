import KRW.Formulas.Logarithms
import Shared.Complexity.Boolean.Formula

/-!
# The cost of a formula

Depth and the logarithm of size obey the same rules: negation is free, a gate adds at most one, and costs add under
substitution. Almost everything else is proved for both measures at once from these rules (compare Proposition 14.1).
-/

noncomputable section

namespace KRW

open Complexity

variable {ι κ : Type} {M : Measure} {d : ℝ}

namespace Measure

/-- The depth of a formula, or the logarithm of its size. -/
def cost : Measure → DeMorganFormula ι → ℝ
  | .depth, F => F.depth
  | .logSize, F => lg F.size

theorem cost_nonneg (F : DeMorganFormula ι) : 0 ≤ M.cost F := by cases M <;> simp [cost, lg_nonneg]

theorem cost_le_depth (F : DeMorganFormula ι) : M.cost F ≤ F.depth := by
  cases M
  exacts [le_rfl, lg_le_natCast_iff.2 F.size_le_two_pow_depth]

theorem lg_size_le_cost (F : DeMorganFormula ι) : lg F.size ≤ M.cost F := by
  cases M
  exacts [cost_le_depth (M := .logSize) F, le_rfl]

@[simp] theorem cost_const (b : Bool) : M.cost (.const b : DeMorganFormula ι) = 0 := by
  cases M <;> simp [cost, DeMorganFormula.size, DeMorganFormula.depth]

@[simp] theorem cost_lit (i : ι) (b : Bool) : M.cost (.lit i b) = 0 := by
  cases M <;> simp [cost, DeMorganFormula.size, DeMorganFormula.depth]

@[simp] theorem cost_negation (F : DeMorganFormula ι) : M.cost F.negation = M.cost F := by cases M <;> simp [cost]

/-- **Fact 8.1(a).** Costs add under substitution. -/
theorem cost_subst {σ : ι → DeMorganFormula κ} (hd : 0 ≤ d) (h : ∀ i, M.cost (σ i) ≤ d) (F : DeMorganFormula ι) :
    M.cost (F.subst σ) ≤ M.cost F + d := by
  cases M
  · have : ((F.subst σ).depth : ℝ) ≤ F.depth + ⌊d⌋₊ := by
      exact_mod_cast F.depth_subst_le fun i => Nat.le_floor (h i)
    exact this.trans (add_le_add le_rfl (Nat.floor_le hd))
  · have bound : lg ⌊(2 : ℝ) ^ d⌋₊ ≤ d := (lg_le_iff hd).2 (Nat.floor_le (by positivity))
    exact (lg_mono (F.size_subst_le fun i => Nat.le_floor ((lg_le_iff hd).1 (h i)))).trans
      ((lg_mul_le _ _).trans (add_le_add le_rfl bound))

theorem cost_and {F G : DeMorganFormula ι} (hF : M.cost F ≤ d) (hG : M.cost G ≤ d) : M.cost (F.and G) ≤ d + 1 := by
  cases M
  · simpa [cost, DeMorganFormula.depth] using And.intro hF hG
  · exact lg_add_le hF hG

end Measure

end KRW
