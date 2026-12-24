import FiveNGates.Gates.Fresh
import FiveNGates.Kernel.Concentration

/-!
# If few wires lead into the AND gates (end of Section 9.2)

Then each party holds everything but half of the AND gates. So it holds all `n` inputs, and sends half of the `W`
external arguments. The paper divides the AND gates by breaking their forest into small trees. We reuse the random cut,
which costs a fraction `ν / 2` of the wires between AND gates; the final count has room for that.
-/

namespace FiveNGates.Snipping

open Finset

variable {n : ℕ} {D : Drawing n} {K : Snipping D} {C : Circuit D} {k ν θ : ℝ}

open Classical in
theorem IsModified.le_ex_hiddenBits_of_isCut (modified : K.IsModified C) {X : RandomRegions K.Vertex k}
    (cut : X.IsCut K.kernel ν θ) (ς : Bool) : n - ((1 / 2 + θ) * C.externalCount + ν / 2 * C.childCount) ≤
      X.law.ex fun R => D.hiddenBits (K.region {v | ¬C.IsAnd v} (R ς)) 1 := by
  rw [D.ex_hiddenBits, Circuit.externalCount, Circuit.childCount, mul_sum, mul_sum, ← sum_add_distrib]
  refine sub_le_sub (by simp) (sum_le_sum fun w _ => ?_)
  by_cases head : C.IsAnd (D.head w)
  swap
  · simp [Drawing.Leaves, head, -Circuit.IsAnd]
  by_cases tail : C.IsAnd (D.tail w)
  · have edge : K.IsEdge w := fun x hx =>
      ⟨by rintro rfl; exact tail, by rintro rfl; exact modified.not_isAnd ⟨x, hx, (K.tail_exit hx).symm⟩ tail⟩
    simpa [Drawing.Leaves, head, tail, RandomRegions.sends, -Circuit.IsAnd] using cut.sends_le ς (.inl ⟨w, edge⟩)
  · have : (X.law.pr fun R => K.home (D.head w) ∉ R ς) ≤ 1 / 2 + θ := by
      linarith [X.law.pr_not fun R => K.home (D.head w) ∈ R ς,
        show _ ≤ X.law.pr _ from cut.le_holds ς (K.home (D.head w))]
    simpa [Drawing.Leaves, head, tail, -Circuit.IsAnd] using this

end FiveNGates.Snipping
