import LubyRackoffSix.Middle.Search
import LubyRackoffSix.Middle.TotalWeight

/-!
# The four middle rounds (Proposition 6.2)

This file puts the main argument together.

1. The transcript falls short by no more than the equations disturb the two collision patterns (`one_sub_middleRatio_le`).
2. They disturb a pattern by no more than the probabilities that the switchings fail (`Words.losesAtMost`).
3. When a switching fails, a witness occurs (`Scene.switchable`).
4. That has probability at most the weight of the witnesses (`Words.ex_pr_occurs_le`).
5. The weight is small (`Words.sum_weight_witness_le`).
-/

namespace LubyRackoffSix
open Finset

variable {G H ι : Type} [Group G] [Group H] [Fintype G] [Fintype H] [Fintype ι]

namespace Words
variable [LinearOrder ι] [LocallyFiniteOrderBot ι] (w : Words ι G H)

/-- The probability that `t` collides with an earlier query `j`, and that the switching for their equation fails. -/
theorem ex_failure_le (t j : ι) :
    ((nextWords w.b w.r).ex fun Y => 𝟙[j < t ∧ Y t = Y j] * w.failure Y t j) ≤
      𝟙[w.r t ≠ w.r j] * (weight (halfSize G H) (w.witnesses t j) / halfSize G H) := by
  refine le_trans ?_ (ind_mul_le_ind_mul fun _ => w.ex_pr_occurs_le t j _)
  rw [← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun Y hY => ?_
  have distinct : Distinct w.r Y := w.outputs.symm.next hY
  calc _ ≤ 𝟙[j < t ∧ Y t = Y j] * (w.placements Y t).pr fun X => w.Occurs Y t j X (w.witnesses t j) :=
        ind_mul_le_ind_mul fun ⟨earlier, collide⟩ => Law.pr_mono _ fun X ⟨config, fails⟩ =>
          not_not.1 (mt (Scene.switchable (s := { t, j, X, Y, earlier, collide, distinct, config })) fails)
    _ ≤ _ := mul_le_mul_of_nonneg_right (ind_mono fun h e => h.1.ne' (distinct.eq e h.2)) (Law.pr_nonneg _ _)

/-- **Inequality (6.1).** On average over `Y`, its equations hardly change the law of the collision pattern of `X`. -/
theorem one_side (few : 24 * Fintype.card ι ≤ halfSize G H) :
    ∃ ε, (∀ Y, LosesAtMost (nextWords w.a w.l) pattern (fit w.r Y) (ε Y)) ∧
      (nextWords w.b w.r).ex ε ≤ 10 * (Fintype.card ι / halfSize G H) ^ 2 + badLuck w.a w.l w.r / halfSize G H := by
  obtain uncrowded | crowded := le_total (crowding w.l / halfSize G H) (1 / 8)
  · refine ⟨fun Y => w.totalFailure Y univ, w.losesAtMost, le_trans ?_ (w.sum_weight_witness_le halfSize_pos few uncrowded)⟩
    simp only [totalFailure, Law.ex_sum, sum_div, mul_div_assoc]
    exact sum_le_sum fun t _ => sum_le_sum fun j _ => w.ex_failure_le t j
  -- If `S ≥ N/8`, then the bound is at least 1.
  · refine ⟨fun _ => 1, fun Y => .of_one_le (fit_nonneg _ _) le_rfl, ?_⟩
    have : 8 * crowding w.l / halfSize G H ≤ badLuck w.a w.l w.r / halfSize G H := div_le_div_of_nonneg_right
      (by unfold badLuck; linarith [relatedness_nonneg w.l w.r, forcedCollisions_nonneg w.a w.l w.r]) (Nat.cast_nonneg _)
    rw [mul_div_assoc] at this
    rw [Law.ex_const]
    linarith [sq_nonneg (Fintype.card ι / halfSize G H : ℝ)]

end Words

variable {a r : ι → G} {l b : ι → H}

/-- **Proposition 6.2.** `1 - Π ≤ 20ρ² + (8(S + S') + 5(W + W') + 1.5(C + C'))/N`. -/
theorem four_middle_rounds (few : 24 * Fintype.card ι ≤ halfSize G H) (inputs : Distinct a l) (outputs : Distinct r b)
    (apart : Distinct l r) :
    1 - middleRatio a l r b ≤
      20 * (Fintype.card ι / halfSize G H) ^ 2 + (badLuck a l r + badLuck b r l) / halfSize G H := by
  let _ : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  let _ : LocallyFiniteOrderBot ι := .ofIic ι (fun t => univ.filter (· ≤ t)) (by simp)
  obtain ⟨ε, left, small⟩ := Words.one_side ⟨a, l, r, b, inputs, outputs, apart⟩ few
  obtain ⟨ε', right, small'⟩ := Words.one_side ⟨b, r, l, a, outputs.symm, inputs.symm, apart.symm⟩ (few.trans_eq halfSize_comm)
  rw [halfSize_comm] at small'
  rw [add_div]
  linarith [one_sub_middleRatio_le left right]

end LubyRackoffSix
