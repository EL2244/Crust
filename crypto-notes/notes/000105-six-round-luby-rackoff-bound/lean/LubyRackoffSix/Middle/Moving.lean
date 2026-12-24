import LubyRackoffSix.Rounds

/-!
# Moving a set of balls

Think of the query `i` as a ball in the bin `X i`. Ties multiply on the left, so they survive if a set of balls that is tied
to no other ball is moved by a multiplication on the right. An equation between a ball that can be moved in this way and one
that stays is then independent of everything else. This is the only source of independence that the middle rounds need.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H ι : Type} [Group G] {μ : Law (ι → G)} {R : ι → Prop} {E : (ι → G) → Prop} {i j : ι}

open Classical in
/-- Move the balls in `R` by `δ`. -/
def move (R : ι → Prop) (δ : G) (X : ι → G) (i : ι) : G := X i * if R i then δ else 1

/-- A tie is not disturbed if both its ends move, or neither does. -/
theorem move_tie (h : R i ↔ R j) (c c' δ : G) (X : ι → G) :
    c * move R δ X i = c' * move R δ X j ↔ c * X i = c' * X j := by
  by_cases hj : R j <;> simp [move, h, hj, ← mul_assoc]

/-- Moving the balls in `R` does not change the law `μ`. -/
def Movable (μ : Law (ι → G)) (R : ι → Prop) : Prop := ∀ δ, μ.map (move R δ) = μ

theorem Movable.cond (h : Movable μ R) (invariant : ∀ δ X, E (move R δ X) ↔ E X) : Movable (μ.cond E) R := fun δ => by
  simpa only [h δ, invariant] using (μ.cond_map (move R δ) E).symm

variable [Fintype G]

/-- After a random round, any union of classes of its inputs is movable. -/
theorem movable_nextWords [Fintype H] (u : ι → G) {v : ι → H} (closed : ∀ i j, v i = v j → R i → R j) :
    Movable (nextWords u v) R := fun δ => by
  classical
  have seen i : (∃ j, v j = v i ∧ R j) ↔ R i := ⟨fun ⟨j, e, h⟩ => closed j i e h, fun h => ⟨i, rfl, h⟩⟩
  rw [nextWords, law_map]
  refine Eq.trans (law_congr fun f => funext fun i => ?_)
    (law_comp (law_mul_right fun x : H => if ∃ j, v j = x ∧ R j then δ else 1) _)
  simp only [move, Pi.mul_apply, seen, mul_assoc]

/-- An equation between a ball that moves and one that stays holds with probability `1/|G|`, independently of any event that
the move does not affect. -/
theorem Movable.pr_equation_and (h : Movable μ R) (invariant : ∀ δ X, E (move R δ X) ↔ E X) (moves : R i) (stays : ¬R j) (c : G) :
    (μ.pr fun X => X i = c * X j ∧ E X) = μ.pr E / Fintype.card G := by
  have fiber δ : (μ.pr fun X => (X i)⁻¹ * (c * X j) = δ ∧ E X) = μ.pr fun X => X i = c * X j ∧ E X := by
    conv_rhs => rw [← h δ, Law.pr_map]
    refine μ.pr_congr fun X => ?_
    rw [invariant, inv_mul_eq_iff_eq_mul, eq_comm]
    simp [move, moves, stays]
  rw [μ.pr_eq_sum_fiber E fun X => (X i)⁻¹ * (c * X j)]
  simp [fiber]

end LubyRackoffSix
