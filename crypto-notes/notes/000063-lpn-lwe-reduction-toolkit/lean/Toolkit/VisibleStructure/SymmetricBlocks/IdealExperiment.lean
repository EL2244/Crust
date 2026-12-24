import Toolkit.VisibleStructure.SymmetricBlocks.LinearSystem
/-!
# Step 2: the ideal experiment

The ideal experiment draws symmetric blocks `S` and an independent uniform `X`, and puts `A = S X`. The reduction goes the
other way: it is given a uniform `A`, and draws a uniform solution `X`. For a left-invertible `X`, the two give a pair
`(A, X)` the same probability, provided that the equations are independent.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
variable {R : Type} [CommRing R] [Finite R] {n d : ℕ}

/-- The mean of `f A X` in the ideal experiment, on the event that `X` is left-invertible. -/
def ideal (f : Blocks R n d → Mat R n d → ℝ) : ℝ :=
  (unif _).ex fun X => ind (LeftInvertible X) * (symmetricPair R n).ex fun S => f (S * X) X

variable (R n d) in
/-- The paper's `δ`: the ideal probability that `X` is left-invertible and the equations are dependent. -/
def dependence : ℝ := ideal fun (A : Blocks R n d) _ => ind (¬ Independent A)

/-- For each left-invertible `X`, the matrix `A = S X` is uniform among the solutions of (8.3). -/
theorem ex_mul_eq_overSolutions {X : Mat R n d} (h : LeftInvertible X) (F : Blocks R n d → ℝ) :
    ((symmetricPair R n).ex fun S => F (S * X)) = overSolutions (equations · X) F := by
  obtain ⟨Y, inverse⟩ := h
  rw [symmetricPair, ex_map]
  refine ex_sample (equations_add_left X) (equations_onto inverse) (fun U => mirror U * X)
    (fun U => (bothSymmetric_mirror U).equations_mul X) (fun A solution => ?_) F
  obtain ⟨symm, product⟩ := extend_spec inverse solution
  exact ⟨extend X Y A, fun U => by simp only [mirror_add, symm.mirror_eq, Matrix.add_mul, product]⟩

/-- So the ideal experiment can be read backwards: a uniform `A`, and then the solutions `X` for it. -/
theorem ideal_eq (f : Blocks R n d → Mat R n d → ℝ) :
    ideal f = (unif _).ex fun A => overSolutions (equations A) fun X => ind (LeftInvertible X) * f A X := by
  rw [ideal, ex_congr _ fun X => ind_mul_congr fun h => ex_mul_eq_overSolutions h fun A => f A X]
  simp only [overSolutions, ← ex_const_mul]
  rw [ex_comm]
  exact ex_congr _ fun A => ex_congr _ fun X => by ring

/-! ## The distribution of `A` in the ideal experiment -/

/-- The paper's `ω(A)`: the ideal probability of `A`, with a left-invertible `X`, divided by the uniform probability. -/
def weight (A : Blocks R n d) : ℝ := overSolutions (equations A) fun X => ind (LeftInvertible X)

theorem ideal_eq_weight (F : Blocks R n d → ℝ) : (ideal fun A _ => F A) = (unif _).ex fun A => weight A * F A := by
  simp only [ideal_eq, overSolutions_mul_const, weight]

theorem abs_le_weight (A : Blocks R n d) {f : Mat R n d → ℝ} (bounded : ∀ X, |f X| ≤ 1) :
    |overSolutions (equations A) fun X => ind (LeftInvertible X) * f X| ≤ weight A :=
  abs_overSolutions_le _ fun X => (abs_ind_mul_le (bounded X)).trans_eq (mul_one _)

theorem weight_nonneg (A : Blocks R n d) : 0 ≤ weight A :=
  (abs_nonneg _).trans (abs_le_weight A (f := fun _ => 0) (by simp))

theorem weight_le_count (A : Blocks R n d) :
    weight A ≤ Nat.card (Equation d → R) * (unif _).pr (equations A · = 0) :=
  (overSolutions_mono _ fun X => by unfold ind; split <;> norm_num).trans_eq (overSolutions_one _)

/-- The weight exceeds `1` only if the equations are dependent. -/
theorem weight_le (A : Blocks R n d) : weight A ≤ 1 + weight A * ind (¬ Independent A) := by
  by_cases independent : Independent A
  · rw [ind_neg (not_not.2 independent), mul_zero, add_zero]
    obtain ⟨N, inverse⟩ := independent
    refine (weight_le_count A).trans_eq ?_
    rw [pr_of_onto (equations_add_right A) fun y => ⟨_, solves_system inverse y⟩]
    exact mul_inv_cancel₀ (Nat.cast_pos.2 Nat.card_pos).ne'
  · rw [ind_pos independent]; linarith

/-- Given a uniform `A`, the map `draw` finds a left-invertible solution `X` as the ideal experiment does, up to `δ`. -/
def DrawsSolutions (draw : Blocks R n d → Law (Mat R n d)) (δ : ℝ) : Prop :=
  ∀ f : Blocks R n d → Mat R n d → ℝ, (∀ A X, |f A X| ≤ 1) →
    |((unif _).ex fun A => (draw A).ex fun X => ind (LeftInvertible X) * f A X) - ideal f| ≤ δ

theorem DrawsSolutions.mono {draw : Blocks R n d → Law (Mat R n d)} {δ δ' : ℝ} (close : DrawsSolutions draw δ)
    (le : δ ≤ δ') : DrawsSolutions draw δ' := fun f bounded => (close f bounded).trans le

end
end Toolkit.SymmetricBlocks
