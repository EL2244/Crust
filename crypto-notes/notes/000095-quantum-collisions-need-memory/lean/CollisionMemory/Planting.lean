import CollisionMemory.Model.Outputs

/-! # Other forms of the effect of a planted collision -/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- A uniform function stays uniform when one of its values is drawn again. -/
theorem ex_redraw (i : X) (φ : (X → Y) → ℝ) :
    (unif (X → Y)).ex φ = (unif (X → Y)).ex fun f => (unif Y).ex fun y => φ (update f i y) := by
  rw [unif_fun]
  exact Law.ex_pi_update _ i φ

theorem ex_redraw_two (i j : X) (φ : (X → Y) → ℝ) : (unif (X → Y)).ex φ =
    (unif (X → Y)).ex fun f => (unif Y).ex fun y => (unif Y).ex fun y' => φ (update (update f i y) j y') :=
  (ex_redraw j φ).trans (ex_redraw i _)

/-- The sum over the ordered pairs of different positions. -/
def sumPairs (φ : X → X → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, φ i j

theorem sumPairs_mono {φ ψ : X → X → ℝ} (h : ∀ i j, i ≠ j → φ i j ≤ ψ i j) : sumPairs φ ≤ sumPairs ψ :=
  sum_le_sum fun i _ => sum_le_sum fun j hj => h i j (ne_of_mem_erase hj).symm

theorem sumPairs_congr {φ ψ : X → X → ℝ} (h : ∀ i j, i ≠ j → φ i j = ψ i j) : sumPairs φ = sumPairs ψ :=
  sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (ne_of_mem_erase hj).symm

theorem sumPairs_eq (φ : X → X → ℝ) : sumPairs φ = ∑ i, ∑ j, φ i j - ∑ i, φ i i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))

theorem sumPairs_const (c : ℝ) : sumPairs (fun _ _ : X => c) = Fintype.card X * (Fintype.card X - 1) * c := by
  simp only [sumPairs_eq, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem sumPairs_sub (φ ψ : X → X → ℝ) : sumPairs (fun i j => φ i j - ψ i j) = sumPairs φ - sumPairs ψ := by
  simp only [sumPairs, sum_sub_distrib]

theorem ex_sumPairs {C : Type} (μ : Law C) (φ : C → X → X → ℝ) :
    μ.ex (fun c => sumPairs (φ c)) = sumPairs fun i j => μ.ex fun c => φ c i j := by
  simp only [sumPairs, Law.ex_sum]

/-- The change in the mean of `a` when the value at `i` is copied to `j`. -/
def copyEffect (a : (X → Y) → ℝ) (i j : X) : ℝ :=
  (unif (X → Y)).ex (fun f => a (update f j (f i))) - (unif (X → Y)).ex a

theorem plantedEffect_eq_sumPairs (a : (X → Y) → ℝ) : plantedEffect a = sumPairs (copyEffect a) := by
  simp only [sumPairs_eq, plantedEffect, copyEffect, Law.ex_sub, update_eq_self, sub_self, sum_const_zero, sub_zero]

end CollisionMemory
