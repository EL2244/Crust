import Toolkit.VisibleStructure.Indicators
/-!
# Uniform solutions of linear equations

Linear equations are an additive map `L` between finite abelian groups. They are independent if `L` is onto, and then a
fraction `1 / |H|` of all values are solutions. The main lemma recognizes a sampler of uniform solutions.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Factoring
variable {C G H : Type} [AddCommGroup C] [Finite C] [AddCommGroup G] [Finite G] [AddCommGroup H]

/-- The sum of `f` over the solutions of `L x = 0`, divided by the number of solutions that independent equations have. -/
def overSolutions (L : G → H) (f : G → ℝ) : ℝ := Nat.card H * (unif G).ex fun x => ind (L x = 0) * f x

theorem overSolutions_mono (L : G → H) {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : overSolutions L f ≤ overSolutions L g :=
  mul_le_mul_of_nonneg_left (ex_mono _ fun x => mul_le_mul_of_nonneg_left (h x) (ind_nonneg _)) (Nat.cast_nonneg _)

theorem abs_overSolutions_le (L : G → H) {f g : G → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |overSolutions L f| ≤ overSolutions L g := by
  rw [overSolutions, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_ex_le _ _).trans (ex_mono _ fun x => abs_ind_mul_le (h x))) (Nat.cast_nonneg _)

theorem overSolutions_mul_const (L : G → H) (f : G → ℝ) (a : ℝ) :
    overSolutions L (fun x => f x * a) = overSolutions L f * a := by
  simp only [overSolutions, ← mul_assoc, ex_mul_const]

theorem overSolutions_one (L : G → H) : overSolutions L (fun _ => 1) = Nat.card H * (unif G).pr (L · = 0) := by
  simp only [overSolutions, mul_one, ex_ind]

variable [Finite H] {L : G → H} (additive : ∀ x y, L (x + y) = L x + L y)
include additive

/-- Independent equations take each value equally often. -/
theorem pr_of_onto (onto : Function.Surjective L) (y : H) : (unif G).pr (L · = y) = (Nat.card H : ℝ)⁻¹ :=
  (ex_unif_onto L additive onto fun z => ind (z = y)).trans ((mass_unif' y).trans (one_div _))

/-- Suppose that `sample` always gives a solution, and that shifting its coins can shift its result by any solution.
Then it gives a uniform solution. -/
theorem ex_sample (onto : Function.Surjective L) (sample : C → G) (solves : ∀ c, L (sample c) = 0)
    (shifts : ∀ u, L u = 0 → ∃ c₀, ∀ c, sample (c + c₀) = sample c + u) (f : G → ℝ) :
    ((unif C).ex fun c => f (sample c)) = overSolutions L f := by
  have mean : ((unif G).ex fun x => ind (L x = 0) * f x)
      = (unif G).pr (L · = 0) * (unif C).ex fun c => f (sample c) :=
    calc _ = (unif C).ex fun c => (unif G).ex fun u => ind (L u = 0) * f (sample c + u) := by
          refine (ex_const _ _).symm.trans (ex_congr _ fun c => ?_)
          rw [← ex_unif_add_left (sample c)]
          simp only [additive, solves, zero_add]
      _ = _ := by
          rw [ex_comm, ← ex_ind, ← ex_mul_const]
          refine ex_congr _ fun u => (ex_const_mul _ _ _).trans (ind_mul_congr fun solution => ?_)
          obtain ⟨c₀, shift⟩ := shifts u solution
          simp only [← shift]
          exact ex_unif_add_right c₀ fun c => f (sample c)
  rw [overSolutions, mean, pr_of_onto additive onto, mul_inv_cancel_left₀ (Nat.cast_pos.2 Nat.card_pos).ne']

/-- Given any way to solve `L x = y`, a uniform value is corrected to a uniform solution of `L x = 0`. -/
theorem ex_corrected (solve : H → G) (solves : ∀ y, L (solve y) = y) (f : G → ℝ) :
    ((unif G).ex fun x => f (x - solve (L x))) = overSolutions L f := by
  refine ex_sample additive (fun y => ⟨_, solves y⟩) (fun x => x - solve (L x)) (fun x => ?_) (fun u solution => ?_) f
  · exact add_right_cancel (b := L (solve (L x))) (by rw [← additive, sub_add_cancel, solves, zero_add])
  · exact ⟨u, fun x => by simp only [additive, solution, add_zero, sub_add_eq_add_sub]⟩

end
end Toolkit.SymmetricBlocks
