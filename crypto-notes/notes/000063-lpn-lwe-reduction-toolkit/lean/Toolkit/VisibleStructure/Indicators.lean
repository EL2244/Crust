import Toolkit.Background
/-!
# Means over an event

The reductions of this section may give up, and then they contribute nothing to the advantage. So the quantities that we
compare have the form `μ.ex fun x => ind (E x) * f x`: the part of the mean of `f` that comes from the event `E`.
-/
namespace Toolkit.Factoring
noncomputable section
open Classical Law
variable {α : Type} {P Q : Prop} {a b : ℝ}

/-- The indicator of an event: `1` if it holds, and `0` otherwise. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_pos (h : P) : ind P = 1 := ite_eq_left h

theorem ind_neg (h : ¬ P) : ind P = 0 := ite_eq_right h

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

theorem ind_congr (h : P ↔ Q) : ind P = ind Q := congrArg _ (propext h)

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [ind, p, q]

theorem ind_mul_congr (h : P → a = b) : ind P * a = ind P * b := by
  by_cases p : P
  · rw [h p]
  · rw [ind_neg p, zero_mul, zero_mul]

theorem ind_mul_le (nonneg : 0 ≤ b) (h : P → a ≤ b) : ind P * a ≤ b := by
  by_cases p : P
  · simpa [ind_pos p] using h p
  · simpa [ind_neg p] using nonneg

theorem abs_ind_mul_le (h : |a| ≤ b) : |ind P * a| ≤ ind P * b := by
  rw [abs_mul, abs_of_nonneg (ind_nonneg P)]
  exact mul_le_mul_of_nonneg_left h (ind_nonneg P)

theorem abs_ind_mul_le_one (h : |a| ≤ 1) : |ind P * a| ≤ 1 :=
  (abs_ind_mul_le h).trans (ind_mul_le zero_le_one fun _ => le_rfl)

theorem ex_ind (μ : Law α) (E : α → Prop) : (μ.ex fun x => ind (E x)) = μ.pr E := rfl

end
end Toolkit.Factoring
