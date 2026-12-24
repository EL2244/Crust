import ShannonKEM.GeneralForm.Probability
import Shared.Probability.Basic
/-!
# Rational means are expectations

The failure bound and the general theorem on classical attackers are proved with rational numbers.
This file translates their means and probabilities into those of the statements.
-/
namespace ShannonKEM.KEM.Bridge
variable {α : Type}

theorem cast_avg [Finite α] [Nonempty α] (f : α → ℚ) :
    ((avg f : ℚ) : ℝ) = (unif α).ex fun a => (f a : ℝ) := by
  have := Fintype.ofFinite α
  rw [ex_unif, avg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  push_cast
  rfl

theorem cast_ind (p : Prop) [Decidable p] : ((ind p : ℚ) : ℝ) = if p then 1 else 0 := by
  by_cases h : p <;> simp [ind, h]

theorem cast_Pr [Finite α] [Nonempty α] (E : α → Prop) : ((Pr E : ℚ) : ℝ) = (unif α).pr E := by
  classical
  rw [Pr, cast_avg, Law.pr_eq]
  exact Law.ex_congr _ fun _ => cast_ind _

end ShannonKEM.KEM.Bridge
