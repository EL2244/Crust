import Reproof.DrawReplacement
import Reproof.FreezingAndKeyedLeaf
/-! Indicators of events. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

def ind (p : Prop) : ℝ := if p then 1 else 0
theorem Pr_ind {α : Type} (μ : Law α) (p : α → Prop) : μ.Pr p = μ.E fun a => ind (p a) := rfl
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases a : p
  · simp [ind, a, h a]
  · simp only [ind, a, ite_false]; split_ifs <;> norm_num
theorem sum_ind {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∑ a, ind (p a) = (univ.filter p).card := by
  rw [← sum_boole]; exact sum_congr rfl fun a _ => by unfold ind; congr
end Reproofs
