import Foundations.Bits.Strings

/-! # Short sums of products, for one way of cutting

Some variables are divided among sides. We collect the rules for writing a function of all of them as a sum of few products, with
one factor for each side. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

variable {E G : Type} {side : E → G}

variable (side) in
/-- f depends only on the variables of the side g. -/
abbrev Local {M : Type} (g : G) (f : (E → F2) → M) : Prop := DependsOn f {e | side e = g}

theorem Local.exists_eq {g : G} {f : (E → F2) → F2} (h : Local side g f) :
    ∃ F : ({e // side e = g} → F2) → F2, ∀ α, f α = F fun e => α e.1 :=
  (dependsOn_iff_exists_comp.1 h).imp fun _ => congrFun

variable [Fintype G]

/-- A product with one factor for each side can be summed over all values of the variables side by side. -/
theorem sum_prod_sides {X : Type} [Fintype E] [Fintype X] (side : E → G) (F : ∀ g, ({e // side e = g} → X) → F2) :
    ∑ α : E → X, ∏ g, F g (fun e => α e.1) = ∏ g, ∑ β, F g β := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_bijective (fun (α : E → X) g (e : {e // side e = g}) => α e.1) ⟨fun α α' same => ?_, fun β => ?_⟩ _ _
    fun _ => rfl
  · exact funext fun e => congrFun (congrFun same (side e)) ⟨e, rfl⟩
  · refine ⟨fun e => β (side e) ⟨e, rfl⟩, funext fun g => funext fun ⟨e, here⟩ => ?_⟩
    subst here
    rfl

variable (side) in
/-- f is a sum of at most N products, each with one factor for each side. -/
def IsShortSum (N : ℕ) (f : (E → F2) → F2) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → G → (E → F2) → F2), Fintype.card I ≤ N ∧ (∀ i g, Local side g (F i g)) ∧
    ∀ α, f α = ∑ i, ∏ g, F i g α

namespace IsShortSum
variable {N N' : ℕ} {f f' : (E → F2) → F2}

theorem congr (h : IsShortSum side N f) (le : N ≤ N') (same : ∀ α, f' α = f α) : IsShortSum side N' f' :=
  let ⟨I, fin, F, few, loc, eq⟩ := h
  ⟨I, fin, F, few.trans le, loc, fun α => (same α).trans (eq α)⟩

theorem product (F : G → (E → F2) → F2) (loc : ∀ g, Local side g (F g)) : IsShortSum side 1 fun α => ∏ g, F g α :=
  ⟨Unit, inferInstance, fun _ => F, by simp, fun _ => loc, fun α => by simp⟩

theorem sum {ι : Type} (S : Finset ι) {f : ι → (E → F2) → F2} (h : ∀ j, IsShortSum side N (f j)) :
    IsShortSum side (#S * N) fun α => ∑ j ∈ S, f j α := by
  choose I fin F few loc eq using h
  refine ⟨Σ j : S, I j.1, inferInstance, fun i => F i.1.1 i.2, ?_, fun i => loc _ _, fun α => ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ N fun j _ => few _).trans (by simp)
  · rw [Fintype.sum_sigma]
    exact (sum_coe_sort S fun j => f j α).symm.trans (sum_congr rfl fun j _ => eq _ α)

/-- **Guessing.** Each side may announce a value from a set R, and all factors may use these values. We guess them, and each side
checks its own. -/
theorem guess {M : Type} (R : Finset M) (value : G → (E → F2) → M) (loc : ∀ g, Local side g (value g))
    (mem : ∀ g α, value g α ∈ R) {f : (G → M) → (E → F2) → F2} (h : ∀ z, IsShortSum side N (f z)) :
    IsShortSum side (#R ^ Fintype.card G * N) fun α => f (fun g => value g α) α := by
  have checked (z : G → M) : IsShortSum side N fun α => (∏ g, if value g α = z g then 1 else 0) * f z α := by
    obtain ⟨I, fin, F, few, locF, eq⟩ := h z
    refine ⟨I, fin, fun i g α => (if value g α = z g then 1 else 0) * F i g α, few, fun i g α α' same => ?_, fun α => ?_⟩
    · simp only [loc g same, locF i g same]
    · simp only [eq, mul_sum, prod_mul_distrib]
  refine (IsShortSum.sum (Fintype.piFinset fun _ : G => R) checked).congr (by simp [Fintype.card_piFinset]) fun α => ?_
  rw [sum_eq_single_of_mem (fun g => value g α) (Fintype.mem_piFinset.2 fun g => mem g α)]
  · simp
  · intro z _ wrong
    obtain ⟨g, hg⟩ := Function.ne_iff.1 wrong
    rw [prod_eq_zero (mem_univ g) (ite_eq_right hg.symm), zero_mul]

end IsShortSum

end CircuitMinimization.Identity
