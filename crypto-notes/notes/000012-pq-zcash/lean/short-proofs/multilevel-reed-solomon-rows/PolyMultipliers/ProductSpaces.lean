import PolyMultipliers.NameBound
import PolyMultipliers.RankKeepingHash
/-! Product spaces, directions, polynomials from coefficients. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {α β β' : Type} [Fintype α] [Fintype β] [Fintype β']
lemma Pr_prod_mono {E : α × β → Prop} {E' : α × β' → Prop}
    (h : ∀ a, Pr (fun b => E (a, b)) ≤ Pr fun b => E' (a, b)) : Pr E ≤ Pr E' := by
  rw [Pr_prod, Pr_prod]
  gcongr with a
  exact h a

lemma Pr_swap (E : α × β → Prop) : Pr E = Pr fun c : β × α => E c.swap :=
  (Pr_equiv (Equiv.prodComm β α) E).symm

lemma Pr_snd_eq [Nonempty α] (E : β → Prop) : Pr (fun c : α × β => E c.2) = Pr E := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma Pr_both {E : α → Prop} {E' : β → Prop} : Pr (fun c : α × β => E c.1 ∧ E' c.2) ≤ Pr E * Pr E' := by
  simpa using Pr_prod_le (E := fun c : α × β => E c.1 ∧ E' c.2) (Bad := E) (Pr_nonneg E') le_rfl
    (fun _ _ => Pr_mono fun _ h => h.2) fun _ h => (Pr_false fun _ h' => h h'.1).le

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup α] [AddCommGroup β]
/-- an affine condition is no likelier than its homogeneous form along a direction -/
lemma Pr_dir (ι : β → α) (hι : ∀ p q, ι (p + q) = ι p + ι q) (f : α → V)
    (hf : ∀ x y, f (x + y) = f x + f y) (N : Submodule E V) (b : V) :
    Pr (fun x => b + f x ∈ N) ≤ Pr fun p => f (ι p) ∈ N := by
  rw [← Pr_snd_eq (α := β), ← Pr_equiv (Equiv.prodShear (Equiv.refl β) fun p => Equiv.addRight (ι p)),
    Pr_swap]
  refine Pr_prod_le' (Pr_nonneg _) fun x => ?_
  show Pr (fun p => b + f (x + ι p) ∈ N) ≤ _
  by_cases h : ∃ p, b + f (x + ι p) ∈ N
  · obtain ⟨p₀, h⟩ := h
    rw [← Pr_equiv (Equiv.addRight p₀)]
    refine Pr_mono fun p hp => ?_
    have := N.sub_mem hp h
    simp only [Equiv.coe_addRight, hι, hf] at this
    convert this using 1
    abel
  · exact (Pr_false fun p hp => h ⟨p, hp⟩).trans_le (Pr_nonneg _)
end

variable {K : Type} [Field K] {ρ e r : ℕ}
lemma poly_add (c c' : Fin ρ → K) : poly (c + c') = poly c + poly c' := by
  simp [poly, add_mul, sum_add_distrib]
lemma poly_smul (a : K) (c : Fin ρ → K) : poly (a • c) = C a * poly c := by
  simp [poly, mul_sum, mul_assoc]
lemma poly_degree (c : Fin ρ → K) : (poly c).degree < ρ := degree_sum_fin_lt c
lemma poly_inj : Function.Injective (poly : (Fin ρ → K) → K[X]) := fun c c' h => funext fun j => by
  simpa [poly, coeff_X_pow, Fin.val_inj] using congrArg (coeff · j) h

end PolyMultLevels
