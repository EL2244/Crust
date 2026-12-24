import DegreeFalls.SecondExample.GenericSequence
import DegreeFalls.SecondExample.Minors
import DegreeFalls.Transfer.Sublist

/-!
# The second example (Section 10)

Random bilinear forms have the property `Reg(k, a; l, b)`, again because one example is enough. The example is the
Frobenius sequence of a generic form. It is not binary, but it falls under case (b) of Lemma 5.2.

The example is built by deformation. Lemma 10.4 (`Deformation`) gives one rule that adds a variable `y` (`AddY`) and one
that adds a group of variables `x` (`AddX`). Two inductions (`GenericSequence`) apply these rules along the sufficient
condition (`Condition`). A product of minors that is nonzero at the example guarantees the property (`Minors`), and this
file uses it to pass from the generic example to uniform binary forms.
-/

namespace DegreeFalls
open Finset Λ

namespace SecondExample
variable {K α β ι ι' : Type} [Field K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype ι] [Fintype ι']
  {X X' : Finset α} {Y Y' : Finset β} {k a l b : ℕ}

theorem isOpenProperty_linearIndependent [Algebra 𝔽₂ K] : IsOpenProperty fun g : ι → K => LinearIndependent 𝔽₂ g := by
  classical
  intro g curve ζ₀ independent
  simp only [Fintype.linearIndependent_iff] at independent ⊢
  refine Filter.eventually_all.2 fun c => ?_
  by_cases zero : ∑ i, c i • g ζ₀ i = 0
  · exact .of_forall fun _ _ => independent c zero
  · have : IsCurve fun ζ => ∑ i, c i • g ζ i := .sum (fun i => by simpa using (curve i).smul (c i • 1 : K)) _
    exact (this.eventually_ne_zero zero).mono fun _ ne eq => absurd eq ne

variable [CharP K 2]

/-- **Lemma 10.5.** Under the sufficient condition, a generic Frobenius sequence has the property `Reg(k, a; l, b)`. -/
theorem exists_frobenius_sequence [Algebra 𝔽₂ K] [IsAlgClosed K] {M : ℕ} (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (condition : Sufficient M #X #X' #Y #Y' k a l b) :
    ∃ g : α × β → K, LinearIndependent 𝔽₂ g ∧ Reg (fun e : Fin M => conjugate e g) X X' Y Y' k a l b := by
  -- Each of the finitely many conditions is open and has an example, and so is the independence of the coefficients.
  have isOpen (p : ℕ × ℕ) : IsOpenProperty fun g : α × β → K =>
      RegularCopies (fun e : Fin M => conjugate e g) X X' Y Y' b p.1 p.2 (min a (k + p.1)) (min b (l + p.2)) :=
    fun g curve _ reg => eventually_regular (f := fun ζ => copies b fun e : Fin M => conjugate e (g ζ))
      (fun _ => { graded_copies b _ with ideal := isHomogeneous_outside _ _ }) (isLowerSet_Iic _)
      (fun _ => .sum (fun _ => ((curve _).pow _).smul _) _) reg
  obtain ⟨g₀, reg⟩ := IsOpenProperty.exists_forall isOpen (fun p => exists_regularCopies hX hY condition b p.1 p.2)
    (range (a + 1) ×ˢ range (b + 1))
  obtain ⟨g₁, independent⟩ := exists_independent K (Fintype.card (α × β))
  obtain ⟨g, independent, reg, -⟩ := isOpenProperty_linearIndependent.exists_and (.forall isOpen _)
    (independent.comp _ (Fintype.equivFin _).injective) reg
  exact ⟨g, independent, reg_of_finitely_many reg⟩

/-- An independent binary list in the span of a list with the property `Reg` has the property. -/
theorem reg_of_liesIn [Algebra 𝔽₂ K] {f : ι → α × β → 𝔽₂} {g : ι' → α × β → K} (lies : LiesIn f g)
    (reg : Reg g X X' Y Y' k a l b) : Reg f X X' Y Y' k a l b := by
  intro κ s t
  have terms (c : Fin κ) (p : α × β) := var_mul_var_mem_forms (k := 𝔽₂) p.1 (c, p.2)
  have part := lies.regular (Δ := truncated κ X X' Y Y' s t) terms (by decide)
    (isLowerSet_Iic (min a (k + s), min b (l + t))) (isLowerSet_fewMarks ..)
  simp only [map_mul, extend_var] at part
  have reg := reg κ s t
  unfold copies onCopy at reg ⊢
  exact part reg

end SecondExample

open SecondExample in
/-- **Proposition 10.3.** Under the sufficient condition for `M + s` forms, `M` uniform binary forms have the property
`Reg(k, a; l, b)` on any given variables, except with probability `R / 2ˢ`. -/
theorem pr_not_reg_le {K r M s k a l b : ℕ} {X X' : Finset (Fin K)} {Y Y' : Finset (Fin r)} (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (few : M + s < K * r) (condition : Sufficient (M + s) #X #X' #Y #Y' k a l b) :
    (unif (Bilinears M K r)).pr (fun f => ¬ Reg f X X' Y Y' k a l b) ≤ minorsSize #X #Y k a l b / 2 ^ s := by
  obtain ⟨g₀, independent, reg⟩ := exists_frobenius_sequence (K := AlgebraicClosure 𝔽₂) hX hY condition
  obtain ⟨P, d, deg, size, nonzero, guarantees⟩ := exists_minors reg
  obtain ⟨c, card⟩ : ∃ c, M + s + (c + 1) = Fintype.card (Fin K × Fin r) :=
    ⟨K * r - (M + s + 1), by simp only [Fintype.card_prod, Fintype.card_fin]; omega⟩
  calc (unif (Bilinears M K r)).pr (fun f => ¬ Reg f X X' Y Y' k a l b)
      ≤ (unif (Bilinears M K r)).pr (fun f => ¬ ∃ g, P g ≠ 0 ∧ LiesIn f g) :=
        Law.pr_mono _ fun f => mt fun ⟨g, hg, lies⟩ => reg_of_liesIn lies (guarantees g hg)
    _ ≤ (d + 2) / 2 ^ s := (isCutOut_frobeniusSequence independent card).pr_not_liesIn_le card deg nonzero
    _ ≤ minorsSize #X #Y k a l b / 2 ^ s := by gcongr; exact_mod_cast size

end DegreeFalls
