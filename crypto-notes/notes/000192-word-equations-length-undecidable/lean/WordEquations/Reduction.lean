import WordEquations.Gadgets
import Shared.Complexity.PolyTime.Calculus.Finset

/-!
# From a polynomial to a word equation

Given one gadget `M` for multiplication, the reduction is a short program. It introduces an unknown for each product
that is formed in evaluating the monomials of `f`, with a copy of `M` for each. The condition `f = 0` is then a linear
equation. A monomial is written as the list of its factors, so the products in question are the suffixes of these lists.
-/

namespace WordEquations

variable {α ι : Type} {d : ℕ} {M : Gadget α (Fin 3)}

/-! ## Polynomials as linear forms in their monomials -/

/-- The value of a monomial. -/
def monomialValue (ξ : ι → ℕ) (l : List ι) : ℕ := (l.map ξ).prod

/-- The polynomial with the given terms, as a linear form in monomials. -/
noncomputable def formInMonomials (d : ℕ) (terms : Finset (ℤ × List ℕ)) : AffineForm (List (Fin d)) :=
  ⟨(Complexity.sorted terms).map fun t => (t.1, (List.finRange d).flatMap fun i => .replicate (t.2.getD i.val 0) i), 0⟩

theorem eval_formInMonomials (f : MvPolynomial (Fin d) ℤ) (ξ : Fin d → ℕ) :
    (formInMonomials d (termsOf f)).eval (monomialValue ξ) = f.eval fun i => (ξ i : ℤ) := by
  have value (s : Fin d → ℕ) :
      monomialValue ξ ((List.finRange d).flatMap fun i => .replicate (s i) i) = ∏ i, ξ i ^ s i := by
    rw [Fin.prod_univ_def]
    induction List.finRange d <;> simp_all [monomialValue]
  simp only [formInMonomials, AffineForm.eval, List.map_map, Function.comp_def, value, Complexity.sum_map_sorted]
  rw [termsOf, Finset.sum_image fun s _ t _ h => by simpa using congrArg Prod.snd h, MvPolynomial.eval_eq']
  simp

/-! ## The reduction -/

/-- Ties the unknown of a monomial to that of the monomial with one factor less. -/
def monomialGadget (M : Gadget α (Fin 3)) : List ι → Gadget α (ι ⊕ List ι)
  | [] => .linear ⟨[(1, .inr [])], -1⟩
  | i :: l => M.on ![.inl i, .inr l, .inr (i :: l)]

/-- The linear equation `F = 0`, with the gadgets for all suffixes of its monomials. -/
def polynomialGadget (M : Gadget α (Fin 3)) (F : AffineForm (List (Fin d))) : Gadget α (Fin d) :=
  let products := Gadget.all (F.terms.flatMap fun t => t.2.tails) (monomialGadget M)
  (products.and (.linear (F.rename .inr))).project

/-- **The reduction.** Padding gives the unknowns that the gadgets introduce their trivial equations. -/
noncomputable def reduction (M : Gadget α (Fin 3)) (d : ℕ) (terms : Finset (ℤ × List ℕ)) : ConstrainedEquation α :=
  (polynomialGadget M (formInMonomials d terms)).toEquation.pad

/-! ## It is correct -/

/-- The numbers `η` follow, at one monomial, the recursion by which monomials are evaluated. -/
def FollowsRecursion (ξ : ι → ℕ) (η : List ι → ℕ) : List ι → Prop
  | [] => η [] = 1
  | i :: l => η (i :: l) = ξ i * η l

theorem eq_monomialValue {ξ : ι → ℕ} {η : List ι → ℕ} {l : List ι} (h : ∀ s ∈ l.tails, FollowsRecursion ξ η s) :
    η l = monomialValue ξ l := by
  induction l with
  | nil => exact h [] (by simp)
  | cons i l ih =>
    rw [List.tails_cons, List.forall_mem_cons] at h
    exact h.1.trans (congrArg _ (ih h.2))

theorem defines_monomialGadget (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1) : ∀ l : List ι,
    (monomialGadget M l).Defines fun ζ => FollowsRecursion (fun i => ζ (.inl i)) (fun s => ζ (.inr s)) l
  | [] => (Gadget.defines_linear _).congr fun _ => by simp [FollowsRecursion]; omega
  | _ :: _ => hM.on _

theorem defines_polynomialGadget [Nonempty α] (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1)
    (F : AffineForm (List (Fin d))) : (polynomialGadget M F).Defines fun ξ => F.eval (monomialValue ξ) = 0 := by
  have products := Gadget.Defines.all (F.terms.flatMap fun t => t.2.tails) (defines_monomialGadget hM)
  refine (products.and (Gadget.defines_linear _)).project.congr fun ξ => ?_
  simp only [List.forall_mem_flatMap, AffineForm.eval_rename, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨η, recursion, zero⟩
    rwa [AffineForm.eval_congr fun t ht => eq_monomialValue (recursion t ht)] at zero
  · exact fun zero => ⟨monomialValue ξ, fun _ _ s _ => by cases s <;> rfl, zero⟩

/-- Every variable occurs exactly once on each side, X₀, …, X_{d-1} are among them, and their lengths are exactly the
zeros of `f`. -/
theorem reduction_correct [Nonempty α] (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1) (f : MvPolynomial (Fin d) ℤ) :
    let I := reduction M d (termsOf f)
    I.IsStrictlyRegular ∧ (∀ i < d, i ∈ I.equation.variables) ∧ ∀ x : Fin d → ℕ,
      (∃ σ, I.IsSolution σ ∧ ∀ i : Fin d, (σ i).length = x i) ↔ f.eval (fun i => (x i : ℤ)) = 0 := by
  have h := defines_polynomialGadget hM (formInMonomials d (termsOf f))
  simp only [eval_formInMonomials] at h
  simp only [reduction, ConstrainedEquation.isSolution_pad]
  exact ⟨ConstrainedEquation.isStrictlyRegular_pad h.isStrictlyRegular_toEquation,
    fun _ hi => ConstrainedEquation.variables_subset_pad (Gadget.mem_variables_toEquation hi), h.lengths_toEquation⟩

end WordEquations
