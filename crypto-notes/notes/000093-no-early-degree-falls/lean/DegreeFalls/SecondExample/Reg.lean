import DegreeFalls.Regularity.Syzygies

/-!
# Copies and marked variables (Section 10.1)

The Kipnis–Shamir system repeats the same bilinear forms for each kernel vector, so regularity has to hold for any
number of copies of the variables `y`. Against Crossbred it has to hold also on the quotients `Λ_{s,t}`, in which the
monomials with many marked variables are zero. The marked variables are those that will be guessed later.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {F α β γ κ ι : Type} [CommRing F] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The bilinear form with the coefficients `g`, in the variables `x` and the copy `c` of the variables `y`. -/
def onCopy [Fintype α] [Fintype β] (g : α × β → F) (c : κ) : Λ F (α ⊕ κ × β) :=
  ∑ p, g p • (var (Sum.inl p.1) * var (Sum.inr (c, p.2)))

/-- The monomials of `Λ_{s,t}`: those in the free variables with at most `s` marked variables `x` and at most `t` marked
variables `y`. -/
def fewMarks (free unmarked : Finset (α ⊕ γ)) (s t : ℕ) : Set (Finset (α ⊕ γ)) :=
  {u | u ⊆ free ∧ #(u \ unmarked).toLeft ≤ s ∧ #(u \ unmarked).toRight ≤ t}

/-- The forms are regular on each `Λ_{s,t}` up to the bidegree `(min a (k + s), min b (l + t))`. -/
def RegOn [Fintype ι] (f : ι → Λ F (α ⊕ γ)) (free unmarked : Finset (α ⊕ γ)) (k a l b : ℕ) : Prop :=
  ∀ s t, Regular bidegree (fun _ => (1, 1)) (Set.Iic (min a (k + s), min b (l + t)))
    (outside F (fewMarks free unmarked s t)) f univ

/-- The list of all copies of the forms `f`. -/
def copies [Fintype α] [Fintype β] (κ : ℕ) (f : ι → α × β → F) (p : Fin κ × ι) : Λ F (α ⊕ Fin κ × β) :=
  onCopy (f p.2) p.1

/-- **Definition 10.1.** The property `Reg(k, a; l, b)` of the forms `f` in the variables `X` and `Y`, of which those in
`X'` and `Y'` are unmarked. It concerns every number of copies. -/
def Reg [Fintype α] [Fintype β] [Fintype ι] (f : ι → α × β → F) (X X' : Finset α) (Y Y' : Finset β) (k a l b : ℕ) :
    Prop :=
  ∀ κ, RegOn (copies κ f) (X.disjSum (univ ×ˢ Y)) (X'.disjSum (univ ×ˢ Y')) k a l b

omit [DecidableEq α] [DecidableEq β] in
theorem onCopy_mem_forms [Fintype α] [Fintype β] (g : α × β → F) (c : κ) : onCopy g c ∈ forms F bidegree (1, 1) :=
  sum_mem fun _ _ => Submodule.smul_mem _ _ (var_mul_var_mem_forms _ _)

omit [DecidableEq α] [DecidableEq β] in
theorem graded_copies [Fintype α] [Fintype β] (κ : ℕ) (f : ι → α × β → F) :
    Graded bidegree (fun _ => (1, 1)) ⊥ (copies κ f) :=
  ⟨.bot _, fun _ => onCopy_mem_forms _ _, fun _ => by decide⟩

theorem isLowerSet_fewMarks (free unmarked : Finset (α ⊕ γ)) (s t : ℕ) : IsLowerSet (fewMarks free unmarked s t) :=
  fun _ _ le ⟨sub, hs, ht⟩ => ⟨le.trans sub, le_trans (by gcongr) hs, le_trans (by gcongr) ht⟩

end
end DegreeFalls
