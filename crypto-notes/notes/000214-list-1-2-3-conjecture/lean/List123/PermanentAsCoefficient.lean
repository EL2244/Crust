import List123.Forms

/-!
# Permanents as coefficients

This is Section 2.1. To multiply out a product of linear forms, we pick a variable from each form in all possible ways. The
picks that give a squarefree monomial are the generalized diagonals of a submatrix, so its coefficient is a permanent.
-/

open Finset MvPolynomial

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype ι]

/-- The monomial that results from picking the variable `g j` from each form `j`. -/
noncomputable def picked (g : ι → σ) : σ →₀ ℕ := ∑ j, Finsupp.single (g j) 1

theorem prod_X_eq_monomial_picked (g : ι → σ) : ∏ j, X (g j) = monomial (picked g) (1 : K) :=
  (monomial_sum_one _ _).symm

theorem picked_apply [DecidableEq σ] (g : ι → σ) (i : σ) : picked g i = #{j | g j = i} := by
  simp only [picked, Finsupp.finsetSum_apply, Finsupp.single_apply, card_filter]

theorem picked_pos {g : ι → σ} {i : σ} : 0 < picked g i ↔ ∃ j, g j = i := by
  classical simp [picked_apply, card_pos, Finset.Nonempty]

/-- The picks that give the same squarefree monomial differ by a permutation of the forms. -/
theorem picked_eq_picked {g : ι → σ} {cols : ι ↪ σ} : picked g = picked cols ↔ ∃ π : Equiv.Perm ι, cols ∘ π.symm = g := by
  constructor
  · intro h
    choose ρ hρ using fun j => picked_pos.1 (h ▸ picked_pos.2 ⟨j, rfl⟩ : 0 < picked g (cols j))
    have hinj : ρ.Injective := fun j j' e => cols.injective (by rw [← hρ, ← hρ, e])
    refine ⟨.ofBijective ρ (Finite.injective_iff_bijective.1 hinj), ?_⟩
    exact (Equiv.comp_symm_eq _ _ _).2 (funext hρ).symm
  · rintro ⟨π, rfl⟩
    exact Equiv.sum_comp π.symm fun j => Finsupp.single (cols j) 1

variable [DecidableEq ι] [Fintype σ]

/-- Multiplying out the product of the forms. -/
theorem coeff_prod_rowForm [DecidableEq σ] (A : Matrix ι σ K) (d : σ →₀ ℕ) :
    (∏ j, rowForm A j).coeff d = ∑ g : ι → σ, if picked g = d then ∏ j, A j (g j) else 0 := by
  simp only [Matrix.toMvPolynomial, Fintype.prod_sum, ← monomial_sum_prod, coeff_sum, coeff_monomial]
  rfl

/-- The coefficient of a squarefree monomial is the permanent of the columns of its variables. -/
theorem coeff_prod_rowForm_eq_permanent (A : Matrix ι σ K) (cols : ι ↪ σ) :
    (∏ j, rowForm A j).coeff (picked cols) = (A.submatrix id cols).permanent := by
  classical
  rw [coeff_prod_rowForm, Matrix.permanent]
  refine (Fintype.sum_of_injective (fun π : Equiv.Perm ι => cols ∘ π.symm) ?_ _ _ ?_ fun π => ?_).symm
  · exact fun π π' h => Equiv.symm_bijective.injective (Equiv.ext fun j => cols.injective (congrFun h j))
  · exact fun g hg => ite_eq_right (mt picked_eq_picked.1 hg)
  · rw [ite_eq_left (picked_eq_picked.2 ⟨π, rfl⟩)]
    exact Fintype.prod_equiv π _ _ (by simp)

/-- A squarefree monomial in the product of the forms gives a nonzero permanent with all the rows. -/
theorem HasMonomialDividing.exists_permanent_ne_zero {A : Matrix ι σ K} {c : σ → ℕ}
    (h : HasMonomialDividing (∏ j, rowForm A j) c) (hc : ∀ i, c i ≤ 1) :
    ∃ cols : ι ↪ σ, (A.submatrix id cols).permanent ≠ 0 ∧ ∀ j, 0 < c (cols j) := by
  classical
  obtain ⟨d, hd, hdc⟩ := h
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero (coeff_prod_rowForm A d ▸ hd)
  obtain rfl : picked g = d := by_contra fun hne => hg (ite_eq_right hne)
  have hinj : g.Injective := fun j j' e =>
    card_le_one.1 (picked_apply g (g j') ▸ (hdc _).trans (hc _)) j (by simpa) j' (by simp)
  exact ⟨⟨g, hinj⟩, coeff_prod_rowForm_eq_permanent A _ ▸ hd, fun j => (picked_pos.2 ⟨j, rfl⟩).trans_le (hdc _)⟩

end List123
