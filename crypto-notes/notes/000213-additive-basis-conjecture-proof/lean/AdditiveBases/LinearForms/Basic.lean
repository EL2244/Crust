import AdditiveBases.Background.Families
/-!
# Linear forms, and the members of a basis outside a subspace
-/
noncomputable section
namespace AdditiveBases
open Finset Module MvPolynomial

section Forms
variable {E σ R : Type*} [Fintype σ] [CommRing R]

theorem linearForm_apply (a : σ → R) : linearForm a = ∑ i, C (a i) * X i := by
  simp only [linearForm, Fintype.linearCombination_apply, smul_eq_C_mul]

@[simp] theorem linearForm_single [DecidableEq σ] (i : σ) : linearForm (Pi.single i (1 : R)) = X i := by simp [linearForm]

theorem eval_linearForm (a x : σ → R) : eval x (linearForm a) = ∑ i, a i * x i := by simp [linearForm_apply]

/-- The paper's space Λ of linear forms consists of the homogeneous polynomials of degree 1. -/
theorem range_linearForm : LinearMap.range linearForm = homogeneousSubmodule σ R 1 := by
  rw [linearForm, Fintype.range_linearCombination, homogeneousSubmodule_one_eq_span_X]

theorem isHomogeneous_linearForm (a : σ → R) : (linearForm a).IsHomogeneous 1 := range_linearForm.le ⟨a, rfl⟩

/-- Q_T, the product of the linear forms indexed by `T`. -/
def formProduct (v : E → σ → R) (T : Finset E) : MvPolynomial σ R := ∏ e ∈ T, linearForm (v e)

theorem formProduct_empty (v : E → σ → R) : formProduct v ∅ = 1 := prod_empty

theorem isHomogeneous_formProduct (v : E → σ → R) (T : Finset E) : (formProduct v T).IsHomogeneous #T := by
  simpa [formProduct] using IsHomogeneous.prod T _ _ fun e _ => isHomogeneous_linearForm (v e)

@[simp] theorem allExponents_apply {n : ℕ} (r : ℕ) (i : Fin n) : allExponents n r i = r := by
  simp [allExponents, Finsupp.single_apply]

theorem degree_allExponents (n r : ℕ) : (allExponents n r).degree = r * n := by simp [Finsupp.degree_eq_sum, mul_comm]

end Forms

variable {ι F V : Type*} [Fintype ι] [Field F] [AddCommGroup V] [Module F V]

theorem codim_top : codim (⊤ : Submodule F V) = 0 := finrank_zero_of_subsingleton

/-- A spanning family has at least `codim W` members outside `W`, since they span the quotient. -/
theorem codim_le_outside {v : ι → V} (spans : Submodule.span F (Set.range v) = ⊤) (W : Submodule F V) :
    codim W ≤ outside W (univ.val.map v) := by
  classical
  refine (finrank_le_of_span_eq_top (v := fun e : {e // v e ∉ W} => W.mkQ (v e)) ?_).trans_eq ?_
  · rw [eq_top_iff, ← W.range_mkQ, ← Submodule.map_top, ← spans, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    by_cases inside : v e ∈ W
    · simp [(Submodule.Quotient.mk_eq_zero W).2 inside]
    · exact Submodule.subset_span ⟨⟨e, inside⟩, rfl⟩
  · rw [Fintype.card_subtype, outside_map]
    congr

theorem mul_codim_le_outside {k : ℕ} {v : Fin k → ι → V} (spans : ∀ i, Submodule.span F (Set.range (v i)) = ⊤)
    (W : Submodule F V) : k * codim W ≤ outside W (univ.val.map fun e : Fin k × ι => v e.1 e.2) := by
  rw [← sum_singleton_eq_map, Fintype.sum_prod_type, outside_sum]
  simp only [sum_singleton_eq_map]
  exact le_trans (by simp) (sum_le_sum fun i _ => codim_le_outside (spans i) W)

end AdditiveBases
