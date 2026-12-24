import Mathlib

/-!
# Integer matrices of low rank

The columns of an integer matrix span a free abelian group. So a matrix of low rank has a short factorization, and no
denominators are needed for it.
-/

namespace ThresholdCircuits

/-- Over the integers, or any principal ideal domain, a matrix of rank at most `k` is a sum of `k` products of a
function of the row and a function of the column. -/
theorem exists_sum_mul_of_rank_le {α β R : Type} [Fintype β] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {T : Matrix α β R} {k : ℕ} (h : T.rank ≤ k) :
    ∃ (f : α → Fin k → R) (g : Fin k → β → R), ∀ x y, T x y = ∑ i, f x i * g i y := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  let columns := Submodule.span R (Set.range T.col)
  have : Module.Finite R columns := .span_of_finite R (Set.finite_range _)
  have basis := Module.finBasisOfFinrankEq R columns T.rank_eq_finrank_span_cols.symm
  let column (y : β) : columns := ⟨T.col y, Submodule.subset_span ⟨y, rfl⟩⟩
  refine ⟨fun x => Fin.append (fun i => (basis i).1 x) 0, Fin.append (fun i y => basis.repr (column y) i) 0,
    fun x y => ?_⟩
  have expand := congr($(basis.sum_repr (column y)).1 x)
  simp only [Submodule.coe_sum, Finset.sum_apply] at expand
  simpa [Fin.sum_univ_add, mul_comm, column] using expand.symm

end ThresholdCircuits
